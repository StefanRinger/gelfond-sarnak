import GelfondSarnak.MorphicSystems.TwoSided

/-!
# Master:D, d:main, d:block, d:mobius, d:moving-windows on both systems

The two-sided statements follow from the one-sided ones by the tail map `proj H` (Paper,
after `b:z1-scalar`: "a cylinder on `[-H,H]` is evaluated on the one-sided tail starting at
coordinate `-H`"): for `F ∈ C(X_w^±)` and `δ > 0` there are `H` and `F' ∈ C(X_w)` with
`|F(T^{Dn+s} x) - F'(T^{Dn} proj_H(T^s x))| ≤ δ` for all `x ∈ X_w^±`, `s ∈ ℤ`, `n ≥ 0`
(`exists_window_approx`, `proj_twoShift_add`). The one-sided statement for `F'` at the point
`proj_H(T^s x) ∈ X_w` then gives the two-sided one with an arbitrary integer shift, with the same
uniformity; the error is at most `δ · sup|b| · N`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicSystems

open Filter Topology GelfondSarnak.Morphic
open scoped BigOperators

variable {P : MorphicPresentation}

/-! ### Elementary estimates -/

theorem mul_delta_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
  have hC1 : C + 1 ≠ 0 := by linarith
  calc C * (ε / (2 * (C + 1))) ≤ (C + 1) * (ε / (2 * (C + 1))) := by
        gcongr
        linarith
    _ = ε / 2 := by field_simp

/-- The blocks of a partition of `[1,N]` have total length `N`. -/
theorem sum_card_block_le {S : Finset ℕ} {N : ℕ} (hS : IsIntervalPartitionStarts S N) :
    ∑ a ∈ S, ((block S N a).card : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hS0 : S = ∅ := Finset.subset_empty.mp
      (hS.1.trans (Finset.Icc_eq_empty (by norm_num)).le)
    simp [hS0]
  · have h := sum_Icc_eq_sum_blocks hS hN (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] at h
    have h' : ((∑ a ∈ S, (block S N a).card : ℕ) : ℂ) = ((N : ℕ) : ℂ) := by
      push_cast
      exact h.symm
    have h'' : ∑ a ∈ S, (block S N a).card = N := Nat.cast_injective h'
    exact_mod_cast h''.le

theorem norm_sum_sub_le_card {s : Finset ℕ} {f g : ℕ → ℂ} {B : ℝ}
    (h : ∀ n, ‖f n - g n‖ ≤ B) : ‖∑ n ∈ s, f n - ∑ n ∈ s, g n‖ ≤ s.card * B := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ s, (f n - g n)‖ ≤ ∑ n ∈ s, ‖f n - g n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, B := Finset.sum_le_sum fun n _ => h n
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Transfer from the one-sided to the two-sided system -/

theorem twoSidedArrayUniform_of_oneSided {D : ℕ} {b : ℕ → ℕ → ℂ} {C : ℝ}
    (hb : ∀ N n, ‖b N n‖ ≤ C) (F : C(TwoSided P, ℂ))
    (h1 : ∀ F' : C(P.OrbitClosure, ℂ), ArrayUniformLinearOrthogonality P D F' b) :
    TwoSidedArrayUniformLinearOrthogonality P D F b := by
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 0)
  set δ : ℝ := ε / (2 * (C + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨H, F', hF'⟩ := exists_window_approx F δ hδ
  filter_upwards [h1 F' (ε / 2) (half_pos hε)] with N hN x s lo hi hlo hhi
  have hone := hN (proj H (twoShift P s x)) 0 lo hi hlo hhi
  have hterm : ∀ n, ‖b N n * F (twoShift P (((D * n : ℕ) : ℤ) + s) x) -
      b N n * F' (P.orbitShift^[D * n + 0] (proj H (twoShift P s x)))‖ ≤ C * δ := by
    intro n
    rw [← mul_sub, norm_mul, add_zero, ← proj_twoShift_add]
    exact mul_le_mul (hb N n) (hF' _) (norm_nonneg _) hC
  have hcard : ((Finset.Icc lo hi).card : ℝ) ≤ N := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : hi + 1 - lo ≤ N)
  have hd := norm_sum_sub_le_card (s := Finset.Icc lo hi) hterm
  have htri := norm_sub_norm_le
    (∑ n ∈ Finset.Icc lo hi, b N n * F (twoShift P (((D * n : ℕ) : ℤ) + s) x))
    (∑ n ∈ Finset.Icc lo hi, b N n * F' (P.orbitShift^[D * n + 0] (proj H (twoShift P s x))))
  have hCδ := mul_delta_le hC hε
  have h3 : ((Finset.Icc lo hi).card : ℝ) * (C * δ) ≤ N * (ε / 2) :=
    mul_le_mul hcard hCδ (by positivity) (Nat.cast_nonneg N)
  linarith

theorem twoSidedBlock_of_oneSided {D : ℕ} {b : ℕ → ℕ → ℂ} {C : ℝ}
    (hb : ∀ N n, ‖b N n‖ ≤ C) (F : C(TwoSided P, ℂ))
    (h1 : ∀ F' : C(P.OrbitClosure, ℂ), BlockOrthogonality P D F' b) :
    TwoSidedBlockOrthogonality P D F b := by
  intro starts hS hsp ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 0)
  set δ : ℝ := ε / (2 * (C + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨H, F', hF'⟩ := exists_window_approx F δ hδ
  filter_upwards [h1 F' starts hS hsp (ε / 2) (half_pos hε)] with N hN x
  have hone := hN fun a => proj H (x a)
  have hblock : ∀ a ∈ starts N,
      ‖∑ n ∈ block (starts N) N a, b N n * F (twoShift P ((D * (n - a) : ℕ) : ℤ) (x a))‖ ≤
        ‖∑ n ∈ block (starts N) N a, b N n * F' (P.orbitShift^[D * (n - a)] (proj H (x a)))‖ +
          (block (starts N) N a).card * (C * δ) := by
    intro a _
    have hterm : ∀ n, ‖b N n * F (twoShift P ((D * (n - a) : ℕ) : ℤ) (x a)) -
        b N n * F' (P.orbitShift^[D * (n - a)] (proj H (x a)))‖ ≤ C * δ := by
      intro n
      rw [← mul_sub, norm_mul, iterate_orbitShift_proj]
      exact mul_le_mul (hb N n) (hF' _) (norm_nonneg _) hC
    have hd := norm_sum_sub_le_card (s := block (starts N) N a) hterm
    have htri := norm_sub_norm_le
      (∑ n ∈ block (starts N) N a, b N n * F (twoShift P ((D * (n - a) : ℕ) : ℤ) (x a)))
      (∑ n ∈ block (starts N) N a, b N n * F' (P.orbitShift^[D * (n - a)] (proj H (x a))))
    linarith
  have hCδ := mul_delta_le hC hε
  have hsumcard := sum_card_block_le (hS N)
  calc ∑ a ∈ starts N, ‖∑ n ∈ block (starts N) N a,
        b N n * F (twoShift P ((D * (n - a) : ℕ) : ℤ) (x a))‖
      ≤ ∑ a ∈ starts N, (‖∑ n ∈ block (starts N) N a,
          b N n * F' (P.orbitShift^[D * (n - a)] (proj H (x a)))‖ +
          (block (starts N) N a).card * (C * δ)) := Finset.sum_le_sum hblock
    _ = ∑ a ∈ starts N, ‖∑ n ∈ block (starts N) N a,
          b N n * F' (P.orbitShift^[D * (n - a)] (proj H (x a)))‖ +
          (∑ a ∈ starts N, ((block (starts N) N a).card : ℝ)) * (C * δ) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ε / 2 * N + N * (ε / 2) := by
        refine add_le_add hone ?_
        exact mul_le_mul hsumcard hCδ (by positivity) (Nat.cast_nonneg N)
    _ = ε * N := by ring

theorem twoSidedMovingWindows_of_oneSided {D : ℕ} {b : ℕ → ℕ → ℂ} {C : ℝ}
    (hb : ∀ N n, ‖b N n‖ ≤ C) (F : C(TwoSided P, ℂ))
    (h1 : ∀ F' : C(P.OrbitClosure, ℂ), MovingWindows P D F' b) :
    TwoSidedMovingWindows P D F b := by
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 0)
  set δ : ℝ := ε / (2 * (C + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨K, F', hF'⟩ := exists_window_approx F δ hδ
  obtain ⟨H₀, hH₀⟩ := h1 F' (ε / 2) (half_pos hε)
  refine ⟨max H₀ 1, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := le_of_max_le_right hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  filter_upwards [hH₀ H (le_of_max_le_left hH)] with N hN x
  have hone : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
      b N (n + j) * F' (P.orbitShift^[D * j] (proj K (x n)))‖ ≤ ε / 2 :=
    hN fun n => proj K (x n)
  have hCδ := mul_delta_le hC hε
  have hterm : ∀ n, ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
        b N (n + j) * F (twoShift P ((D * j : ℕ) : ℤ) (x n))‖ ≤
      ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
        b N (n + j) * F' (P.orbitShift^[D * j] (proj K (x n)))‖ + C * δ := by
    intro n
    have hj : ∀ j, ‖b N (n + j) * F (twoShift P ((D * j : ℕ) : ℤ) (x n)) -
        b N (n + j) * F' (P.orbitShift^[D * j] (proj K (x n)))‖ ≤ C * δ := by
      intro j
      rw [← mul_sub, norm_mul, iterate_orbitShift_proj]
      exact mul_le_mul (hb N (n + j)) (hF' _) (norm_nonneg _) hC
    have hd := norm_sum_sub_le_card (s := Finset.range H) hj
    rw [Finset.card_range] at hd
    have hd' : ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
          b N (n + j) * F (twoShift P ((D * j : ℕ) : ℤ) (x n)) -
        (H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
          b N (n + j) * F' (P.orbitShift^[D * j] (proj K (x n)))‖ ≤ C * δ := by
      rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
      calc (H : ℝ)⁻¹ * ‖_‖ ≤ (H : ℝ)⁻¹ * (H * (C * δ)) := by gcongr
        _ = C * δ := by field_simp
    have htri := norm_sub_norm_le
      ((H : ℂ)⁻¹ * ∑ j ∈ Finset.range H, b N (n + j) * F (twoShift P ((D * j : ℕ) : ℤ) (x n)))
      ((H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
        b N (n + j) * F' (P.orbitShift^[D * j] (proj K (x n))))
    linarith
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact hε.le
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hsum : ∑ n ∈ Finset.Icc 1 N, ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
          b N (n + j) * F (twoShift P ((D * j : ℕ) : ℤ) (x n))‖ ≤
        ∑ n ∈ Finset.Icc 1 N, ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
          b N (n + j) * F' (P.orbitShift^[D * j] (proj K (x n)))‖ + N * (C * δ) := by
      refine (Finset.sum_le_sum fun n _ => hterm n).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
    calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
          b N (n + j) * F (twoShift P ((D * j : ℕ) : ℤ) (x n))‖
        ≤ (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
          b N (n + j) * F' (P.orbitShift^[D * j] (proj K (x n)))‖ + N * (C * δ)) := by
          gcongr
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
          b N (n + j) * F' (P.orbitShift^[D * j] (proj K (x n)))‖ + C * δ := by
          field_simp
      _ ≤ ε / 2 + ε / 2 := add_le_add hone hCδ
      _ = ε := by ring

/-! ### Factors of the two-sided system -/

theorem factorBlock_twoShift {D : ℕ} {F : C(TwoSided P, ℂ)} {b : ℕ → ℕ → ℂ}
    (h : TwoSidedBlockOrthogonality P D F b) : FactorBlockOrthogonality (twoShift P 1) D F b := by
  intro starts hS hsp ε hε
  filter_upwards [h starts hS hsp ε hε] with N hN x
  simpa only [iterate_twoShift_one] using hN x

theorem factorArrayUniform_twoShift {D : ℕ} {F : C(TwoSided P, ℂ)} {b : ℕ → ℕ → ℂ}
    (h : TwoSidedArrayUniformLinearOrthogonality P D F b) :
    FactorArrayUniformLinearOrthogonality (twoShift P 1) D F b := by
  intro ε hε
  filter_upwards [h ε hε] with N hN x s lo hi hlo hhi
  have := hN x s lo hi hlo hhi
  simpa only [iterate_twoShift_one, Nat.cast_add] using this

/-! ### The final statements -/

/-- Paper: master:D and d:main, the two-sided clauses ("on the two-sided system any integer
shift is allowed"), with continuous factors of the two-sided system. -/
theorem twoSidedMain_holds : TwoSidedMainStatement := by
  intro P D hD u hu hap
  obtain ⟨C, hC⟩ := hap.1
  have h1 : ∀ F' : C(P.OrbitClosure, ℂ), ArrayUniformLinearOrthogonality P D F' (fun _ => u) :=
    fun F' => masterD_oneSided.1 P D hD F' u hu hap
  have h2 : ∀ F : C(TwoSided P, ℂ), TwoSidedArrayUniformLinearOrthogonality P D F (fun _ => u) :=
    fun F => twoSidedArrayUniform_of_oneSided (C := C) (fun _ n => hC n) F h1
  refine ⟨h2, fun Y _ S φ hsurj hcomm G => ?_⟩
  exact factorArrayUniform_of_surjective (T := twoShift P 1) φ hsurj hcomm
    (factorArrayUniform_twoShift (h2 (G.comp φ)))

/-- Paper: d:main (Theorem "Uniform linear orthogonality"), complete and unconditional. -/
theorem main_holds : MainStatement := by
  intro P D hD u hu hap
  obtain ⟨h3, h4⟩ := twoSidedMain_holds P D hD u hu hap
  exact ⟨fun F => masterD_oneSided.1 P D hD F u hu hap,
    fun Y _ S φ hsurj hcomm G => masterD_oneSided.2.1 P D hD Y S φ hsurj hcomm G u hu hap, h3, h4⟩

/-- Paper: d:block, all conclusions, for one presentation, speed and array. -/
theorem blockConclusion_holds (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D)
    (b : ℕ → ℕ → ℂ) (C : ℝ) (hb : ∀ N n, ‖b N n‖ ≤ C)
    (hmult : ∀ N, CoprimeMultiplicative (b N)) (htwo : TwoPointCondition b) :
    BlockConclusion P D b := by
  obtain ⟨h1, h2⟩ := blockConclusion_oneSided P D hD b C hb hmult htwo
  have hB2 : ∀ F : C(TwoSided P, ℂ), TwoSidedBlockOrthogonality P D F b := fun F =>
    twoSidedBlock_of_oneSided hb F fun F' => (h1 F').1
  have hU2 : ∀ F : C(TwoSided P, ℂ), TwoSidedArrayUniformLinearOrthogonality P D F b :=
    fun F => twoSidedArrayUniform_of_oneSided hb F fun F' => (h1 F').2
  refine ⟨h1, h2, fun F => ⟨hB2 F, hU2 F⟩, fun Y _ S φ hsurj hcomm G => ⟨?_, ?_⟩⟩
  · exact factorBlock_of_surjective (T := twoShift P 1) φ hsurj hcomm
      (factorBlock_twoShift (hB2 _))
  · exact factorArrayUniform_of_surjective (T := twoShift P 1) φ hsurj hcomm
      (factorArrayUniform_twoShift (hU2 _))

/-- Paper: d:block (Theorem "Sublinear numbers of changes of point"), complete and
unconditional. -/
theorem block_holds : BlockStatement :=
  fun P D hD b C hb hmult htwo => blockConclusion_holds P D hD b C hb hmult htwo

/-- Paper: d:mobius (Corollary "Möbius and Liouville"), complete and unconditional. -/
theorem mobius_holds : MobiusStatement :=
  ⟨fun P D hD => ⟨blockConclusion_holds P D hD _ 1 mobius_hyps.1 mobius_hyps.2.1 mobius_hyps.2.2,
      blockConclusion_holds P D hD _ 1 liouville_hyps.1 liouville_hyps.2.1 liouville_hyps.2.2⟩,
    mobiusSequence_holds⟩

/-- Paper: d:moving-windows (Corollary "Moving windows"), unconditional, on both systems. -/
theorem movingWindows_holds : MovingWindowsStatement :=
  fun P D hD b C hb hmult htwo =>
    ⟨fun F => movingWindows_oneSided P D hD F b C hb hmult htwo,
      fun F => twoSidedMovingWindows_of_oneSided hb F fun F' =>
        movingWindows_oneSided P D hD F' b C hb hmult htwo⟩

/-- Paper: master:D (Theorem D, "Morphic orbit orthogonality"), complete and unconditional:
both systems, integer shifts on the two-sided system, continuous factors, block form for `μ`
and `λ`. -/
theorem masterD_holds : MasterDStatement :=
  ⟨main_holds, fun P D hD =>
    ⟨fun F => ⟨((mobius_holds.1 P D hD).1.1 F).1, ((mobius_holds.1 P D hD).2.1 F).1⟩,
      fun F => ⟨((mobius_holds.1 P D hD).1.2.2.1 F).1, ((mobius_holds.1 P D hD).2.2.2.1 F).1⟩⟩⟩

end GelfondSarnak.MorphicSystems
