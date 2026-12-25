import GelfondSarnak.Pisot.CodeFormula

/-!
# Auxiliary facts for the affine marker (Appendix C, Lemma `c:marker`)

* remainders at two cuts: `r_{h−J}(x) = T^J(r_h(x))` (`rh_sub`);
* a finite expansion below one is the value of a legal word of every sufficiently large length
  (`FinExp.exists_word_len`, `exists_common_len`);
* the least cap `c_min > 0` (`exists_cmin`);
* linearity and bounds for `phys`, `conjF` (`phys_add`, `abs_phys_le`, `norm_conjF_le`, …);
* the finite candidate list: integer vectors with bounded physical value and bounded conjugates
  (`finite_bounded_coords`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ}

/-! ### Remainders at two cuts -/

theorem iterate_div_pow (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {K₀ : ℕ} (hK₀ : x < β ^ (K₀ + 1)) :
    ∀ m : ℕ, (betaMap β)^[m] (x / β ^ (K₀ + m + 1)) = x / β ^ (K₀ + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply]
    have hp : 0 < β ^ (K₀ + m + 1) := pow_pos (by linarith) _
    have e : β * (x / β ^ (K₀ + (m + 1) + 1)) = x / β ^ (K₀ + m + 1) := by
      rw [show K₀ + (m + 1) + 1 = (K₀ + m + 1) + 1 by ring, pow_succ]
      field_simp
    have h0 : 0 ≤ x / β ^ (K₀ + m + 1) := div_nonneg hx hp.le
    have h1 : x / β ^ (K₀ + m + 1) < 1 := by
      rw [div_lt_one hp]
      exact hK₀.trans_le (pow_le_pow_right₀ hβ.le (by omega))
    have hT : betaMap β (x / β ^ (K₀ + (m + 1) + 1)) = x / β ^ (K₀ + m + 1) := by
      unfold betaMap
      rw [e, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩]
      simp
    rw [hT]
    exact iterate_div_pow hβ hx hK₀ m

theorem iterate_indep (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {h K K' : ℕ} (hK : x < β ^ (K + 1))
    (hhK : h ≤ K + 1) (hKK' : K ≤ K') :
    (betaMap β)^[K' + 1 - h] (x / β ^ (K' + 1)) = (betaMap β)^[K + 1 - h] (x / β ^ (K + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hKK'
  rw [show K + m + 1 - h = (K + 1 - h) + m by omega, Function.iterate_add_apply,
    iterate_div_pow hβ hx hK m]

/-- `r_h(x) = T^{K+1−h}(x/β^{K+1})` for every `K` with `x < β^{K+1}` and `h ≤ K + 1`. -/
theorem rh_eq_iterate' (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {h K : ℕ} (hK : x < β ^ (K + 1))
    (hhK : h ≤ K + 1) : rh β x h = (betaMap β)^[K + 1 - h] (x / β ^ (K + 1)) := by
  rw [rh_eq_iterate hβ hx]
  have hK₀ : x < β ^ (topIdx β x h + 1) := lt_pow_topIdx hβ x h
  have hhK₀ : h ≤ topIdx β x h + 1 := by unfold topIdx; omega
  rcases le_total (topIdx β x h) K with hle | hle
  · exact (iterate_indep hβ hx hK₀ hhK₀ hle).symm
  · exact iterate_indep hβ hx hK hhK hle

/-- `r_{h−J}(x) = T^J(r_h(x))`. -/
theorem rh_sub (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {h J : ℕ} (hJ : J ≤ h) :
    rh β x (h - J) = (betaMap β)^[J] (rh β x h) := by
  set K := topIdx β x h
  have hK : x < β ^ (K + 1) := lt_pow_topIdx hβ x h
  have hhK : h ≤ K + 1 := by unfold K topIdx; omega
  rw [rh_eq_iterate' hβ hx hK (by omega), rh_eq_iterate' hβ hx hK hhK, ← Function.iterate_add_apply,
    show J + (K + 1 - h) = K + 1 - (h - J) by omega]

/-! ### Finite expansions as words of a fixed length -/

theorem legal_zeros_append (hβ : 1 < β) {u : List ℕ} (hu : Legal β u) (a b : ℕ) :
    Legal β (List.replicate a 0 ++ u ++ List.replicate b 0) := by
  unfold Legal
  rw [legalFrom_append, legalFrom_append]
  have h1 : capAfter β 1 (List.replicate a 0) = 1 := by
    rw [capAfter_zeros hβ.le zero_le_one le_rfl, mul_one, min_eq_left (one_le_pow₀ hβ.le)]
  refine ⟨⟨legalFrom_zeros (by linarith) one_pos a, by rw [h1]; exact hu⟩, ?_⟩
  rw [capAfter_append, h1]
  exact legalFrom_zeros (by linarith) (capAfter_mem u 1 one_pos le_rfl hu).1 b

/-- A finite expansion `y < 1` is `β^{−J}` times the value of a legal word of length `J`, for
every large `J`. -/
theorem FinExp.exists_word_len (hβ : 1 < β) {y : ℝ} (hy : FinExp β y) (hy1 : y < 1) :
    ∃ e : ℕ, ∀ J : ℕ, e ≤ J → ∃ w : List ℕ, Legal β w ∧ w.length = J ∧
      hornerR β w = β ^ J * y := by
  obtain ⟨l, e, hl, rfl⟩ := hy
  have hpe : 0 < β ^ e := pow_pos (by linarith) _
  have hlt : hornerR β l < β ^ e := by rwa [div_lt_one hpe] at hy1
  obtain ⟨u, hu, hval, hlen⟩ := exists_strip hβ l hl
  have hue : u.length ≤ e := by
    rcases hlen with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · have : β ^ (u.length - 1) < β ^ e := lt_of_le_of_lt h0 (hval ▸ hlt)
      have := (pow_lt_pow_iff_right₀ hβ).1 this
      omega
  refine ⟨e, fun J hJ => ⟨List.replicate (e - u.length) 0 ++ u ++ List.replicate (J - e) 0,
    legal_zeros_append hβ hu _ _, by simp; omega, ?_⟩⟩
  rw [hornerR_append', hornerR_append', hornerR_replicate_zero, hornerR_replicate_zero, zero_mul,
    zero_add, add_zero, List.length_replicate, hval]
  have : β ^ J = β ^ (J - e) * β ^ e := by rw [← pow_add, Nat.sub_add_cancel hJ]
  rw [this]
  field_simp

/-- A common length for finitely many finite expansions below one. -/
theorem exists_common_len (hβ : 1 < β) : ∀ ys : List ℝ, (∀ y ∈ ys, FinExp β y ∧ y < 1) →
    ∃ e : ℕ, ∀ J : ℕ, e ≤ J → ∀ y ∈ ys, ∃ w : List ℕ, Legal β w ∧ w.length = J ∧
      hornerR β w = β ^ J * y
  | [], _ => ⟨0, fun _ _ y hy => absurd hy List.not_mem_nil⟩
  | y :: ys, h => by
    obtain ⟨e₁, h₁⟩ := (h y List.mem_cons_self).1.exists_word_len hβ (h y List.mem_cons_self).2
    obtain ⟨e₂, h₂⟩ := exists_common_len hβ ys fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨max e₁ e₂, fun J hJ z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h₁ J (le_of_max_le_left hJ)
    · exact h₂ J (le_of_max_le_right hJ) z hz

/-! ### The least cap -/

theorem exists_cmin [Fact (IsIntegral ℤ β)] (hP : IsPisot β) :
    ∃ cmin : ℝ, 0 < cmin ∧ ∀ c ∈ caps β, cmin ≤ c := by
  classical
  set s := (caps_finite hP).toFinset
  have hne : s.Nonempty := ⟨1, by simp [s, one_mem_caps]⟩
  refine ⟨s.min' hne, ?_, fun c hc => s.min'_le c (by simpa [s] using hc)⟩
  have hm := s.min'_mem hne
  exact (caps_mem (by simpa [s] using hm)).1

/-! ### Linearity and bounds -/

variable [Fact (IsIntegral ℤ β)]

theorem phys_add (l m : Fin (dimP β) → ℝ) : phys β (l + m) = phys β l + phys β m := by
  unfold phys; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; simp only [Pi.add_apply]; ring

theorem phys_sub (l m : Fin (dimP β) → ℝ) : phys β (l - m) = phys β l - phys β m := by
  unfold phys; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; simp only [Pi.sub_apply]; ring

theorem conjF_add (σ : Emb β) (l m : Fin (dimP β) → ℝ) :
    conjF β σ (l + m) = conjF β σ l + conjF β σ m := by
  unfold conjF; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; simp only [Pi.add_apply]; push_cast; ring

theorem conjF_sub (σ : Emb β) (l m : Fin (dimP β) → ℝ) :
    conjF β σ (l - m) = conjF β σ l - conjF β σ m := by
  unfold conjF; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; simp only [Pi.sub_apply]; push_cast; ring

theorem phys_intVec (c : Fin (dimP β) → ℤ) :
    phys β (fun k => (c k : ℝ)) = ∑ k, (c k : ℝ) * β ^ (k : ℕ) := rfl

theorem conjF_intVec (σ : Emb β) (c : Fin (dimP β) → ℤ) :
    conjF β σ (fun k => (c k : ℝ)) = σ (ofCoords β c) := by
  unfold conjF ofCoords
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_intCast]
  push_cast
  rfl

theorem abs_phys_le (hβ : 0 < β) {δ : Fin (dimP β) → ℝ} {ε : ℝ} (hδ : ∀ k, |δ k| ≤ ε) :
    |phys β δ| ≤ ε * ∑ k : Fin (dimP β), β ^ (k : ℕ) := by
  unfold phys
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_pos (pow_pos hβ _)]
  exact mul_le_mul_of_nonneg_right (hδ k) (pow_pos hβ _).le

theorem norm_conjF_le (hP : IsPisot β) {σ : Emb β} (hσ : σ ≠ realEmb β)
    {δ : Fin (dimP β) → ℝ} {ε : ℝ} (hδ : ∀ k, |δ k| ≤ ε) :
    ‖conjF β σ δ‖ ≤ ε * dimP β := by
  have hσ1 := norm_emb_gen_lt_one hP σ hσ
  unfold conjF
  calc ‖∑ k, ((δ k : ℝ) : ℂ) * σ (gen β) ^ (k : ℕ)‖
      ≤ ∑ k : Fin (dimP β), ‖((δ k : ℝ) : ℂ) * σ (gen β) ^ (k : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (dimP β), ε := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖σ (gen β)‖ ^ (k : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hσ1.le
        have h2 : 0 ≤ |δ k| := abs_nonneg _
        calc |δ k| * ‖σ (gen β)‖ ^ (k : ℕ) ≤ |δ k| * 1 := by gcongr
          _ ≤ ε := by rw [mul_one]; exact hδ k
    _ = ε * dimP β := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

theorem isIntegral_ofCoords (c : Fin (dimP β) → ℤ) : IsIntegral ℤ (ofCoords β c) := by
  unfold ofCoords
  refine IsIntegral.sum _ fun k _ => ?_
  have h1 : IsIntegral ℤ ((c k : Fld β)) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := Fld β) (x := c k))
  exact h1.mul (isIntegral_gen.pow _)

theorem ofCoords_injective : Function.Injective (ofCoords (β := β)) := by
  intro c c' h
  have h' : ∑ k, ((c - c') k : ℝ) * β ^ (k : ℕ) = 0 := by
    have := congrArg (fun y : Fld β => (y : ℝ)) h
    simp only [coe_ofCoords] at this
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, this, sub_self]
  exact sub_eq_zero.1 (int_coords_eq_zero _ h')

/-- The finite candidate list: integer vectors with bounded physical value and bounded
conjugates. -/
theorem finite_bounded_coords (R : ℝ) :
    {c : Fin (dimP β) → ℤ | |∑ k, (c k : ℝ) * β ^ (k : ℕ)| ≤ R ∧
      ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (ofCoords β c)‖ ≤ R}.Finite := by
  refine ((finite_integral_bounded (β := β) R).preimage ofCoords_injective.injOn).subset ?_
  rintro c ⟨h1, h2⟩
  refine ⟨isIntegral_ofCoords c, fun ψ => ?_⟩
  by_cases hψ : ψ = realEmb β
  · subst hψ
    rw [realEmb_apply, coe_ofCoords, Complex.norm_real, Real.norm_eq_abs]
    exact h1
  · exact h2 ψ hψ

end

end GelfondSarnak.Pisot
