import GelfondSarnak.Effective.Interface

/-!
# Effective savings: eventual verification of the frequency kinds

Paper: e:effective. A frequency row `k` which does not annihilate the Perron column becomes
strictly of one sign under `M^n`, and then grows entrywise by a factor three under every large
power. Hence the integer test `effKindOK` for the kind `perron` is eventually verified. The same
growth of the matrix powers gives the primitivity exponent of `effAux`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Filter Topology
open scoped BigOperators Matrix

variable {d : ℕ}

/-! ### Transported rows as matrix products -/

/-- The incidence matrix over `ℤ`. -/
def effGapInt (σ : Substitution (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  (incidenceMatrix σ).map (Nat.cast : ℕ → ℤ)

theorem effGap_memo (k : Fin d → ℤ) : effMemo k = k := by
  funext a
  simp [effMemo, List.getD_eq_getElem?_getD]

theorem effGap_step (σ : Substitution (Fin d)) (k : Fin d → ℤ) :
    effStep σ k = k ᵥ* effGapInt σ := by
  rw [effStep, effGap_memo]
  rfl

theorem effGap_row (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ) :
    effRow σ n k = k ᵥ* effGapInt σ ^ n := by
  induction n with
  | zero => simp [effRow]
  | succ n ih =>
      rw [effRow, Function.iterate_succ_apply', ← effRow, ih, effGap_step, Matrix.vecMul_vecMul,
        ← pow_succ]

theorem effGap_int_pow (σ : Substitution (Fin d)) (n : ℕ) (i j : Fin d) :
    (effGapInt σ ^ n) i j = ((incidenceMatrix σ ^ n) i j : ℤ) := by
  rw [effGapInt, ← Nat.coe_castRingHom, ← Matrix.map_pow]; rfl

theorem effGap_real_pow (σ : Substitution (Fin d)) (n : ℕ) (i j : Fin d) :
    (ampRealIncidence σ ^ n) i j = ((incidenceMatrix σ ^ n) i j : ℝ) := by
  rw [ampRealIncidence, ← Nat.coe_castRingHom, ← Matrix.map_pow]; rfl

theorem effGap_row_apply (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ) (j : Fin d) :
    effRow σ n k j = ∑ i, k i * ((incidenceMatrix σ ^ n) i j : ℤ) := by
  rw [effGap_row]
  simp only [Matrix.vecMul, dotProduct, effGap_int_pow]

/-! ### Growth of rows which do not annihilate the Perron column -/

/-- Paper: e:effective. A real row which is positive on the Perron column has all its transported
entries tending to infinity. -/
theorem effGap_row_tendsto (σ : Substitution (Fin d)) (hprim : IsPrimitive σ) (θ : ℝ)
    (hθ : 1 < θ) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (hd : 0 < d) (k : Fin d → ℝ) (hk : 0 < ∑ i, k i * v i) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ j, R ≤ ∑ i, k i * ((incidenceMatrix σ ^ n) i j : ℝ) := by
  rw [eventually_all]
  intro j
  obtain ⟨N, hN, hpos⟩ := hprim
  set u : Fin d → ℝ := fun i => ((incidenceMatrix σ ^ N) i j : ℝ) with hu
  have hu0 : ∀ i, 0 < u i := fun i => by simpa [hu] using hpos i j
  obtain ⟨lo₀, hi₀, hlo₀, H⟩ :=
    ampPrimitive_between σ ⟨N, hN, hpos⟩ θ hθ v hv hev u hu0 hd
  set P := ∑ i, k i * v i with hP
  set S := ∑ i, |k i| * v i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hv i).le
  obtain ⟨n₀, hn₀⟩ := H (P * lo₀ / (2 * (S + 1))) (by positivity)
  have hlim : Tendsto (fun n : ℕ => P * lo₀ / 2 * θ ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hθ).const_mul_atTop (by positivity)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop R)
  refine eventually_atTop.mpr ⟨max n₀ n₁ + N, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + N := ⟨m - N, by omega⟩
  have hn0 : n₀ ≤ n := by have := le_max_left n₀ n₁; omega
  have hn1 : n₁ ≤ n := by have := le_max_right n₀ n₁; omega
  refine (hn₁ n hn1).trans ?_
  obtain ⟨lo, hi, h1, h2, h3, h4, h5⟩ := hn₀ n hn0
  have hp : 0 < θ ^ n := pow_pos (by linarith) _
  set x := ampRealIncidence σ ^ n *ᵥ u with hx
  have hxi : ∀ i, ((incidenceMatrix σ ^ (n + N)) i j : ℝ) = x i := by
    intro i
    rw [hx, ← effGap_real_pow, pow_add, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, hu, effGap_real_pow]
  simp only [hxi]
  have hterm : ∀ i, k i * (lo * θ ^ n * v i) - |k i| * ((hi - lo) * θ ^ n * v i) ≤ k i * x i := by
    intro i
    obtain ⟨g1, g2⟩ := h5 i
    have e1 : |k i * (x i - lo * θ ^ n * v i)| ≤ |k i| * ((hi - lo) * θ ^ n * v i) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr g1)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have := (abs_le.mp e1).1
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have e2 : ∑ i, (k i * (lo * θ ^ n * v i) - |k i| * ((hi - lo) * θ ^ n * v i)) =
      lo * θ ^ n * P - (hi - lo) * θ ^ n * S := by
    rw [Finset.sum_sub_distrib, hP, hS, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2] at hsum
  refine le_trans ?_ hsum
  have h6 : (hi - lo) * S ≤ P * lo₀ / 2 := by
    calc (hi - lo) * S ≤ (P * lo₀ / (2 * (S + 1))) * (S + 1) :=
          mul_le_mul h4 (by linarith) hS0 (by positivity)
      _ = _ := by field_simp
  have h7 : lo₀ * P ≤ lo * P := mul_le_mul_of_nonneg_right h1 hk.le
  nlinarith

/-- Paper: e:effective. All entries of the powers of a primitive incidence matrix tend to
infinity. -/
theorem effGap_pow_tendsto (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hd : 0 < d) (R : ℕ) :
    ∀ᶠ n in atTop, ∀ i j, R ≤ (incidenceMatrix σ ^ n) i j := by
  obtain ⟨hθ1, v, hv, hev⟩ := hθ
  rw [eventually_all]
  intro i
  have h := effGap_row_tendsto σ hprim θ hθ1 v hv hev hd (Pi.single i 1)
    (by simpa [Pi.single_apply] using hv i) R
  filter_upwards [h] with n hn j
  have := hn j
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at this
  exact_mod_cast this

/-! ### The kinds -/

private theorem effGap_perron_pos (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : 1 < θ) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (hd : 0 < d) (k : Fin d → ℤ) (hk : 0 < ∑ i, (k i : ℝ) * v i) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀,
      ∀ i, 0 < effRow σ n k i ∧ 3 * effRow σ n k i ≤ effRow σ G (effRow σ n k) i := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (effGap_row_tendsto σ hprim θ hθ v hv hev hd (fun i => (k i : ℝ)) hk 1)
  obtain ⟨G₀, hG₀⟩ := eventually_atTop.mp
    (effGap_pow_tendsto σ θ hprim ⟨hθ, v, hv, hev⟩ hd 3)
  refine ⟨n₀, fun n hn => ⟨G₀, fun G hG => ?_⟩⟩
  have hpos : ∀ i, 0 < effRow σ n k i := by
    intro i
    have h := hn₀ n hn i
    have h' : (1 : ℝ) ≤ (effRow σ n k i : ℝ) := by
      rw [effGap_row_apply]; push_cast; exact h
    have : (1 : ℤ) ≤ effRow σ n k i := by exact_mod_cast h'
    omega
  intro i
  refine ⟨hpos i, ?_⟩
  rw [effGap_row_apply σ G]
  calc 3 * effRow σ n k i ≤ effRow σ n k i * ((incidenceMatrix σ ^ G) i i : ℤ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hG₀ G hG i i) (hpos i).le
    _ ≤ _ := Finset.single_le_sum
        (f := fun j => effRow σ n k j * ((incidenceMatrix σ ^ G) j i : ℤ))
        (fun j _ => mul_nonneg (hpos j).le (Int.natCast_nonneg _)) (Finset.mem_univ i)

theorem effGap_row_neg (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ) :
    effRow σ n (-k) = -effRow σ n k := by
  rw [effGap_row, effGap_row, Matrix.neg_vecMul]

/-- Paper: e:effective. The kind `perron` is eventually verified for every row which does not
annihilate the Perron column. -/
theorem effGap_perron_ok (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : 1 < θ) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (hd : 0 < d) (base : EffBase d) (k : Fin d → ℤ) (hk : (∑ i, (k i : ℝ) * v i) ≠ 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀, effKindOK σ base n G k .perron = true := by
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : 0 < ∑ i, (((-k) i : ℤ) : ℝ) * v i := by
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; linarith
    obtain ⟨n₀, hn₀⟩ := effGap_perron_pos σ θ hprim hθ v hv hev hd (-k) h'
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G₀, hG₀⟩ := hn₀ n hn
    refine ⟨G₀, fun G hG => ?_⟩
    simp only [effKindOK, decide_eq_true_eq]
    right
    intro i
    have := hG₀ G hG i
    rw [effGap_row_neg, effGap_row_neg] at this
    simp only [Pi.neg_apply] at this
    omega
  · obtain ⟨n₀, hn₀⟩ := effGap_perron_pos σ θ hprim hθ v hv hev hd k h
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G₀, hG₀⟩ := hn₀ n hn
    refine ⟨G₀, fun G hG => ?_⟩
    simp only [effKindOK, decide_eq_true_eq]
    exact Or.inl (hG₀ G hG)

/-- Paper: e:effective. The kind `eigen` is eventually verified. -/
theorem effGap_eigen_ok (σ : Substitution (Fin d)) (base : EffBase d) (k : Fin d → ℤ) (b : ℤ)
    (hk : ∀ i, effStep σ k i = b * k i) (hb : 2 ≤ |b|) (hkill : base.kills k = false) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀, effKindOK σ base n G k (.eigen b) = true := by
  refine ⟨0, fun n _ => ⟨2, fun G hG => ?_⟩⟩
  simp only [effKindOK, decide_eq_true_eq]
  refine ⟨hk, ?_, hkill⟩
  calc (3 : ℤ) ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ G := pow_le_pow_right₀ (by norm_num) hG
    _ ≤ |b| ^ G := pow_le_pow_left₀ (by norm_num) hb G

/-- Paper: e:effective. The primitivity exponent of the certificate exists. -/
theorem effAux_exists (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hd : 0 < d) : ∃ B, effAux σ B = true := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (effGap_pow_tendsto σ θ hprim hθ hd 2)
  have h := hB (B + 1) (Nat.le_succ B)
  refine ⟨B + 1, ?_⟩
  simp only [effAux, decide_eq_true_eq]
  refine ⟨hd, Nat.succ_le_succ (Nat.zero_le _), fun c i => ?_, fun c => ?_⟩
  · have h1 := h c i
    rw [← wo_count_iterate] at h1
    exact List.count_pos_iff.mp (by omega)
  · have h1 := h c ⟨0, hd⟩
    rw [← wo_count_iterate] at h1
    exact h1.trans List.count_le_length

end GelfondSarnak.Spectral
