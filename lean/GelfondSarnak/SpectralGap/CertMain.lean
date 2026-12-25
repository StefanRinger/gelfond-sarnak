import GelfondSarnak.SpectralGap.Interface
import GelfondSarnak.SpectralGap.CertNumeric
import GelfondSarnak.SpectralGap.CertGrid
import GelfondSarnak.SpectralGap.CertPerron

/-!
# A terminating rational certificate search for the strict finite-level integral

Paper: e:effective, first record, equation e:integral-certificate.

For a level `h`, a grid size `N`, a precision `P` and a Perron exponent `k`, `certPasses` checks
by exact rational arithmetic that

`q := N^{-d} Σ_{grid} f̄_h + L̄_h / (2N)` satisfies `q^(2k) < min_i |σ^{hk}(i)|`,

where `f̄_h ≥ ‖B_h(m/N)‖_F` are rational upper values (prefix count rows, rational Taylor bounds
for cosine, Machin bounds for `π`, integer square roots) and `L̄_h = 8 Σ_{i,j} Σ_k |k|₁ ≥ L_h`.
Since `min_i |σ^n(i)| = min_i (M^n 1)_i ≤ θ^n`, a pass gives `q^2 < θ^h`, hence the strict
integral inequality of `FiniteGap` (`certPasses_sound`). Conversely, under `FiniteGap` some
tuple passes (`certSearch_terminates`): both grid errors tend to zero, and
`min_i |σ^n(i)| ≥ ρ θ^n` for a fixed `ρ > 0`. The rational lower bound of the Perron value used
here is `(min_i (M^{hk} 1)_i)^{1/(hk)}`; it is never extracted, only its power is compared.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology
open scoped BigOperators

variable {d : ℕ}

/-! ### The computable certificate -/

/-- Paper: e:effective. A rational upper bound for `‖B_h(m/N)‖_F²`: the sum over the prefix
count rows of rational upper bounds for `cos (2π (k - k') · m / N)`. -/
def certGridSq (σ : Substitution (Fin d)) (h N P : ℕ) (m : Fin d → Fin N) : ℚ :=
  ∑ i, ∑ j,
    let F := certFreqs σ h i j
    (F.map fun k => (F.map fun k' =>
      certCosUp (((∑ a, ((k a : ℤ) - (k' a : ℤ)) * ((m a : ℕ) : ℤ) : ℤ) : ℚ) / N) P).sum).sum

/-- Paper: e:integral-certificate. The grid mean of the rational upper values `f̄_h`. -/
def certGridMean (σ : Substitution (Fin d)) (h N P : ℕ) : ℚ :=
  (∑ m : Fin d → Fin N, certSqrtUp (certGridSq σ h N P m) P) / (N : ℚ) ^ d

/-- Paper: e:integral-certificate. The rational bound `q = grid mean + L̄_h / (2N)` with
`L̄_h = 2 · 4 · Σ_{i,j} Σ_k |k|₁`. -/
def certBound (σ : Substitution (Fin d)) (h N P : ℕ) : ℚ :=
  certGridMean σ h N P + 4 * (certLipCount σ h : ℚ) / N

/-- Paper: e:effective. The certificate test: `q^(2k) < (M^{hk} 1)_i` for every letter `i`. -/
def certPasses (σ : Substitution (Fin d)) (h N P k : ℕ) : Bool :=
  let q := certBound σ h N P
  let L := certLengths σ (h * k)
  decide (∀ i : Fin d, q ^ (2 * k) < ((L.getD i.val 0 : ℕ) : ℚ))

/-- Paper: e:effective. The search over all tuples `(h, N, P, k)` with `h, N ≥ 1`, enumerated
through `Nat.unpair`. -/
def certSearch (σ : Substitution (Fin d)) (n : ℕ) : Bool :=
  let a := n.unpair
  let b := a.2.unpair
  let c := b.2.unpair
  certPasses σ (a.1 + 1) (b.1 + 1) c.1 c.2

/-! ### Real values of the certificate data -/

theorem certCast_list_sum {ι : Type*} (L : List ι) (f : ι → ℚ) :
    (((L.map f).sum : ℚ) : ℝ) = (L.map fun x => (f x : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem certContinuous (σ : Substitution (Fin d)) (h : ℕ) :
    Continuous (fun z => frobeniusNorm (additiveFourierProduct σ h z)) := by
  have hB : Continuous (fun z => additiveFourierProduct σ h z) := by
    refine continuous_matrix fun i j => ?_
    exact continuous_wordFourier
      (fun (z : Fin d → FrequencyCircle) a => (fourier 1 (z a) : ℂ))
      (fun a => (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply a)) _ j
  unfold frobeniusNorm
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (hB.matrix_elem i j).norm.pow 2

/-- The exact squared norm at the grid point `m / N`. -/
noncomputable def certExactSq (σ : Substitution (Fin d)) (h : ℕ) {N : ℕ}
    (m : Fin d → Fin N) : ℝ :=
  ∑ i, ∑ j, ((certFreqs σ h i j).map fun k => ((certFreqs σ h i j).map fun k' =>
    Real.cos (2 * Real.pi * (certDot k (certGridPt m) - certDot k' (certGridPt m)))).sum).sum

theorem certPhase_cast (N : ℕ) (m : Fin d → Fin N) (k k' : Fin d → ℕ) :
    ((((∑ a, ((k a : ℤ) - (k' a : ℤ)) * ((m a : ℕ) : ℤ) : ℤ) : ℚ) / N : ℚ) : ℝ) =
      certDot k (certGridPt m) - certDot k' (certGridPt m) := by
  simp only [certDot, certGridPt, ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => by ring

private theorem certGridSq_cast (σ : Substitution (Fin d)) (h N P : ℕ) (m : Fin d → Fin N) :
    ((certGridSq σ h N P m : ℚ) : ℝ) =
      ∑ i, ∑ j, ((certFreqs σ h i j).map fun k => ((certFreqs σ h i j).map fun k' =>
        (certCosUp (((∑ a, ((k a : ℤ) - (k' a : ℤ)) * ((m a : ℕ) : ℤ) : ℤ) : ℚ) / N) P : ℝ)).sum).sum
      := by
  rw [certGridSq, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only
  rw [certCast_list_sum]
  congr 1; apply List.map_congr_left; intro k _
  rw [certCast_list_sum]

theorem certExactSq_le (σ : Substitution (Fin d)) (h N P : ℕ) (m : Fin d → Fin N) :
    certExactSq σ h m ≤ (certGridSq σ h N P m : ℝ) := by
  rw [certGridSq_cast, certExactSq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine List.sum_le_sum fun k _ => List.sum_le_sum fun k' _ => ?_
  rw [← certPhase_cast]
  exact cos_le_certCosUp _ _

theorem certExactSq_nonneg (σ : Substitution (Fin d)) (h : ℕ) {N : ℕ}
    (m : Fin d → Fin N) : 0 ≤ certExactSq σ h m := by
  rw [certExactSq, certSq_eq]; positivity

theorem certFrob_grid (σ : Substitution (Fin d)) (h : ℕ) {N : ℕ} (m : Fin d → Fin N) :
    frobeniusNorm (additiveFourierProduct σ h (certTorus (certGridPt m))) =
      Real.sqrt (certExactSq σ h m) := by
  rw [certFrob_eq]; rfl

theorem certFrob_grid_le (σ : Substitution (Fin d)) (h N P : ℕ) (m : Fin d → Fin N) :
    frobeniusNorm (additiveFourierProduct σ h (certTorus (certGridPt m))) ≤
      (certSqrtUp (certGridSq σ h N P m) P : ℝ) := by
  rw [certFrob_grid]
  exact (Real.sqrt_le_sqrt (certExactSq_le σ h N P m)).trans (sqrt_le_certSqrtUp _ _)

theorem certGridSq_tendsto (σ : Substitution (Fin d)) (h N : ℕ) (m : Fin d → Fin N) :
    Tendsto (fun P => (certGridSq σ h N P m : ℝ)) atTop (𝓝 (certExactSq σ h m)) := by
  simp_rw [certGridSq_cast]
  rw [certExactSq]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  refine tendsto_list_sum _ fun k _ => tendsto_list_sum _ fun k' _ => ?_
  rw [← certPhase_cast]
  exact certCosUp_tendsto _

theorem certSqrtUp_nonneg (q : ℚ) (P : ℕ) : 0 ≤ certSqrtUp q P := by
  rw [certSqrtUp]; positivity

theorem certGridMean_nonneg (σ : Substitution (Fin d)) (h N P : ℕ) :
    0 ≤ certGridMean σ h N P := by
  rw [certGridMean]
  exact div_nonneg (Finset.sum_nonneg fun m _ => certSqrtUp_nonneg _ _) (by positivity)

/-- The Lipschitz hypothesis of the grid lemma for `‖B_h‖_F`. -/
theorem certLip (σ : Substitution (Fin d)) (h : ℕ) :
    ∀ x y : Fin d → ℝ, ∀ δ : ℝ, (∀ a, |x a - y a| ≤ δ) →
      frobeniusNorm (additiveFourierProduct σ h (certTorus x)) ≤
        frobeniusNorm (additiveFourierProduct σ h (certTorus y)) +
          2 * Real.pi * certLipCount σ h * δ :=
  fun x y δ hδ => certFrob_lipschitz σ h x y δ hδ

/-- Paper: e:integral-certificate. The integral is at most the rational bound `q`. -/
theorem certIntegral_le_bound (σ : Substitution (Fin d)) {h N : ℕ} (hN : 1 ≤ N) (P : ℕ) :
    (∫ z, frobeniusNorm (additiveFourierProduct σ h z) ∂letterTorusHaar d) ≤
      (certBound σ h N P : ℝ) := by
  have hg := abs_le.1 (certGrid_bound _ (certContinuous σ h) _ (certLip σ h) N hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : (∑ m : Fin d → Fin N,
      frobeniusNorm (additiveFourierProduct σ h (certTorus (certGridPt m)))) / (N : ℝ) ^ d ≤
        (certGridMean σ h N P : ℝ) := by
    rw [certGridMean]; push_cast
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun m _ => certFrob_grid_le σ h N P m) (by positivity)
  have hlip : 2 * Real.pi * (certLipCount σ h : ℝ) / (2 * N) ≤ 4 * (certLipCount σ h : ℝ) / N := by
    have hK : (0 : ℝ) ≤ certLipCount σ h := by positivity
    rw [show 2 * Real.pi * (certLipCount σ h : ℝ) / (2 * N) = Real.pi * certLipCount σ h / N by
      field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Real.pi_le_four hK) hNpos.le
  rw [certBound]; push_cast
  linarith [hg.2]

/-! ### Soundness -/

theorem certRpow_sq (θ : ℝ) (hθ : 0 < θ) (h : ℕ) :
    (θ ^ ((h : ℝ) / 2)) ^ 2 = θ ^ h := by
  rw [← Real.rpow_natCast (θ ^ ((h : ℝ) / 2)), ← Real.rpow_mul hθ.le]
  norm_num

/-- Paper: e:effective. A passing certificate proves the strict finite-level integral
inequality. -/
theorem certPasses_sound {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) {h N P k : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N)
    (hpass : certPasses σ h N P k = true) :
    (∫ z, frobeniusNorm (additiveFourierProduct σ h z) ∂letterTorusHaar d) <
      θ ^ ((h : ℝ) / 2) := by
  have hθ0 : 0 < θ := lt_trans one_pos hθ.1
  have hA : 0 < θ ^ ((h : ℝ) / 2) := Real.rpow_pos_of_pos hθ0 _
  have hI := certIntegral_le_bound σ hN P (h := h)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : (fun z : Fin 0 → FrequencyCircle => frobeniusNorm (additiveFourierProduct σ h z)) =
        fun _ => 0 := funext fun z => by simp [frobeniusNorm]
    rw [this, integral_zero]; exact hA
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, hi₀⟩ := certLength_le_pow σ θ hθ
  have htest := of_decide_eq_true hpass i₀
  rw [certLengths_getD] at htest
  set q := certBound σ h N P
  have hq : (q : ℝ) ^ (2 * k) < θ ^ (h * k) := by
    have := (Rat.cast_lt (K := ℝ)).2 htest
    push_cast at this
    exact this.trans_le (hi₀ (h * k))
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hq
  rcases lt_or_ge (q : ℝ) 0 with hneg | hpos
  · linarith
  have hsq : (q : ℝ) ^ 2 < θ ^ h := by
    rw [pow_mul, pow_mul] at hq
    exact lt_of_pow_lt_pow_left₀ k (by positivity) hq
  have : (q : ℝ) < θ ^ ((h : ℝ) / 2) := by
    rw [← certRpow_sq θ hθ0 h] at hsq
    exact lt_of_pow_lt_pow_left₀ 2 hA.le hsq
  linarith

/-- Paper: e:effective. A successful search step proves `FiniteGap`. -/
theorem certSearch_sound {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) {n : ℕ} (hn : certSearch σ n = true) : FiniteGap σ θ :=
  ⟨_, Nat.le_add_left 1 _, certPasses_sound σ θ hprim hθ (Nat.le_add_left 1 _)
    (Nat.le_add_left 1 _) hn⟩

/-! ### Termination -/

private theorem certSearch_pair (σ : Substitution (Fin d)) (h N P k : ℕ) :
    certSearch σ (Nat.pair h (Nat.pair N (Nat.pair P k))) = certPasses σ (h + 1) (N + 1) P k := by
  simp [certSearch, Nat.unpair_pair]

/-- Paper: e:effective. The certificate search halts: under `FiniteGap` some tuple passes. -/
theorem certSearch_terminates {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hgap : FiniteGap σ θ) :
    ∃ n, certSearch σ n = true := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, ?_⟩
    unfold certSearch certPasses
    exact decide_eq_true fun i => Fin.elim0 i
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨h, hh, hgap⟩ := hgap
  have hθ0 : 0 < θ := lt_trans one_pos hθ.1
  set I := ∫ z, frobeniusNorm (additiveFourierProduct σ h z) ∂letterTorusHaar d
  set A := θ ^ ((h : ℝ) / 2)
  have hA : 0 < A := Real.rpow_pos_of_pos hθ0 _
  set G := A - I
  have hG : 0 < G := by simp only [G]; linarith
  set K : ℝ := ((certLipCount σ h : ℕ) : ℝ)
  have hK : 0 ≤ K := by positivity
  -- the grid size
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (24 * K / G)
  set N := n₀ + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 n₀
  have hNpos : (0 : ℝ) < N := by positivity
  have hNG : 8 * K / N < G / 3 := by
    rw [div_lt_div_iff₀ hNpos (by norm_num)]
    have : 24 * K / G < N := by simp only [N]; push_cast; linarith
    rw [div_lt_iff₀ hG] at this; linarith
  have hgrid := abs_le.1 (certGrid_bound _ (certContinuous σ h) _ (certLip σ h) N hN)
  set E := (∑ m : Fin d → Fin N,
      frobeniusNorm (additiveFourierProduct σ h (certTorus (certGridPt m)))) / (N : ℝ) ^ d
  have hE : E ≤ I + Real.pi * K / N := by
    have : 2 * Real.pi * K / (2 * N) = Real.pi * K / N := by field_simp
    linarith [hgrid.1]
  -- the precision
  have hmean : Tendsto (fun P => (certGridMean σ h N P : ℝ)) atTop (𝓝 E) := by
    have : ∀ P, (certGridMean σ h N P : ℝ) = (∑ m : Fin d → Fin N,
        (certSqrtUp (certGridSq σ h N P m) P : ℝ)) / (N : ℝ) ^ d := fun P => by
      rw [certGridMean]; push_cast; rfl
    simp_rw [this]
    refine (tendsto_finsetSum _ fun m _ => ?_).div_const _
    rw [certFrob_grid]
    exact certSqrtUp_tendsto _ _ (certExactSq_nonneg σ h m) (certGridSq_tendsto σ h N m)
  obtain ⟨P, hP⟩ := (hmean.eventually (gt_mem_nhds (show E < E + G / 3 by linarith))).exists
  -- the bound `q`
  set q := certBound σ h N P
  have hq0 : (0 : ℝ) ≤ q := by
    have := certGridMean_nonneg σ h N P
    simp only [q, certBound]; push_cast
    have : (0 : ℝ) ≤ certGridMean σ h N P := by exact_mod_cast this
    positivity
  have hqA : (q : ℝ) < A := by
    simp only [q, certBound]; push_cast
    have : Real.pi * K / N + 4 * K / N ≤ 8 * K / N := by
      rw [← add_div]; gcongr; nlinarith [Real.pi_le_four]
    linarith
  have hθh : 0 < θ ^ h := pow_pos hθ0 h
  have hsq : (q : ℝ) ^ 2 < θ ^ h := by
    rw [← certRpow_sq θ hθ0 h]; exact pow_lt_pow_left₀ hqA hq0 two_ne_zero
  -- the Perron exponent
  obtain ⟨ρ, hρ, hlen⟩ := certLength_ge_pow σ θ hθ
  set lam := (q : ℝ) ^ 2 / θ ^ h
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam < 1 := by rw [div_lt_one hθh]; exact hsq
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hρ hlam1
  set k := k₀ + 1
  have hlamk : lam ^ k < ρ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hlam0 hlam1.le (Nat.le_succ k₀)) hk₀
  refine ⟨Nat.pair (h - 1) (Nat.pair (N - 1) (Nat.pair P k)), ?_⟩
  rw [certSearch_pair, Nat.sub_add_cancel hh, Nat.sub_add_cancel hN]
  refine decide_eq_true fun i => ?_
  rw [certLengths_getD]
  rw [← Rat.cast_lt (K := ℝ)]; push_cast
  have hθhk : 0 < θ ^ (h * k) := pow_pos hθ0 _
  have e : (q : ℝ) ^ (2 * k) = lam ^ k * θ ^ (h * k) := by
    simp only [lam]
    rw [div_pow, pow_mul, pow_mul, div_mul_cancel₀ _ (pow_pos hθh k).ne']
  rw [e]
  calc lam ^ k * θ ^ (h * k) < ρ * θ ^ (h * k) := mul_lt_mul_of_pos_right hlamk hθhk
    _ ≤ _ := hlen (h * k) i

/-! ### Examples (checked with `#eval`, not part of the build)

```
def fib : Substitution (Fin 2) := fun i => if i = 0 then [0, 1] else [0]
#eval certFreqs fib 3 0 0 |>.map (fun k => (k 0, k 1))   -- [(0, 0), (1, 1), (2, 1)]
#eval certPasses fib 1 2 2 1                              -- false
#eval (List.range 30).map (certSearch fib)                -- all false (fast)
def dbl : Substitution (Fin 1) := fun _ => [0, 0]
#eval certPasses dbl 1 64 10 1                            -- true: q ≈ 1.3359, q² < 2
#eval certSearch dbl (Nat.pair 0 (Nat.pair 63 (Nat.pair 10 1)))   -- true
```
-/

end GelfondSarnak.Spectral
