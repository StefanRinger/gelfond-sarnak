import GelfondSarnak.PisotNumeration.CNegSDig
import GelfondSarnak.PisotNumeration.CSepRho
import GelfondSarnak.PisotNumeration.CAlgNorm

/-!
# Case (B) sampling: Lemma `c:preperiod-entry`

Paper, Lemma `c:preperiod-entry` ("The finite preperiod and its entry state"). For an integer
`v ≥ 0` the greedy remainder `r_{−j}(v)` (`ccharRemNeg`) is the element
`ρ_j = vβ^j − ∑_{i < t + j} e_{i−j}(v) β^i` of `ℤ[β]` (`cnegSRemE`, `t` the leading place).

* `cnegS_remE_coe`, `cnegS_remE_emb`: its real value and its conjugates;
* `cnegS_remE_conj`: `|σ(r_{−j}(v)) − vσ(β)^j| ≤ ⌊β⌋/(1 − |σ(β)|)`;
* `cnegS_remE_periodic_conj`: a periodic remainder has all conjugates at most
  `⌊β⌋/(1 − |σ(β)|)`;
* `cnegS_exists_periodic`: the remainders take finitely many values, so some `r_{−j}(v)` is
  periodic (the expansion is eventually periodic);
* `cnegS_entry_ge`: if `ρ^J v > 2⌊β⌋/(1 − ρ)` then `J ≤ j(v)`;
* `cnegSDeep`, `cnegS_entry_deep`: the digits from `−J` down to the entry state and the entry
  label are a function `Φ(r_{−J}(v))` of the remainder at `−J`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [hβF : Fact (IsIntegral ℤ β)]

/-- The remainder `r_{−j}(v)` as an element of `ℤ[β] ⊆ ℚ(β)`. -/
def cnegSRemE (v : ℤ) (j : ℕ) : Fld β :=
  (v : Fld β) * gen β ^ j -
    ∑ i ∈ range (topPlace β (v : ℝ) + j), (cqDig β (v : ℝ) (-(j : ℤ) + i) : Fld β) * gen β ^ i

omit hβF in
/-- The value identity `x β^j = ∑_{i<t+j} e_{i−j} β^i + r_{−j}`. -/
theorem cnegS_value (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    x * β ^ j = ∑ i ∈ range (topPlace β x + j), (cqDig β x (-(j : ℤ) + i) : ℝ) * β ^ i +
      ccharRemNeg β x j := by
  have hb : 0 < β := by linarith
  have h := cq_value hβ hx (-(j : ℤ)) (topPlace β x + j)
  rw [show -(j : ℤ) + ((topPlace β x + j : ℕ) : ℤ) = (topPlace β x : ℤ) by push_cast; ring,
    cqRem_top, zpow_natCast, div_mul_cancel₀ _ (pow_pos hb _).ne', cqRem_neg_eq hβ hx] at h
  have hj : (β ^ j : ℝ) ≠ 0 := (pow_pos hb _).ne'
  have h' := congrArg (· * β ^ j) h
  simp only [add_mul, Finset.sum_mul] at h'
  rw [h']
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    congr 1
    rw [zpow_add₀ hb.ne', zpow_neg, zpow_natCast, zpow_natCast]
    field_simp
  · rw [zpow_neg, zpow_natCast]; field_simp

theorem cnegS_remE_coe (hβ : 1 < β) {v : ℤ} (hv : 0 ≤ v) (j : ℕ) :
    ((cnegSRemE v j : Fld β) : ℝ) = ccharRemNeg β (v : ℝ) j := by
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  have h := cnegS_value hβ hx j
  unfold cnegSRemE
  push_cast
  rw [coe_gen]
  linarith

omit hβF in
theorem cnegS_remE_emb (σ : Emb β) (v : ℤ) (j : ℕ) :
    σ (cnegSRemE v j) = (v : ℂ) * σ (gen β) ^ j -
      ∑ i ∈ range (topPlace β (v : ℝ) + j), (cqDig β (v : ℝ) (-(j : ℤ) + i) : ℂ) *
        σ (gen β) ^ i := by
  unfold cnegSRemE
  simp only [map_sub, map_mul, map_intCast, map_pow, map_sum, map_natCast]

omit hβF in
/-- A geometric sum of digits: `‖∑_{i<n} e_i z^i‖ ≤ ⌊β⌋ (1 − |z|^n)/(1 − |z|)`. -/
theorem cnegS_digit_geom (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℤ) (z : ℂ) (hz : ‖z‖ < 1)
    (n : ℕ) :
    ‖∑ i ∈ range n, (cqDig β x (f i) : ℂ) * z ^ i‖ ≤
      ⌊β⌋₊ * ((1 - ‖z‖ ^ n) / (1 - ‖z‖)) := by
  have hz1 : 0 < 1 - ‖z‖ := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hgeom : ∑ i ∈ range n, ‖z‖ ^ i = (1 - ‖z‖ ^ n) / (1 - ‖z‖) := by
    rw [geom_sum_eq (by linarith : ‖z‖ ≠ 1), div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [← hgeom, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cqDig_le hβ hx (f i)) (by positivity)

/-- Paper: c:preperiod-entry, the conjugate estimate
`|σ(r_{−j}(v)) − vσ(β)^j| ≤ ⌊β⌋/(1 − |σ(β)|)`. -/
theorem cnegS_remE_conj (hβ : 1 < β) {v : ℤ} (hv : 0 ≤ v) (σ : Emb β)
    (hσ : ‖σ (gen β)‖ < 1) (j : ℕ) :
    ‖σ (cnegSRemE v j) - (v : ℂ) * σ (gen β) ^ j‖ ≤ ⌊β⌋₊ / (1 - ‖σ (gen β)‖) := by
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  have hz1 : 0 < 1 - ‖σ (gen β)‖ := by linarith
  rw [cnegS_remE_emb, sub_sub_cancel_left, norm_neg]
  refine (cnegS_digit_geom hβ hx (fun i => -(j : ℤ) + i) _ hσ _).trans ?_
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hz1.le
  have : 0 ≤ ‖σ (gen β)‖ ^ (topPlace β (v : ℝ) + j) := by positivity
  have h0 : (0 : ℝ) ≤ ⌊β⌋₊ := Nat.cast_nonneg _
  nlinarith

/-- `r_{−(j+p)} = β^p r_{−j} − ∑_{i<p} e_{i−j−p} β^i` in `ℤ[β]`. -/
theorem cnegS_remE_add (hβ : 1 < β) {v : ℤ} (hv : 0 ≤ v) (j p : ℕ) :
    cnegSRemE v (j + p) = gen β ^ p * cnegSRemE v j -
      ∑ i ∈ range p, (cqDig β (v : ℝ) (-((j + p : ℕ) : ℤ) + i) : Fld β) * gen β ^ i := by
  have hb : 0 < β := by linarith
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  apply Subtype.val_injective
  have h1 := cnegS_remE_coe hβ hv (j + p)
  have h2 := cnegS_remE_coe hβ hv j
  change ((cnegSRemE v (j + p) : Fld β) : ℝ) = ((gen β ^ p * cnegSRemE v j -
      ∑ i ∈ range p, (cqDig β (v : ℝ) (-((j + p : ℕ) : ℤ) + i) : Fld β) * gen β ^ i : Fld β) : ℝ)
  push_cast
  rw [h1, h2, coe_gen]
  have h := cq_value hβ hx (-((j + p : ℕ) : ℤ)) p
  rw [show -((j + p : ℕ) : ℤ) + (p : ℤ) = -(j : ℤ) by push_cast; ring, cqRem_neg_eq hβ hx,
    cqRem_neg_eq hβ hx] at h
  have hjp : (β ^ (j + p) : ℝ) ≠ 0 := (pow_pos hb _).ne'
  have e1 : ∀ i : ℕ, β ^ (-((j + p : ℕ) : ℤ) + (i : ℤ)) * β ^ (j + p) = β ^ i := fun i => by
    rw [zpow_add₀ hb.ne', zpow_neg, zpow_natCast, zpow_natCast]; field_simp
  have e2 : β ^ (-(j : ℤ)) * β ^ (j + p) = β ^ p := by
    rw [zpow_neg, zpow_natCast, pow_add]; field_simp
  have e3 : β ^ (-((j + p : ℕ) : ℤ)) * β ^ (j + p) = 1 := by
    rw [zpow_neg, zpow_natCast]; field_simp
  have h' := congrArg (· * β ^ (j + p)) h
  simp only [add_mul, Finset.sum_mul, mul_assoc, e1, e2, e3, mul_one] at h'
  push_cast at h'
  linarith

/-- Paper: c:preperiod-entry. A periodic remainder has all conjugates at most
`⌊β⌋/(1 − |σ(β)|)`. -/
theorem cnegS_remE_periodic_conj (hβ : 1 < β) {v : ℤ} (hv : 0 ≤ v) {j p : ℕ} (hp : 0 < p)
    (hper : (betaMap β)^[p] (ccharRemNeg β (v : ℝ) j) = ccharRemNeg β (v : ℝ) j)
    (σ : Emb β) (hσ : ‖σ (gen β)‖ < 1) :
    ‖σ (cnegSRemE v j)‖ ≤ ⌊β⌋₊ / (1 - ‖σ (gen β)‖) := by
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  set q := ‖σ (gen β)‖ with hq
  have hq0 : 0 ≤ q := norm_nonneg _
  have hz1 : 0 < 1 - q := by linarith
  have hqp : q ^ p < 1 := pow_lt_one₀ hq0 hσ hp.ne'
  have hqp1 : 0 < 1 - q ^ p := by linarith
  have heq : cnegSRemE (β := β) v (j + p) = cnegSRemE v j := by
    apply Subtype.val_injective
    show ((cnegSRemE v (j + p) : Fld β) : ℝ) = ((cnegSRemE v j : Fld β) : ℝ)
    rw [cnegS_remE_coe hβ hv, cnegS_remE_coe hβ hv]
    unfold ccharRemNeg
    rw [add_comm j p, Function.iterate_add_apply]
    exact hper
  have hrel := cnegS_remE_add hβ hv j p
  rw [heq] at hrel
  have hσr := congrArg σ hrel
  simp only [map_sub, map_mul, map_pow, map_sum, map_natCast] at hσr
  set S := ∑ i ∈ range p, (cqDig β (v : ℝ) (-((j + p : ℕ) : ℤ) + i) : ℂ) * σ (gen β) ^ i
  have hS : ‖S‖ ≤ ⌊β⌋₊ * ((1 - q ^ p) / (1 - q)) :=
    cnegS_digit_geom hβ hx (fun i => -((j + p : ℕ) : ℤ) + i) _ hσ p
  have h1 : σ (cnegSRemE v j) * (1 - σ (gen β) ^ p) = -S := by linear_combination hσr
  have h2 : 1 - q ^ p ≤ ‖1 - σ (gen β) ^ p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (σ (gen β) ^ p)
    rw [norm_one, norm_pow] at this
    linarith
  have h3 : ‖σ (cnegSRemE v j)‖ * (1 - q ^ p) ≤ ⌊β⌋₊ * ((1 - q ^ p) / (1 - q)) := by
    calc ‖σ (cnegSRemE v j)‖ * (1 - q ^ p) ≤ ‖σ (cnegSRemE v j)‖ * ‖1 - σ (gen β) ^ p‖ :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖S‖ := by rw [← norm_mul, h1, norm_neg]
      _ ≤ _ := hS
  have h4 : ⌊β⌋₊ * ((1 - q ^ p) / (1 - q)) = (⌊β⌋₊ / (1 - q)) * (1 - q ^ p) := by
    field_simp
  rw [h4] at h3
  exact le_of_mul_le_mul_right h3 hqp1

/-- The remainders are algebraic integers. -/
theorem cnegS_remE_integral (v : ℤ) (j : ℕ) : IsIntegral ℤ (cnegSRemE v j : Fld β) := by
  unfold cnegSRemE
  refine IsIntegral.sub (IsIntegral.mul (calg_isIntegral_intCast v)
    (IsIntegral.pow isIntegral_gen _)) (IsIntegral.sum _ fun i _ => ?_)
  refine IsIntegral.mul ?_ (IsIntegral.pow isIntegral_gen _)
  have := calg_isIntegral_intCast (β := β) ((cqDig β (v : ℝ) (-(j : ℤ) + i) : ℕ) : ℤ)
  simpa using this

/-- Paper: c:preperiod-entry. Some remainder `r_{−j}(v)` is periodic: the remainders are
algebraic integers with bounded conjugates, hence take finitely many values. -/
theorem cnegS_exists_periodic (hP : IsPisot β) (hd : 2 ≤ dimP β) {v : ℤ} (hv : 0 ≤ v) :
    ∃ j p : ℕ, 0 < p ∧ (betaMap β)^[p] (ccharRemNeg β (v : ℝ) j) = ccharRemNeg β (v : ℝ) j := by
  have hβ : 1 < β := hP.2.1
  have hρ := csep_rho_lt_one hP hd
  set C : ℝ := ⌊β⌋₊ / (1 - csampRho β) with hC
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (by linarith)
  set B : ℝ := |(v : ℝ)| + C + 1 with hB
  have hfin := NumberField.Embeddings.finite_of_norm_le (Fld β) ℂ B
  have hmem : ∀ j : ℕ, cnegSRemE v j ∈
      {x : Fld β | IsIntegral ℤ x ∧ ∀ φ : Fld β →+* ℂ, ‖φ x‖ ≤ B} := by
    intro j
    refine ⟨cnegS_remE_integral v j, fun φ => ?_⟩
    set σ : Emb β := φ.toRatAlgHom with hσdef
    have hφ : φ (cnegSRemE v j) = σ (cnegSRemE v j) := rfl
    rw [hφ]
    by_cases hσ : σ = realEmb β
    · rw [hσ, realEmb_apply, Complex.norm_real, Real.norm_eq_abs, cnegS_remE_coe hβ hv]
      have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
      have hm := (cqRem_mem hβ hx (-(j : ℤ)))
      rw [cqRem_neg_eq hβ hx] at hm
      rw [abs_of_nonneg hm.1]
      have : 0 ≤ |(v : ℝ)| := abs_nonneg _
      linarith [hm.2]
    · have hs := norm_emb_gen_lt_one hP σ hσ
      have hle := csep_le_rho hσ
      have h1 := cnegS_remE_conj hβ hv σ hs j
      have h2 : ⌊β⌋₊ / (1 - ‖σ (gen β)‖) ≤ C :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
      have h3 : ‖(v : ℂ) * σ (gen β) ^ j‖ ≤ |(v : ℝ)| := by
        rw [norm_mul, norm_pow, Complex.norm_intCast]
        have : ‖σ (gen β)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hs.le
        have h0 : 0 ≤ |(v : ℝ)| := abs_nonneg _
        nlinarith
      have h4 := norm_le_norm_add_norm_sub' (σ (cnegSRemE v j)) ((v : ℂ) * σ (gen β) ^ j)
      linarith
  obtain ⟨a, b, hab, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨a, b - a, by omega, ?_⟩
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  have := congrArg (fun x : Fld β => (x : ℝ)) heq
  simp only [cnegS_remE_coe hβ hv] at this
  have hiter : (betaMap β)^[b - a] (ccharRemNeg β (v : ℝ) a) = ccharRemNeg β (v : ℝ) b := by
    unfold ccharRemNeg
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
  rw [hiter, ← this]

/-- Paper: c:preperiod-entry. If `ρ^J v > 2⌊β⌋/(1 − ρ)`, then the first periodic state is
below `−J`: `J ≤ j(v)`. -/
theorem cnegS_entry_ge (hP : IsPisot β) (hd : 2 ≤ dimP β) {v : ℤ} (hv : 0 ≤ v) {J : ℕ}
    (hJ : 2 * (⌊β⌋₊ / (1 - csampRho β)) < csampRho β ^ J * v) :
    J ≤ ccharEntryIndex β (v : ℝ) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨σ₀, hσ₀, hρ₀⟩ := csep_rho_attained hd
  have hρ := csep_rho_lt_one hP hd
  have hρ0 : 0 ≤ csampRho β := hρ₀ ▸ norm_nonneg _
  have hne : {j : ℕ | ∃ p : ℕ, 0 < p ∧
      (betaMap β)^[p] (ccharRemNeg β (v : ℝ) j) = ccharRemNeg β (v : ℝ) j}.Nonempty := by
    obtain ⟨j, p, hp, h⟩ := cnegS_exists_periodic hP hd hv
    exact ⟨j, p, hp, h⟩
  obtain ⟨p, hp, hper⟩ : ∃ p : ℕ, 0 < p ∧ (betaMap β)^[p]
      (ccharRemNeg β (v : ℝ) (ccharEntryIndex β (v : ℝ))) =
        ccharRemNeg β (v : ℝ) (ccharEntryIndex β (v : ℝ)) := Nat.sInf_mem hne
  by_contra hlt
  push Not at hlt
  set j := ccharEntryIndex β (v : ℝ) with hjdef
  have hs : ‖σ₀ (gen β)‖ < 1 := by rw [hρ₀]; exact hρ
  have h1 := cnegS_remE_periodic_conj hβ hv hp hper σ₀ hs
  have h2 := cnegS_remE_conj hβ hv σ₀ hs j
  rw [hρ₀] at h1 h2
  have h3 : ‖(v : ℂ) * σ₀ (gen β) ^ j‖ = csampRho β ^ j * v := by
    rw [norm_mul, norm_pow, hρ₀, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hv)]
    ring
  have h4 := norm_le_norm_add_norm_sub' ((v : ℂ) * σ₀ (gen β) ^ j) (σ₀ (cnegSRemE v j))
  rw [norm_sub_rev] at h4
  have h5 : csampRho β ^ J * v ≤ csampRho β ^ j * v := by
    have : csampRho β ^ J ≤ csampRho β ^ j := pow_le_pow_of_le_one hρ0 hρ.le hlt.le
    exact mul_le_mul_of_nonneg_right this (by exact_mod_cast hv)
  rw [h3] at h4
  linarith

/-! ### The deep part -/

/-- The entry index of a remainder `x`: the least `i` with `T^i x` periodic. -/
def cnegSEntry (β x : ℝ) : ℕ :=
  sInf {i : ℕ | ∃ p : ℕ, 0 < p ∧ (betaMap β)^[p] ((betaMap β)^[i] x) = (betaMap β)^[i] x}

/-- Paper: c:arithmetic-sampling, case (B), the deep terminal part
`Φ(x) = ∑_{i < E(x)} ⌊β T^i x⌋ + λ(T^{E(x)} x)`: the digits of `x` down to its first periodic
state and the entry label. -/
def cnegSDeep (β : ℝ) (lam : ℝ → ℤ) (x : ℝ) : ℤ :=
  (∑ i ∈ range (cnegSEntry β x), (⌊β * (betaMap β)^[i] x⌋₊ : ℤ)) +
    lam ((betaMap β)^[cnegSEntry β x] x)

/-- Paper: c:preperiod-entry / c:arithmetic-sampling. If the entry index is at least `J`,
the digits from `−J` down to the entry state and the entry label are `Φ(r_{−J}(v))`. -/
theorem cnegS_entry_deep (hP : IsPisot β) (hd : 2 ≤ dimP β) {v : ℤ} (hv : 0 ≤ v) (lam : ℝ → ℤ)
    {J : ℕ} (hJ : J ≤ ccharEntryIndex β (v : ℝ)) :
    (∑ i ∈ range (ccharEntryIndex β (v : ℝ)), (ccharNegDigit β (v : ℝ) i : ℤ)) +
        lam (ccharEntryState β (v : ℝ)) =
      (∑ i ∈ range J, (ccharNegDigit β (v : ℝ) i : ℤ)) +
        cnegSDeep β lam (ccharRemNeg β (v : ℝ) J) := by
  set x := ccharRemNeg β (v : ℝ) J with hx
  have hshift : ∀ i, ccharRemNeg β (v : ℝ) (J + i) = (betaMap β)^[i] x := fun i => by
    unfold ccharRemNeg
    rw [hx, ccharRemNeg, add_comm J i, Function.iterate_add_apply]
  set Sv := {j : ℕ | ∃ p : ℕ, 0 < p ∧
      (betaMap β)^[p] (ccharRemNeg β (v : ℝ) j) = ccharRemNeg β (v : ℝ) j} with hSv
  set Sx := {i : ℕ | ∃ p : ℕ, 0 < p ∧ (betaMap β)^[p] ((betaMap β)^[i] x) =
      (betaMap β)^[i] x} with hSx
  have hiff : ∀ i, i ∈ Sx ↔ J + i ∈ Sv := fun i => by
    simp only [hSx, hSv, Set.mem_ofPred_eq, hshift]
  have hne : Sv.Nonempty := by
    obtain ⟨j, p, hp, h⟩ := cnegS_exists_periodic hP hd hv
    exact ⟨j, p, hp, h⟩
  have hjv : ccharEntryIndex β (v : ℝ) = sInf Sv := rfl
  have hmem : sInf Sv ∈ Sv := Nat.sInf_mem hne
  have hE : cnegSEntry β x = ccharEntryIndex β (v : ℝ) - J := by
    have h1 : ccharEntryIndex β (v : ℝ) - J ∈ Sx := by
      rw [hiff, Nat.add_sub_cancel' hJ, hjv]; exact hmem
    have h2 : ∀ i ∈ Sx, ccharEntryIndex β (v : ℝ) - J ≤ i := fun i hi => by
      rw [hiff] at hi
      have := Nat.sInf_le hi
      rw [← hjv] at this
      omega
    exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨_, h1⟩ h2)
  unfold cnegSDeep
  rw [hE]
  have hdig : ∀ i, (ccharNegDigit β (v : ℝ) (J + i) : ℤ) = (⌊β * (betaMap β)^[i] x⌋₊ : ℤ) :=
    fun i => by unfold ccharNegDigit; rw [hshift]
  have hstate : ccharEntryState β (v : ℝ) = (betaMap β)^[ccharEntryIndex β (v : ℝ) - J] x := by
    unfold ccharEntryState
    rw [← hshift, Nat.add_sub_cancel' hJ]
  rw [hstate, ← Finset.sum_range_add_sum_Ico _ hJ, Finset.sum_Ico_eq_sum_range]
  simp only [hdig]
  ring

end GelfondSarnak.PisotNumeration
