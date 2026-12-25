import GelfondSarnak.PisotNumeration.CXFscDefs

/-!
# The finite data of the shift coding (`c:full-shift-coding`, `c:preperiod-entry`)

Paper, proof of Lemma `c:full-shift-coding`:

"For exact backward legality partition `[0,1)` at the forward greedy orbits of `0, 1` and the
entry states, retaining equality labels. These orbits are finite by the bounded-denominator
lattice argument of Lemma `c:preperiod-entry`. The cell of `(d+r)/β` is determined by the digit
and the cell of `r`: every comparison cuts at an included forward image of an endpoint. This
tests each greedy step exactly." and "The fixed embedding lattice therefore leaves finitely many
carries."

* `cxfscESet β`: the periodic greedy remainders `r_{−J}(v)` of nonnegative integers; finite
  (`cxfsc_ESet_finite`, c:preperiod-entry: "The entry states belong to a fixed finite set"),
  closed under `T_β` (`cxfsc_ESet_map`), containing every entry state (`cxfsc_entry_mem`).
* `cxfscPSet β`: the forward orbit `T(1), T²(1), …` of `1`, finite (`cxfsc_PSet_finite`), the
  cut points of the legality partition (the orbit of `0` is `{0}`, and the cut at an entry
  state is not needed: the reading compares with the exact entry state instead).
* `cxfscCell β x`: the cell of `x` (strict comparisons with the cut points), `cxfscPhi d κ` the
  cell of `(d + r)/β` from the cell `κ` of `r` (`cxfsc_cell_step`), and `cxfscLegal d κ` the
  exact backward-legality test `d + r < β` (`cxfsc_legal_iff`). Equality labels are not needed.
* `cxfscZSet β B`: algebraic integers of `ℚ(β)` with all conjugates at most `B` (the carries),
  finite (`cxfsc_ZSet_finite`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-- `x` is a periodic point of `T_β`. -/
def CXFscPer (β x : ℝ) : Prop := ∃ p : ℕ, 0 < p ∧ (betaMap β)^[p] x = x

theorem cxfsc_per_iterate {x : ℝ} (h : CXFscPer β x) (m : ℕ) : CXFscPer β ((betaMap β)^[m] x) := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p, hp, ?_⟩
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hx]

/-- Paper: c:preperiod-entry. The periodic greedy remainders of nonnegative integers. -/
def cxfscESet (β : ℝ) : Set ℝ :=
  {x | ∃ v J : ℕ, x = ccharRemNeg β (v : ℝ) J ∧ CXFscPer β x}

theorem cxfsc_remNeg_mem (hβ : 1 < β) (v J : ℕ) :
    0 ≤ ccharRemNeg β (v : ℝ) J ∧ ccharRemNeg β (v : ℝ) J < 1 := by
  have h := cqRem_mem hβ (Nat.cast_nonneg (α := ℝ) v) (-(J : ℤ))
  rwa [cqRem_neg_eq hβ (Nat.cast_nonneg v)] at h

theorem cxfsc_ESet_mem01 (hβ : 1 < β) {x : ℝ} (hx : x ∈ cxfscESet β) : 0 ≤ x ∧ x < 1 := by
  obtain ⟨v, J, rfl, -⟩ := hx
  exact cxfsc_remNeg_mem hβ v J

theorem cxfsc_ESet_per {x : ℝ} (hx : x ∈ cxfscESet β) : CXFscPer β x := by
  obtain ⟨_, _, _, h⟩ := hx
  exact h

theorem cxfsc_remNeg_succ (x : ℝ) (J : ℕ) :
    ccharRemNeg β x (J + 1) = betaMap β (ccharRemNeg β x J) := by
  unfold ccharRemNeg
  rw [Function.iterate_succ_apply']

theorem cxfsc_remNeg_add (x : ℝ) (J m : ℕ) :
    ccharRemNeg β x (J + m) = (betaMap β)^[m] (ccharRemNeg β x J) := by
  unfold ccharRemNeg
  rw [add_comm, Function.iterate_add_apply]

/-- The set of periodic remainders is closed under `T_β`. -/
theorem cxfsc_ESet_map {x : ℝ} (hx : x ∈ cxfscESet β) : betaMap β x ∈ cxfscESet β := by
  obtain ⟨v, J, rfl, hper⟩ := hx
  refine ⟨v, J + 1, (cxfsc_remNeg_succ _ J).symm, ?_⟩
  simpa using cxfsc_per_iterate hper 1

/-- The entry index is attained: `r_{−j(v)}(v)` is periodic. -/
theorem cxfsc_entry_per [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hd : 2 ≤ dimP β) (v : ℕ) :
    CXFscPer β (ccharEntryState β (v : ℝ)) := by
  have hne : {j : ℕ | ∃ p : ℕ, 0 < p ∧
      (betaMap β)^[p] (ccharRemNeg β (v : ℝ) j) = ccharRemNeg β (v : ℝ) j}.Nonempty := by
    obtain ⟨j, p, hp, h⟩ := cnegS_exists_periodic hP hd (v := (v : ℤ)) (Int.natCast_nonneg v)
    exact ⟨j, p, hp, by simpa using h⟩
  exact Nat.sInf_mem hne

/-- Below the entry index no remainder is periodic. -/
theorem cxfsc_not_per_lt {v : ℕ} {k : ℕ} (hk : k < ccharEntryIndex β (v : ℝ)) :
    ¬ CXFscPer β (ccharRemNeg β (v : ℝ) k) := fun h => Nat.notMem_of_lt_sInf hk h

theorem cxfsc_entry_mem [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hd : 2 ≤ dimP β) (v : ℕ) :
    ccharEntryState β (v : ℝ) ∈ cxfscESet β :=
  ⟨v, _, rfl, cxfsc_entry_per hP hd v⟩

/-- Remainders at or below the entry are periodic. -/
theorem cxfsc_remNeg_mem_ESet [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (v : ℕ) {k : ℕ} (hk : ccharEntryIndex β (v : ℝ) ≤ k) :
    ccharRemNeg β (v : ℝ) k ∈ cxfscESet β := by
  refine ⟨v, k, rfl, ?_⟩
  have h := cxfsc_per_iterate (cxfsc_entry_per hP hd v) (k - ccharEntryIndex β (v : ℝ))
  unfold ccharEntryState at h
  rwa [← cxfsc_remNeg_add, Nat.add_sub_cancel' hk] at h

/-- The forward orbit of `1` in `ℚ(β)`: `w_0 = 1`, `w_{n+1} = βw_n − ⌊βw_n⌋`. -/
def cxfscOrbOne (β : ℝ) : ℕ → Fld β
  | 0 => 1
  | n + 1 => gen β * cxfscOrbOne β n - ((⌊β * (cxfscOrbOne β n : ℝ)⌋ : ℤ) : Fld β)

theorem cxfsc_orbOne_coe (n : ℕ) : ((cxfscOrbOne β n : Fld β) : ℝ) = (betaMap β)^[n] 1 := by
  induction n with
  | zero => simp [cxfscOrbOne]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, cxfscOrbOne]
    push_cast
    rw [coe_gen]
    rfl

theorem cxfsc_iter_one_mem (n : ℕ) : 0 ≤ (betaMap β)^[n] 1 ∧ (betaMap β)^[n] 1 ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact ⟨betaMap_nonneg _ _, (betaMap_lt_one _ _).le⟩

theorem cxfsc_floor_le (hβ : 1 < β) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ ⌊β * t⌋ ∧ ⌊β * t⌋ ≤ (⌊β⌋₊ : ℤ) := by
  have hb : 0 ≤ β * t := mul_nonneg (by linarith) h0
  refine ⟨Int.floor_nonneg.mpr hb, ?_⟩
  rw [Int.natCast_floor_eq_floor (by linarith : (0 : ℝ) ≤ β)]
  exact Int.floor_le_floor (by nlinarith)

section Finite

variable [Fact (IsIntegral ℤ β)]

/-- Paper: c:preperiod-entry ("The entry states `C(v)` belong to a fixed finite set"): the
periodic remainders of nonnegative integers form a finite set. -/
theorem cxfsc_ESet_finite (hP : IsPisot β) (hd : 2 ≤ dimP β) : (cxfscESet β).Finite := by
  have hβ : 1 < β := hP.2.1
  have hρ := csep_rho_lt_one hP hd
  set C : ℝ := 1 + ⌊β⌋₊ / (1 - csampRho β) with hC
  refine ((finite_integral_bounded (β := β) C).image (fun u : Fld β => (u : ℝ))).subset ?_
  rintro x ⟨v, J, rfl, p, hp, hper⟩
  refine ⟨cnegSRemE (v : ℤ) J, ⟨cnegS_remE_integral _ _, fun σ => ?_⟩, ?_⟩
  · by_cases hσ : σ = realEmb β
    · rw [hσ, realEmb_apply, Complex.norm_real, Real.norm_eq_abs,
        cnegS_remE_coe hβ (Int.natCast_nonneg v)]
      have hm := cxfsc_remNeg_mem hβ v J
      rw [Int.cast_natCast, abs_of_nonneg hm.1]
      have : 0 ≤ ⌊β⌋₊ / (1 - csampRho β) := div_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith [hm.2]
    · have hs := norm_emb_gen_lt_one hP σ hσ
      have hle := csep_le_rho hσ
      have h1 := cnegS_remE_periodic_conj hβ (Int.natCast_nonneg v) hp
        (by simpa using hper) σ hs
      have h2 : ⌊β⌋₊ / (1 - ‖σ (gen β)‖) ≤ ⌊β⌋₊ / (1 - csampRho β) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
      linarith
  · simp [cnegS_remE_coe hβ (Int.natCast_nonneg v)]

/-- Paper: c:full-shift-coding. The cut points: the forward orbit `T(1), T²(1), …`. -/
def cxfscPSet (β : ℝ) : Set ℝ := {x | ∃ n : ℕ, x = (betaMap β)^[n + 1] 1}

/-- The forward orbit of `1` is finite (bounded-denominator lattice argument). -/
theorem cxfsc_PSet_finite (hP : IsPisot β) (hd : 2 ≤ dimP β) : (cxfscPSet β).Finite := by
  have hβ : 1 < β := hP.2.1
  have hρ := csep_rho_lt_one hP hd
  set C : ℝ := 1 + ⌊β⌋₊ / (1 - csampRho β) with hC
  have hC0 : 0 ≤ ⌊β⌋₊ / (1 - csampRho β) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hbound : ∀ (σ : Emb β), σ ≠ realEmb β → ∀ n, ‖σ (cxfscOrbOne β n)‖ ≤ C := by
    intro σ hσ n
    have hle := csep_le_rho hσ
    have hs0 : 0 ≤ ‖σ (gen β)‖ := norm_nonneg _
    induction n with
    | zero => simp [cxfscOrbOne, hC]; linarith
    | succ n ih =>
      have hm := cxfsc_iter_one_mem (β := β) n
      rw [← cxfsc_orbOne_coe] at hm
      have hf := cxfsc_floor_le hβ hm.1 hm.2
      rw [cxfscOrbOne, map_sub, map_mul, map_intCast]
      have h1 : ‖((⌊β * (cxfscOrbOne β n : ℝ)⌋ : ℤ) : ℂ)‖ ≤ ⌊β⌋₊ := by
        rw [Complex.norm_intCast]
        have : (|(⌊β * (cxfscOrbOne β n : ℝ)⌋ : ℝ)|) = ((⌊β * (cxfscOrbOne β n : ℝ)⌋ : ℤ) : ℝ) :=
          abs_of_nonneg (by exact_mod_cast hf.1)
        rw [this]
        exact_mod_cast hf.2
      calc ‖σ (gen β) * σ (cxfscOrbOne β n) - ((⌊β * (cxfscOrbOne β n : ℝ)⌋ : ℤ) : ℂ)‖
          ≤ ‖σ (gen β)‖ * ‖σ (cxfscOrbOne β n)‖ + ⌊β⌋₊ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
            linarith
        _ ≤ csampRho β * C + ⌊β⌋₊ := by
            have := mul_le_mul hle ih (norm_nonneg _) (by linarith)
            linarith
        _ ≤ C := by
            have e : csampRho β * C + ⌊β⌋₊ = C - (1 - csampRho β) := by
              have hne : (1 - csampRho β) ≠ 0 := by linarith
              rw [hC]; field_simp; ring
            have : 0 ≤ csampRho β := le_trans hs0 hle
            linarith
  have hint : ∀ n, IsIntegral ℤ (cxfscOrbOne β n) := by
    intro n
    induction n with
    | zero => exact isIntegral_one
    | succ n ih =>
      exact (isIntegral_gen.mul ih).sub (calg_isIntegral_intCast _)
  refine ((finite_integral_bounded (β := β) C).image (fun u : Fld β => (u : ℝ))).subset ?_
  rintro x ⟨n, rfl⟩
  refine ⟨cxfscOrbOne β (n + 1), ⟨hint _, fun σ => ?_⟩, cxfsc_orbOne_coe _⟩
  by_cases hσ : σ = realEmb β
  · rw [hσ, realEmb_apply, Complex.norm_real, Real.norm_eq_abs, cxfsc_orbOne_coe]
    have hm := cxfsc_iter_one_mem (β := β) (n + 1)
    rw [abs_of_nonneg hm.1]
    linarith [hm.2]
  · exact hbound σ hσ _

/-- The carries: algebraic integers with all conjugates at most `B`. -/
def cxfscZSet (β : ℝ) (B : ℝ) : Set (Fld β) :=
  {x | IsIntegral ℤ x ∧ ∀ ψ : Emb β, ‖ψ x‖ ≤ B}

theorem cxfsc_ZSet_finite (B : ℝ) : (cxfscZSet β B).Finite := finite_integral_bounded B

end Finite

/-! ### Cells and the exact backward-legality test -/

theorem cxfsc_PSet_map {x : ℝ} (hx : x ∈ cxfscPSet β) : betaMap β x ∈ cxfscPSet β := by
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n + 1, by rw [Function.iterate_succ_apply' _ (n + 1)]⟩

theorem cxfsc_PSet_one : betaMap β 1 ∈ cxfscPSet β := ⟨0, rfl⟩

theorem cxfsc_PSet_mem01 {x : ℝ} (hx : x ∈ cxfscPSet β) : 0 ≤ x ∧ x < 1 := by
  obtain ⟨n, rfl⟩ := hx
  rw [Function.iterate_succ_apply']
  exact ⟨betaMap_nonneg _ _, betaMap_lt_one _ _⟩

/-- The cut points as a type. -/
abbrev CXFscPt (β : ℝ) : Type := ↥(cxfscPSet β)

/-- The cell of `x`: its strict comparisons with the cut points. -/
def cxfscCell (β x : ℝ) : CXFscPt β → Bool := fun p => decide (x < (p : ℝ))

/-- The cell of `(d + r)/β` from the digit `d` and the cell `κ` of `r`. -/
def cxfscPhi (d : ℕ) (κ : CXFscPt β → Bool) : CXFscPt β → Bool := fun p =>
  if ⌊β * (p : ℝ)⌋₊ = d then κ ⟨betaMap β p, cxfsc_PSet_map p.2⟩
  else decide (d < ⌊β * (p : ℝ)⌋₊)

/-- The exact backward-legality test of the step `r ↦ (d + r)/β` (digit `d ≤ ⌊β⌋`). -/
def cxfscLegal (d : ℕ) (κ : CXFscPt β → Bool) : Prop :=
  d < ⌊β⌋₊ ∨ κ ⟨betaMap β 1, cxfsc_PSet_one⟩ = true

/-- Paper: c:full-shift-coding ("The cell of `(d+r)/β` is determined by the digit and the cell
of `r`"). -/
theorem cxfsc_cell_step (hβ : 1 < β) (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cxfscCell β (((d : ℝ) + r) / β) = cxfscPhi d (cxfscCell β r) := by
  have hb : 0 < β := by linarith
  funext p
  have hp := cxfsc_PSet_mem01 p.2
  have hbp : 0 ≤ β * (p : ℝ) := mul_nonneg hb.le hp.1
  have hfl := Nat.floor_le hbp
  have hfl' := Nat.lt_floor_add_one (β * (p : ℝ))
  have hT : betaMap β p = β * p - ⌊β * (p : ℝ)⌋₊ := by
    rw [betaMap, ← Int.natCast_floor_eq_floor hbp]; push_cast; ring
  have hiff : ((d : ℝ) + r) / β < p ↔ (d : ℝ) + r < β * p := by
    rw [div_lt_iff₀ hb, mul_comm]
  unfold cxfscCell cxfscPhi
  split_ifs with h
  · simp only [decide_eq_decide]
    rw [hiff, hT, h]
    constructor <;> intro h' <;> linarith
  · simp only [decide_eq_decide]
    rw [hiff]
    rcases Nat.lt_or_gt_of_ne h with h2 | h2
    · have h3 : (⌊β * (p : ℝ)⌋₊ : ℝ) + 1 ≤ d := by exact_mod_cast h2
      constructor
      · intro h'; linarith
      · intro h'; exact absurd h' (by omega)
    · have h3 : (d : ℝ) + 1 ≤ ⌊β * (p : ℝ)⌋₊ := by exact_mod_cast h2
      constructor
      · intro _; exact h2
      · intro _; linarith

/-- Paper: c:full-shift-coding ("This tests each greedy step exactly"): for a digit `d ≤ ⌊β⌋`
and `r ∈ [0,1)`, the test holds on the cell of `r` iff `(d + r)/β < 1`. -/
theorem cxfsc_legal_iff (hβ : 1 < β) {d : ℕ} (hd : d ≤ ⌊β⌋₊) {r : ℝ} (hr1 : r < 1) : cxfscLegal d (cxfscCell β r) ↔ (d : ℝ) + r < β := by
  have hT : betaMap β 1 = β - ⌊β⌋₊ := by
    rw [betaMap, mul_one, ← Int.natCast_floor_eq_floor (by linarith : (0 : ℝ) ≤ β)]
    push_cast; ring
  have hfl := Nat.floor_le (by linarith : (0 : ℝ) ≤ β)
  unfold cxfscLegal cxfscCell
  simp only [decide_eq_true_eq, hT]
  constructor
  · rintro (h | h)
    · have : (d : ℝ) + 1 ≤ ⌊β⌋₊ := by exact_mod_cast h
      linarith
    · have : (d : ℝ) ≤ ⌊β⌋₊ := by exact_mod_cast hd
      linarith
  · intro h
    rcases Nat.lt_or_ge d ⌊β⌋₊ with h' | h'
    · exact Or.inl h'
    · right
      have : d = ⌊β⌋₊ := le_antisymm hd h'
      subst this
      linarith

end GelfondSarnak.PisotNumeration
