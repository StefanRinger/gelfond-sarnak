import GelfondSarnak.PisotNumeration.CXFtbStatement
import GelfondSarnak.PisotNumeration.CNegSGrid
import GelfondSarnak.PisotNumeration.CNegSIdx

/-!
# The deep negative data

Paper, proof of Theorem `c:full-automata`, paragraph "Finite data for the projected output":
"From `ρ = r_{−K}(v)`: the deep reset `m` and `r_{−m} = T^{m−K}ρ`, the deep state `y_−` (the run
of the word from the entry to `−m`), and `C(v)`. All of these are functions of `ρ` when
`j(v) ≥ K`" (template `cnegS_entry_deep`), and paragraph "Quantitative evaluation of the
tables": "`r_{−JW}(v) = phys(cnegSDec B₀ W ⌊v q_{−JW}(1)⌋ (word))`, the word read from the grid".

* `cxftuDigWord β x i n`: the digits `⌊βT^t x⌋` of a remainder `x` at the depths
  `i + n − 1, …, i` (low first); `cxftu_negLFAt_eq` identifies them with the negative digits of
  `v` below the depth `K` when `x = r_{−K}(v)`.
* `cxftuDeepI`, `cxftuDeep`: the first deep reset in `[K, K + w]` and the deep data
  `(A₀^m Ξ(r_{−m})⁻¹, deep reset state, C(v))` as functions of `x = r_{−K}(v)`;
  `cxftu_deep_eq` identifies them.
* `cxftu_rem_decode`: on good grid cells `r_{−JW}(v)` is the decoded value of the frozen index
  and the grid reading.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ}

variable (β) in
/-- The digits `⌊β T^t x⌋` of `x` at the depths `i + n − 1, …, i`, read low first, as letters
(the word of the places `−(K+i+n), …, −(K+i+1)` when `x = r_{−K}(v)`). -/
def cxftuDigWord (x : ℝ) (i n : ℕ) : List (Dig β) :=
  toLetters β ((List.range n).map fun t => ⌊β * (betaMap β)^[i + n - 1 - t] x⌋₊)

theorem cxftu_remNeg_add (x : ℝ) (K i : ℕ) :
    ccharRemNeg β x (K + i) = (betaMap β)^[i] (ccharRemNeg β x K) := by
  unfold ccharRemNeg
  rw [add_comm K i, Function.iterate_add_apply]

/-- The negative digits of `v` below the depth `K` are the digits of `r_{−K}(v)`. -/
theorem cxftu_negLFAt_eq (v : ℕ) (K i n : ℕ) :
    cxftbNegLFAt β v (K + i) n = cxftuDigWord β (ccharRemNeg β (v : ℝ) K) i n := by
  unfold cxftbNegLFAt cxftuDigWord
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  unfold ccharNegDigit
  rw [show K + i + n - 1 - t = K + (i + n - 1 - t) by omega, cxftu_remNeg_add]

variable [Fact (IsIntegral ℤ β)]

/-- The entry index of `r_{−J}(v)` is `j(v) − J` when `J ≤ j(v)`. -/
theorem cxftu_entry_sub (hP : IsPisot β) (hd : 2 ≤ dimP β) (v : ℕ) {J : ℕ}
    (hJ : J ≤ ccharEntryIndex β (v : ℝ)) :
    cnegSEntry β (ccharRemNeg β (v : ℝ) J) = ccharEntryIndex β (v : ℝ) - J := by
  set x := ccharRemNeg β (v : ℝ) J with hx
  have hshift : ∀ i, ccharRemNeg β (v : ℝ) (J + i) = (betaMap β)^[i] x := fun i =>
    cxftu_remNeg_add _ J i
  set Sv := {j : ℕ | ∃ p : ℕ, 0 < p ∧
      (betaMap β)^[p] (ccharRemNeg β (v : ℝ) j) = ccharRemNeg β (v : ℝ) j} with hSv
  set Sx := {i : ℕ | ∃ p : ℕ, 0 < p ∧ (betaMap β)^[p] ((betaMap β)^[i] x) =
      (betaMap β)^[i] x} with hSx
  have hiff : ∀ i, i ∈ Sx ↔ J + i ∈ Sv := fun i => by
    simp only [hSx, hSv, Set.mem_ofPred_eq, hshift]
  have hne : Sv.Nonempty := by
    obtain ⟨j, p, hp, h⟩ := cnegS_exists_periodic hP hd (Int.natCast_nonneg v)
    refine ⟨j, p, hp, ?_⟩
    simpa using h
  have hjv : ccharEntryIndex β (v : ℝ) = sInf Sv := rfl
  have hmem : sInf Sv ∈ Sv := Nat.sInf_mem hne
  have h1 : ccharEntryIndex β (v : ℝ) - J ∈ Sx := by
    rw [hiff, Nat.add_sub_cancel' hJ, hjv]; exact hmem
  have h2 : ∀ i ∈ Sx, ccharEntryIndex β (v : ℝ) - J ≤ i := fun i hi => by
    rw [hiff] at hi
    have := Nat.sInf_le hi
    rw [← hjv] at this
    omega
  exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨_, h1⟩ h2)

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

open Classical in
/-- The index `i ≤ w` of the first deep reset of the remainder `x` (`0` if there is none). -/
def cxftuDeepI (ρ : List ℕ) (w : ℕ) (x : ℝ) : ℕ :=
  if h : ∃ i, i ≤ w ∧ cxftuDigWord β x i ρ.length = toLetters β ρ then Nat.find h else 0

omit [Fact (IsIntegral ℤ β)] in
theorem cxftu_deepI_spec (ρ : List ℕ) (w : ℕ) (x : ℝ)
    (h : ∃ i, i ≤ w ∧ cxftuDigWord β x i ρ.length = toLetters β ρ) :
    cxftuDeepI (β := β) ρ w x ≤ w ∧
      cxftuDigWord β x (cxftuDeepI (β := β) ρ w x) ρ.length = toLetters β ρ := by
  classical
  unfold cxftuDeepI
  rw [dif_pos h]
  exact Nat.find_spec h

/-- Paper: c:full-automata (finite data). The deep data as a function of the remainder
`x = r_{−K}(v)`: with the first deep reset at the depth `m = K + i`, the class
`A₀^m Ξ(T^i x)⁻¹`, the deep reset state (the run of the digits of `x` from the entry to the depth
`i`) and the entry state `T^{E(x)} x`. -/
def cxftuDeep (Fr : PisotFrame (lowFirst M) β) (K w : ℕ) (x : ℝ) : Fr.FQ × Fr.V0 × ℝ :=
  (Fr.A0 (Nat.succ_pos _) ^ (K + cxftuDeepI (β := β) (cTermRho Fr) w x) *
      (Fr.xi (Nat.succ_pos _) ((betaMap β)^[cxftuDeepI (β := β) (cTermRho Fr) w x] x))⁻¹,
    (if hy : (lowFirst M).run (cxftuDigWord β x (cxftuDeepI (β := β) (cTermRho Fr) w x)
        (cnegSEntry β ((betaMap β)^[cxftuDeepI (β := β) (cTermRho Fr) w x] x))) id ∈ Fr.V0
      then ⟨_, hy⟩ else ⟨_, Fr.run_z_mem id⟩),
    (betaMap β)^[cnegSEntry β x] x)

omit [Fact (IsIntegral ℤ β)] in
/-- A deep reset of `v` in `[K, K + w]` is a reset of `r_{−K}(v)` at a depth `i ≤ w`. -/
theorem cxftu_deep_reset_iff (ρ : List ℕ) (v K w : ℕ) :
    (∃ m ∈ Finset.Icc K (K + w), cxftbNegLFAt β v m ρ.length = toLetters β ρ) ↔
      ∃ i, i ≤ w ∧ cxftuDigWord β (ccharRemNeg β (v : ℝ) K) i ρ.length = toLetters β ρ := by
  constructor
  · rintro ⟨m, hm, h⟩
    rw [Finset.mem_Icc] at hm
    refine ⟨m - K, by omega, ?_⟩
    rw [← cxftu_negLFAt_eq, Nat.add_sub_cancel' hm.1]
    exact h
  · rintro ⟨i, hi, h⟩
    exact ⟨K + i, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by rw [cxftu_negLFAt_eq]; exact h⟩

/-- Paper: c:full-automata (finite data). If `v` has a deep reset in `[K, K + w]` and
`K + w ≤ j(v)`, the first deep reset `m = K + i` is a reset of `v` and the deep data of
`r_{−K}(v)` are `(A₀^m Ξ(r_{−m}(v))⁻¹, the reset state, C(v))`. -/
theorem cxftu_deep_eq (hP : IsPisot β) (hd : 2 ≤ dimP β) (Fr : PisotFrame (lowFirst M) β)
    {v K w : ℕ}
    (hres : ∃ m ∈ Finset.Icc K (K + w), cxftbNegLFAt β v m (cTermRho Fr).length =
      toLetters β (cTermRho Fr))
    (hj : K + w ≤ ccharEntryIndex β (v : ℝ)) :
    K ≤ K + cxftuDeepI (β := β) (cTermRho Fr) w (ccharRemNeg β (v : ℝ) K) ∧
    K + cxftuDeepI (β := β) (cTermRho Fr) w (ccharRemNeg β (v : ℝ) K) ≤ K + w ∧
    cxftbNegLFAt β v (K + cxftuDeepI (β := β) (cTermRho Fr) w (ccharRemNeg β (v : ℝ) K))
        (cTermRho Fr).length = toLetters β (cTermRho Fr) ∧
    ∀ hy : (lowFirst M).run (cxftbNegLFAt β v
        (K + cxftuDeepI (β := β) (cTermRho Fr) w (ccharRemNeg β (v : ℝ) K))
        (ccharEntryIndex β (v : ℝ) -
          (K + cxftuDeepI (β := β) (cTermRho Fr) w (ccharRemNeg β (v : ℝ) K)))) id ∈ Fr.V0,
      cxftuDeep Fr K w (ccharRemNeg β (v : ℝ) K) =
        (Fr.A0 (Nat.succ_pos _) ^ (K + cxftuDeepI (β := β) (cTermRho Fr) w
            (ccharRemNeg β (v : ℝ) K)) *
          (Fr.xi (Nat.succ_pos _) (ccharRemNeg β (v : ℝ)
            (K + cxftuDeepI (β := β) (cTermRho Fr) w (ccharRemNeg β (v : ℝ) K))))⁻¹,
          ⟨_, hy⟩, ccharEntryState β (v : ℝ)) := by
  have hex := (cxftu_deep_reset_iff (β := β) (cTermRho Fr) v K w).1 hres
  obtain ⟨hiw, hir⟩ := cxftu_deepI_spec (β := β) (cTermRho Fr) w _ hex
  set x := ccharRemNeg β (v : ℝ) K with hx
  set i := cxftuDeepI (β := β) (cTermRho Fr) w x with hi
  refine ⟨Nat.le_add_right _ _, by omega, by rw [cxftu_negLFAt_eq]; exact hir, fun hy => ?_⟩
  have hKi : K + i ≤ ccharEntryIndex β (v : ℝ) := by omega
  have hrem : ccharRemNeg β (v : ℝ) (K + i) = (betaMap β)^[i] x := cxftu_remNeg_add _ K i
  have hent : cnegSEntry β ((betaMap β)^[i] x) = ccharEntryIndex β (v : ℝ) - (K + i) := by
    rw [← hrem]; exact cxftu_entry_sub hP hd v hKi
  have hword : cxftuDigWord β x i (cnegSEntry β ((betaMap β)^[i] x)) =
      cxftbNegLFAt β v (K + i) (ccharEntryIndex β (v : ℝ) - (K + i)) := by
    rw [hent, cxftu_negLFAt_eq]
  have hstate : (betaMap β)^[cnegSEntry β x] x = ccharEntryState β (v : ℝ) := by
    have hK : K ≤ ccharEntryIndex β (v : ℝ) := by omega
    rw [hx, cxftu_entry_sub hP hd v hK]
    unfold ccharEntryState
    rw [← cxftu_remNeg_add, Nat.add_sub_cancel' hK]
  unfold cxftuDeep
  have hy' : (lowFirst M).run (cxftuDigWord β x i (cnegSEntry β ((betaMap β)^[i] x))) id ∈
      Fr.V0 := by rw [hword]; exact hy
  rw [← hi, dif_pos hy', hstate, hrem]
  congr 2
  exact Subtype.ext (by simp only [hword])

/-- Paper: c:full-automata (quantitative evaluation), the deep terminal reading: on a good
grid cell the remainder `r_{−JW}(v)` is the decoded value of the frozen index
`⌊v q_{−JW}(1)⌋` and of the grid reading at `v q_{−(J−1)W}(1)`. -/
theorem cxftu_rem_decode (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    {R W : ℕ} (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ)
    (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * W),
      κ.word.drop W = read g)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ W) (v : ℕ) {J : ℕ}
    (hJ : 1 ≤ J) (hg : csmp4GridIdx R hR (cnegPt β ((J - 1) * W) (v : ℝ)) ∉ bad) :
    ccharRemNeg β (v : ℝ) (J * W) =
      phys β (fun k => (cnegSDec β (cnegSB0 β) W (cnegSIdx J W (v : ℝ))
        (read (csmp4GridIdx R hR (fun m => (v : ℝ) * cnegUpV β ((J - 1) * W) m))) k : ℝ)) := by
  have hv : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
  have hg' : csmp4GridIdx R hR (cnegPt β ((J - 1) * W) (((v : ℤ) : ℝ))) ∉ bad := by
    simpa using hg
  have h1 := cnegS_read_neg hP.2.1 hcode hR read bad hread hv hJ hg'
  have h2 := cnegS_phys_decode hP hd hv J W hW
  simp only [Int.cast_natCast] at h1 h2
  unfold cnegSIdx
  rw [h1, h2]

/-- The frozen index and the grid cell are functions of the floors `⌊v u_k⌋` for the vector
`u = (q_{−JW}(1), R q_{−(J−1)W}(1))`. -/
def cxftuU (J W R : ℕ) : Fin (dimP β + dimP β) → ℝ :=
  Fin.append (cnegUpV β (J * W)) (fun m => (R : ℝ) * cnegUpV β ((J - 1) * W) m)

theorem cxftu_label_congr {J W R : ℕ} (hR : 0 < R) {x x' : ℝ}
    (h : (fun k => ⌊x * cxftuU (β := β) J W R k⌋) = fun k => ⌊x' * cxftuU (β := β) J W R k⌋) :
    cnegSIdx (β := β) J W x = cnegSIdx (β := β) J W x' ∧
      csmp4GridIdx R hR (fun m => x * cnegUpV β ((J - 1) * W) m) =
        csmp4GridIdx R hR (fun m => x' * cnegUpV β ((J - 1) * W) m) := by
  constructor
  · funext m
    have := congrFun h (Fin.castAdd (dimP β) m)
    simpa [cxftuU, cnegSIdx] using this
  · funext m
    have := congrFun h (Fin.natAdd (dimP β) m)
    simp only [cxftuU, Fin.append_right] at this
    unfold csmp4GridIdx
    ext
    simp only
    rw [show (R : ℝ) * (x * cnegUpV β ((J - 1) * W) m) =
        x * ((R : ℝ) * cnegUpV β ((J - 1) * W) m) by ring,
      show (R : ℝ) * (x' * cnegUpV β ((J - 1) * W) m) =
        x' * ((R : ℝ) * cnegUpV β ((J - 1) * W) m) by ring, this]

end GelfondSarnak.PisotNumeration
