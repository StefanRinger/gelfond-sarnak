import GelfondSarnak.PisotNumeration.CCubeKOrbit
import GelfondSarnak.PisotNumeration.CCubeKExist
import GelfondSarnak.PisotNumeration.CMatKType

/-!
# Digits of a point after window translations (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "With offsets and directions
fixed, cycling through a class is piecewise translation of the Haar base by the common physical
displacement. … The maps preserve Haar measure and commute at distinct centres."

At a point `z` read below a marker (all coding words agree below the cut `m + J₀`), translate by
the sum of the shifts of disjoint guarded window changes `E_v`, `v ∈ S`, whose original words are
present. Then every coding word of the translated point has at each place below the cut the digit
`cmatKNew S E d q`: the new window digit inside a changed window and the old digit `d q`
elsewhere (`cmatK_move_dig`); in particular the canonical word on `[W, 2W)` is the map of
`cmatKNew` (`cmatK_can_move`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The place `q` lies in the window of the change `e`. -/
def CMatKIn (e : ℕ × List ℕ × List ℕ) (q : ℕ) : Prop := e.1 ≤ q ∧ q < e.1 + e.2.1.length

open Classical in
/-- The digit at `q` after the changes `E v`, `v ∈ S`, of a word with the digits `d`. -/
def cmatKNew {N : ℕ} (S : Finset (Fin N)) (E : Fin N → ℕ × List ℕ × List ℕ) (d : ℕ → ℕ)
    (q : ℕ) : ℕ :=
  if h : ∃ v ∈ S, CMatKIn (E v) q then ccubeAt (E h.choose).2.2 (q - (E h.choose).1) else d q

theorem cmatK_new_of_in {N : ℕ} {S : Finset (Fin N)} {E : Fin N → ℕ × List ℕ × List ℕ}
    (hdisj : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → CCubeKDisj (E v).1 (E v).2.1 (E v').1 (E v').2.1)
    (d : ℕ → ℕ) {v : Fin N} (hv : v ∈ S) {q : ℕ} (hq : CMatKIn (E v) q) :
    cmatKNew S E d q = ccubeAt (E v).2.2 (q - (E v).1) := by
  classical
  have h : ∃ v ∈ S, CMatKIn (E v) q := ⟨v, hv, hq⟩
  unfold cmatKNew
  rw [dite_eq_left h]
  obtain ⟨hv', hq'⟩ := h.choose_spec
  generalize h.choose = u at hv' hq' ⊢
  by_cases hvv : u = v
  · rw [hvv]
  · exfalso
    have := hdisj _ hv' v hv hvv
    unfold CMatKIn at hq hq'
    unfold CCubeKDisj at this
    omega

theorem cmatK_new_of_not {N : ℕ} {S : Finset (Fin N)} {E : Fin N → ℕ × List ℕ × List ℕ}
    (d : ℕ → ℕ) {q : ℕ} (hq : ∀ v ∈ S, ¬ CMatKIn (E v) q) : cmatKNew S E d q = d q := by
  classical
  unfold cmatKNew
  rw [dite_eq_right]
  rintro ⟨v, hv, h⟩
  exact hq v hv h

/-- Paper: c:matrix-cube (the digits of a translated point). -/
theorem cmatK_move_dig (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {m n' : ℕ} {z : CTorV β}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox a (ε / 2)) (hzy : (ctorA β)^[m] z = ctorProj y)
    (hgen : (betaMap β)^[n'] (ccubeKRem β J₀ c₀ y) ≠ 0) {N : ℕ} (S : Finset (Fin N))
    (E : Fin N → ℕ × List ℕ × List ℕ)
    (hE : ∀ v ∈ S, CCubeKChange β (m + J₀ + n') (E v) ∧ m + J₀ ≤ (E v).1 ∧
      ∀ w ∈ ccubeWords (m + J₀ + n') z, CCubeHas (E v).1 (E v).2.1 w)
    (hdisj : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → CCubeKDisj (E v).1 (E v).2.1 (E v').1 (E v').2.1)
    (hsmall : ∀ k, |physPoint β (-(β ^ m * ∑ v ∈ S, ccubeKDelta β (E v))) k| < ε / 2)
    {d : ℕ → ℕ} (hd : ∀ w ∈ ccubeWords (m + J₀ + n') z, ∀ q, m + J₀ ≤ q → q < m + J₀ + n' →
      ccubeAt w q = d q) :
    ∀ w ∈ ccubeWords (m + J₀ + n')
        (z + ctorProj (physPoint β (-∑ v ∈ S, ccubeKDelta β (E v)))),
      ∀ q, m + J₀ ≤ q → q < m + J₀ + n' → ccubeAt w q = cmatKNew S E d q := by
  obtain ⟨h1, h2⟩ := ccubeK_vertex_orbit hP hmark (fun q => ccubeK_codings_exist hP _ q) hy hzy
    hgen S E hE hdisj hsmall
  intro w hw q hq1 hq2
  have hlenw : w.length = m + J₀ + n' := by obtain ⟨κ, rfl⟩ := hw; exact κ.length_word
  by_cases hin : ∃ v ∈ S, CMatKIn (E v) q
  · obtain ⟨v, hv, hq⟩ := hin
    rw [cmatK_new_of_in hdisj d hv hq]
    have hlen := (hE v hv).1.2.2.1
    exact ccubeAt_of_has (h1 v hv w hw) hq.1 (by rw [hlen]; exact hq.2)
  · push Not at hin
    rw [cmatK_new_of_not d hin]
    have hiff := h2 q [d q] hq1 (by simp; omega) (fun v hv => by
      have := hin v hv
      unfold CMatKIn at this
      unfold CCubeKDisj
      simp only [List.length_singleton]
      omega)
    have hz : ∀ w' ∈ ccubeWords (m + J₀ + n') z, CCubeHas q [d q] w' := by
      intro w' hw'
      have hlen' : w'.length = m + J₀ + n' := by obtain ⟨κ, rfl⟩ := hw'; exact κ.length_word
      rw [ccube_has_iff (by simp; omega)]
      intro j hj
      simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      simpa [ccubeAt] using hd w' hw' q hq1 hq2
    have := (ccube_has_iff (by simp; omega)).1 (hiff.2 hz w hw) 0 (by simp)
    simpa [ccubeAt] using this

/-- The canonical word of a translated point. -/
theorem cmatK_can_move (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {m n' W : ℕ} {z : CTorV β}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox a (ε / 2)) (hzy : (ctorA β)^[m] z = ctorProj y)
    (hgen : (betaMap β)^[n'] (ccubeKRem β J₀ c₀ y) ≠ 0) (hW : m + J₀ ≤ W)
    (hn : m + J₀ + n' = 2 * W) {N : ℕ} (S : Finset (Fin N))
    (E : Fin N → ℕ × List ℕ × List ℕ)
    (hE : ∀ v ∈ S, CCubeKChange β (m + J₀ + n') (E v) ∧ m + J₀ ≤ (E v).1 ∧
      ∀ w ∈ ccubeWords (m + J₀ + n') z, CCubeHas (E v).1 (E v).2.1 w)
    (hdisj : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → CCubeKDisj (E v).1 (E v).2.1 (E v').1 (E v').2.1)
    (hsmall : ∀ k, |physPoint β (-(β ^ m * ∑ v ∈ S, ccubeKDelta β (E v))) k| < ε / 2)
    {d : ℕ → ℕ} (hd : ∀ w ∈ ccubeWords (m + J₀ + n') z, ∀ q, m + J₀ ≤ q → q < m + J₀ + n' →
      ccubeAt w q = d q) :
    cmatCan W (z + ctorProj (physPoint β (-∑ v ∈ S, ccubeKDelta β (E v)))) =
      (List.range W).map fun i => cmatKNew S E d (W + i) := by
  have h := cmatK_move_dig hP hmark hy hzy hgen S E hE hdisj hsmall hd
  unfold cmatCan
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [← hn]
  exact ccubeDig_eq (ccubeK_codings_exist hP _ _) fun w hw =>
    h w hw (W + i) (by omega) (by omega)

/-- The canonical word of a point read below a marker. -/
theorem cmatK_can_eq {m n W : ℕ} {z : CTorV β} (hP : IsPisot β) (hW : m ≤ W) (hn : n = 2 * W)
    {d : ℕ → ℕ} (hd : ∀ w ∈ ccubeWords n z, ∀ q, m ≤ q → q < n → ccubeAt w q = d q) :
    cmatCan W z = (List.range W).map fun i => d (W + i) := by
  unfold cmatCan
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  subst hn
  exact ccubeDig_eq (ccubeK_codings_exist hP _ _) fun w hw => hd w hw (W + i) (by omega) (by omega)

/-! ### Changes indexed by an arbitrary finite type -/

/-- `ccubeK_vertex_orbit` for changes indexed by an arbitrary finite type. -/
theorem cmatK_vertex_orbit_gen (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {m n' : ℕ} {z : CTorV β}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox a (ε / 2)) (hzy : (ctorA β)^[m] z = ctorProj y)
    (hgen : (betaMap β)^[n'] (ccubeKRem β J₀ c₀ y) ≠ 0) {α : Type*} [Fintype α]
    [DecidableEq α] (S : Finset α) (E : α → ℕ × List ℕ × List ℕ)
    (hE : ∀ v ∈ S, CCubeKChange β (m + J₀ + n') (E v) ∧ m + J₀ ≤ (E v).1 ∧
      ∀ w ∈ ccubeWords (m + J₀ + n') z, CCubeHas (E v).1 (E v).2.1 w)
    (hdisj : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → CCubeKDisj (E v).1 (E v).2.1 (E v').1 (E v').2.1)
    (hsmall : ∀ k, |physPoint β (-(β ^ m * ∑ v ∈ S, ccubeKDelta β (E v))) k| < ε / 2) :
    (∀ v ∈ S, ∀ w ∈ ccubeWords (m + J₀ + n')
        (z + ctorProj (physPoint β (-∑ v ∈ S, ccubeKDelta β (E v)))),
        CCubeHas (E v).1 (E v).2.2 w) ∧
      ∀ (q : ℕ) (Q : List ℕ), m + J₀ ≤ q → q + Q.length ≤ m + J₀ + n' →
        (∀ v ∈ S, CCubeKDisj (E v).1 (E v).2.1 q Q) →
        ((∀ w ∈ ccubeWords (m + J₀ + n')
            (z + ctorProj (physPoint β (-∑ v ∈ S, ccubeKDelta β (E v)))), CCubeHas q Q w) ↔
          ∀ w ∈ ccubeWords (m + J₀ + n') z, CCubeHas q Q w) := by
  set e := Fintype.equivFin α with he
  set S' : Finset (Fin (Fintype.card α)) := S.map e.toEmbedding with hS'
  set E' : Fin (Fintype.card α) → ℕ × List ℕ × List ℕ := fun i => E (e.symm i) with hE'
  have hmem : ∀ i, i ∈ S' ↔ e.symm i ∈ S := by
    intro i
    rw [hS', Finset.mem_map_equiv]
  have hsum : ∑ i ∈ S', ccubeKDelta β (E' i) = ∑ v ∈ S, ccubeKDelta β (E v) := by
    rw [hS', Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [hE']
  have h := ccubeK_vertex_orbit hP hmark (fun q => ccubeK_codings_exist hP _ q) hy hzy hgen S' E'
    (fun i hi => hE _ ((hmem i).1 hi))
    (fun i hi i' hi' hii => hdisj _ ((hmem i).1 hi) _ ((hmem i').1 hi')
      (fun h => hii (e.symm.injective h)))
    (by rw [hsum]; exact hsmall)
  rw [hsum] at h
  refine ⟨fun v hv w hw => ?_, fun q Q h1 h2 h3 => h.2 q Q h1 h2 fun i hi => ?_⟩
  · have := h.1 (e v) ((hmem _).2 (by simpa using hv)) w hw
    simpa [hE'] using this
  · simpa [hE'] using h3 _ ((hmem i).1 hi)

/-- Paper: c:matrix-cube (the digits of a translated point, any index type): inside a changed
window the new digit, elsewhere the old digit `d`. -/
theorem cmatK_move_dig_gen (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {m n' : ℕ} {z : CTorV β}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox a (ε / 2)) (hzy : (ctorA β)^[m] z = ctorProj y)
    (hgen : (betaMap β)^[n'] (ccubeKRem β J₀ c₀ y) ≠ 0) {α : Type*} [Fintype α]
    [DecidableEq α] (S : Finset α) (E : α → ℕ × List ℕ × List ℕ)
    (hE : ∀ v ∈ S, CCubeKChange β (m + J₀ + n') (E v) ∧ m + J₀ ≤ (E v).1 ∧
      ∀ w ∈ ccubeWords (m + J₀ + n') z, CCubeHas (E v).1 (E v).2.1 w)
    (hdisj : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → CCubeKDisj (E v).1 (E v).2.1 (E v').1 (E v').2.1)
    (hsmall : ∀ k, |physPoint β (-(β ^ m * ∑ v ∈ S, ccubeKDelta β (E v))) k| < ε / 2)
    {d : ℕ → ℕ} (hd : ∀ w ∈ ccubeWords (m + J₀ + n') z, ∀ q, m + J₀ ≤ q → q < m + J₀ + n' →
      ccubeAt w q = d q) :
    ∀ w ∈ ccubeWords (m + J₀ + n')
        (z + ctorProj (physPoint β (-∑ v ∈ S, ccubeKDelta β (E v)))),
      ∀ q, m + J₀ ≤ q → q < m + J₀ + n' →
        (∀ v ∈ S, CMatKIn (E v) q → ccubeAt w q = ccubeAt (E v).2.2 (q - (E v).1)) ∧
        ((∀ v ∈ S, ¬ CMatKIn (E v) q) → ccubeAt w q = d q) := by
  obtain ⟨h1, h2⟩ := cmatK_vertex_orbit_gen hP hmark hy hzy hgen S E hE hdisj hsmall
  intro w hw q hq1 hq2
  have hlenw : w.length = m + J₀ + n' := by obtain ⟨κ, rfl⟩ := hw; exact κ.length_word
  refine ⟨fun v hv hq => ?_, fun hin => ?_⟩
  · have hlen := (hE v hv).1.2.2.1
    exact ccubeAt_of_has (h1 v hv w hw) hq.1 (by rw [hlen]; exact hq.2)
  · have hiff := h2 q [d q] hq1 (by simp; omega) (fun v hv => by
      have := hin v hv
      unfold CMatKIn at this
      unfold CCubeKDisj
      simp only [List.length_singleton]
      omega)
    have hz : ∀ w' ∈ ccubeWords (m + J₀ + n') z, CCubeHas q [d q] w' := by
      intro w' hw'
      have hlen' : w'.length = m + J₀ + n' := by obtain ⟨κ, rfl⟩ := hw'; exact κ.length_word
      rw [ccube_has_iff (by simp; omega)]
      intro j hj
      simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      simpa [ccubeAt] using hd w' hw' q hq1 hq2
    have := (ccube_has_iff (by simp; omega)).1 (hiff.2 hz w hw) 0 (by simp)
    simpa [ccubeAt] using this

end GelfondSarnak.PisotNumeration
