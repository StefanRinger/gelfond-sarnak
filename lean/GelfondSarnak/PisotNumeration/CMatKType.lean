import GelfondSarnak.PisotNumeration.CMatKStage
import GelfondSarnak.PisotNumeration.CCubeGreedy

/-!
# Exit types along class moves (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "require … identical exit type
and minimal image for every compatible entrance"; "Paths are then minimal; prescribed nonminimal
exits give zero".

* `cmatK_mem_typeAfter`: `c ∈ a·w` iff the high-first word `w^R` is legal from `c` and ends in
  `a`.
* `cmatK_type_guarded`: replacing a guarded window `0^{g₀} M 0^{g₀}` by another one does not
  change the type (after the leading zeros the cap is `1`, after the trailing zeros it is `1`).
* `cmatK_image_eq_of_type`: if the exit type of an admissible entry on `L·w` is nonempty, then the
  input image is carried onto the minimal image of the cut `L` (`Q_in·L = Q·L`).
* `cmatK_cond_iff`: if the stage words have member-independent types and images, the entry
  condition is the same for all class moves.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ}

theorem cmatK_typeStep_sub (a : Set ℝ) (j : ℕ) : typeStep β a j ⊆ caps β := fun _ hc => hc.1

theorem cmatK_typeAfter_sub {a : Set ℝ} (ha : a ⊆ caps β) (w : List ℕ) :
    typeAfter β a w ⊆ caps β := by
  induction w generalizing a with
  | nil => exact ha
  | cons j w ih => exact ih (cmatK_typeStep_sub a j)

theorem cmatK_typeAfter_append (a : Set ℝ) (u v : List ℕ) :
    typeAfter β a (u ++ v) = typeAfter β (typeAfter β a u) v := by
  simp [typeAfter, List.foldl_append]

/-- `c ∈ a·w` iff the high-first word `w^R` is legal from `c` and ends in `a`. -/
theorem cmatK_mem_typeAfter {a : Set ℝ} (ha : a ⊆ caps β) (w : List ℕ) (c : ℝ) :
    c ∈ typeAfter β a w ↔ c ∈ caps β ∧ LegalFrom β c w.reverse ∧ capAfter β c w.reverse ∈ a := by
  induction w generalizing a with
  | nil =>
    simp only [typeAfter, List.foldl_nil, List.reverse_nil, capAfter, LegalFrom, true_and]
    exact ⟨fun h => ⟨ha h, h⟩, fun h => h.2⟩
  | cons j w ih =>
    have e : typeAfter β a (j :: w) = typeAfter β (typeStep β a j) w := rfl
    rw [e, ih (cmatK_typeStep_sub a j), List.reverse_cons, legalFrom_append, capAfter_append]
    constructor
    · rintro ⟨hc, hl, hs⟩
      obtain ⟨-, hj, hstep⟩ := hs
      exact ⟨hc, ⟨hl, hj, trivial⟩, hstep⟩
    · rintro ⟨hc, ⟨hl, hj, -⟩, hstep⟩
      exact ⟨hc, hl, capAfter_mem_caps hc hl, hj, hstep⟩

/-- A guarded window is legal from every cap and resets the cap to `1`. -/
theorem cmatK_guarded_cap (hP : IsPisot β) {P : List ℕ} (hPg : CCubeGuarded β P) {c : ℝ}
    (hc : c ∈ caps β) : LegalFrom β c P ∧ capAfter β c P = 1 := by
  obtain ⟨M, hM, rfl⟩ := hPg
  obtain ⟨h1, h2⟩ := ccube_zeros_cap hP hc
  have hM' : capAfter β 1 M ∈ caps β := capAfter_mem_caps (one_mem_caps β) hM
  obtain ⟨h3, h4⟩ := ccube_zeros_cap hP hM'
  have e1 : capAfter β c (List.replicate (g0 β) 0 ++ M) = capAfter β 1 M := by
    rw [capAfter_append, h2]
  refine ⟨?_, ?_⟩
  · rw [legalFrom_append, legalFrom_append, e1, h2]
    exact ⟨⟨h1, hM⟩, h3⟩
  · rw [capAfter_append, e1, h4]

/-- Replacing a guarded window by another one does not change the type. -/
theorem cmatK_type_guarded (hP : IsPisot β) {a : Set ℝ} (ha : a ⊆ caps β) (A B : List ℕ)
    {P P' : List ℕ} (hPg : CCubeGuarded β P) (hP'g : CCubeGuarded β P') :
    typeAfter β a (A ++ P ++ B).reverse = typeAfter β a (A ++ P' ++ B).reverse := by
  ext c
  rw [cmatK_mem_typeAfter ha, cmatK_mem_typeAfter ha, List.reverse_reverse, List.reverse_reverse]
  have key : ∀ {X : List ℕ}, CCubeGuarded β X →
      (c ∈ caps β ∧ LegalFrom β c (A ++ X ++ B) ∧ capAfter β c (A ++ X ++ B) ∈ a ↔
        c ∈ caps β ∧ LegalFrom β c A ∧ LegalFrom β 1 B ∧ capAfter β 1 B ∈ a) := by
    intro X hX
    rw [legalFrom_append, legalFrom_append, capAfter_append, capAfter_append]
    constructor
    · rintro ⟨hc, ⟨⟨hA, -⟩, hBl⟩, hBa⟩
      obtain ⟨-, hcap⟩ := cmatK_guarded_cap hP hX (capAfter_mem_caps hc hA)
      have hcap' : capAfter β c (A ++ X) = 1 := by rw [capAfter_append, hcap]
      rw [hcap'] at hBa
      rw [hcap] at hBl
      exact ⟨hc, hA, hBl, hBa⟩
    · rintro ⟨hc, hA, hB, hBa⟩
      obtain ⟨hXl, hcap⟩ := cmatK_guarded_cap hP hX (capAfter_mem_caps hc hA)
      have hcap' : capAfter β c (A ++ X) = 1 := by rw [capAfter_append, hcap]
      rw [hcap', hcap]
      exact ⟨hc, ⟨⟨hA, hXl⟩, hB⟩, hBa⟩
  rw [key hPg, key hP'g]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-- The input type of an admissible entry consists of caps. -/
theorem cmatK_inp_sub {E : CMatEntry Q} (hE : CMatEntryOK (β := β) Nm E) : E.inp.a ⊆ caps β := by
  obtain ⟨⟨w₀, -, hw₀, -⟩, -⟩ := hE
  rw [← hw₀]
  exact fun _ hc => hc.1

/-- Paper: c:matrix-cube (a nonempty exit type carries the input image onto the minimal image
of the cut). -/
theorem cmatK_image_eq_of_type (hP : IsPisot β) {E : CMatEntry Q}
    (hE : CMatEntryOK (β := β) Nm E) {L w : List (Dig β)} (hL : CMatCut F L)
    (hne : (typeAfter β E.inp.a ((L ++ w).map Fin.val)).Nonempty) :
    Nm.image E.inp.U L = Nm.image Finset.univ L := by
  have hβ : 1 < β := hP.2.1
  have hsub := cmatK_inp_sub hE
  obtain ⟨⟨w₀, -, hw₀t, hw₀U⟩, -⟩ := hE
  obtain ⟨c, hc⟩ := hne
  rw [cmatK_mem_typeAfter hsub] at hc
  obtain ⟨hc, hl, hca⟩ := hc
  rw [← hw₀t] at hca
  obtain ⟨-, hl₀⟩ := hca
  have hleg : LegalLF β (w₀ ++ (L ++ w)) := by
    unfold LegalLF Legal
    have e : ((w₀ ++ (L ++ w)).map Fin.val).reverse =
        ((L ++ w).map Fin.val).reverse ++ (w₀.map Fin.val).reverse := by simp
    rw [e]
    refine legalFrom_mono (by linarith) _ (caps_mem hc).2 ?_
    rw [legalFrom_append]
    exact ⟨hl, hl₀⟩
  have hleg' : LegalLF β (w₀ ++ L) :=
    LegalLF.infix hβ (a := []) (c := w) (by simpa [List.append_assoc] using hleg)
  refine Finset.eq_of_subset_of_card_le (Nm.image_mono (Finset.subset_univ _) L) ?_
  rw [hL.2]
  refine (cmat_card_ge F hleg').trans (Finset.card_le_card ?_)
  rw [Nm.image_append]
  exact Nm.image_mono hw₀U L

/-- Member-independent stage types give member-independent stack types. -/
theorem cmatK_type_stk {n : ℕ} : ∀ (N : ℕ) (P : Fin N → Fin n → List (Dig β)),
    (∀ v k k', ∀ b : Set ℝ, b ⊆ caps β →
      typeAfter β b ((P v k).map Fin.val) = typeAfter β b ((P v k').map Fin.val)) →
    ∀ (m m' : Fin N → Fin n) {b : Set ℝ}, b ⊆ caps β →
      typeAfter β b ((cmatStk N P m).map Fin.val) = typeAfter β b ((cmatStk N P m').map Fin.val)
  | 0, _, _, _, _, _, _ => rfl
  | N + 1, P, hT, m, m', b, hb => by
    simp only [cmatStk, List.map_append, cmatK_typeAfter_append]
    rw [hT 0 (m 0) (m' 0) b hb]
    exact cmatK_type_stk N (fun i => P i.succ) (fun v => hT v.succ) _ _
      (cmatK_typeAfter_sub hb _)

/-- Paper: c:matrix-cube (the entry condition is constant along the class moves). -/
theorem cmatK_cond_iff {n : ℕ} [NeZero n] (E : CMatEntry Q) (hEa : E.inp.a ⊆ caps β) {N : ℕ}
    (L H : List (Dig β)) (P : Fin N → Fin n → List (Dig β))
    (hT : ∀ v k k', ∀ b : Set ℝ, b ⊆ caps β →
      typeAfter β b ((P v k).map Fin.val) = typeAfter β b ((P v k').map Fin.val))
    (hX : CMatStkImg (Nm := Nm) (Nm.image E.inp.U L) N P) (m m₀ : Fin N → Fin n) :
    CMatCond (Nm := Nm) E (L ++ cmatStk N P m ++ H) ↔
      CMatCond (Nm := Nm) E (L ++ cmatStk N P m₀ ++ H) := by
  unfold CMatCond
  have h1 : typeAfter β E.inp.a ((L ++ cmatStk N P m ++ H).map Fin.val) =
      typeAfter β E.inp.a ((L ++ cmatStk N P m₀ ++ H).map Fin.val) := by
    simp only [List.map_append, cmatK_typeAfter_append]
    rw [cmatK_type_stk N P hT m m₀ (cmatK_typeAfter_sub hEa _)]
  have h2 : Nm.image E.inp.U (L ++ cmatStk N P m ++ H) =
      Nm.image E.inp.U (L ++ cmatStk N P m₀ ++ H) := by
    rw [Nm.image_append, Nm.image_append, Nm.image_append, Nm.image_append,
      cmat_image_stk N _ P hX m, cmat_image_stk N _ P hX m₀]
  rw [h1, h2]

end GelfondSarnak.PisotNumeration
