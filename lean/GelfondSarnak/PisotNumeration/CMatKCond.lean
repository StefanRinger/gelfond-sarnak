import GelfondSarnak.PisotNumeration.CMatKType

/-!
# Exit conditions along the orbit (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Put a reset in the first fifth
of every window word, so that its prefix is a cut … the type and the image after the window word
do not depend on the class members."

* `cmatK_reset_guarded`: the high-first reset word is guarded.
* `cmatK_stkImg`: if every band word is constant or ends with `R · T` (a reset followed by a fixed
  word), the stack images do not depend on the members (`CMatStkImg`).
* `cmatK_type_two_blocks`: the type after a word with two guarded blocks does not depend on the
  legal middle part.
* `cmatK_cond_eq`: with a reset in the lower and in the upper word, the exit condition of an
  entry does not depend on the middle part.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-- The high-first reset word is guarded. -/
theorem cmatK_reset_guarded (hP : IsPisot β) :
    CCubeGuarded β ((cmatReset F).map Fin.val).reverse := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hlen, hzero⟩ := F.padded
  set g := g0 β with hg
  set z' := F.z.take (F.z.length - g) with hz'
  have hdrop : F.z.drop (F.z.length - g) = List.replicate g ⟨0, Nat.succ_pos _⟩ := by
    refine List.eq_replicate_iff.2 ⟨by simp; omega, fun d hd => Fin.ext (hzero d hd)⟩
  have hz : F.z = z' ++ List.replicate g ⟨0, Nat.succ_pos _⟩ := by
    rw [← hdrop, List.take_append_drop]
  refine ⟨(z'.map Fin.val).reverse, ?_, ?_⟩
  · have hl := F.legal
    unfold LegalLF at hl
    rw [hz, List.map_append, List.reverse_append, List.map_replicate] at hl
    unfold Legal at hl ⊢
    rw [legalFrom_append] at hl
    simp only [List.reverse_replicate] at hl
    have h0 := ccube_zeros_cap hP (one_mem_caps β)
    rw [h0.2] at hl
    exact hl.2
  · rw [cmat_reset_eq, hz]
    simp [List.reverse_append, List.reverse_replicate, hg]

theorem cmatK_legalLF_prefix (hβ : 1 < β) {a b : List (Dig β)} (h : LegalLF β (a ++ b)) :
    LegalLF β a :=
  LegalLF.infix hβ (a := []) (b := a) (c := b) (by simpa using h)

/-- The image after a reset at the end of a legal word is `V₀`. -/
theorem cmatK_image_reset (hP : IsPisot β) {w : List (Dig β)} (hw : LegalLF β w) :
    Nm.image Finset.univ (w ++ cmatReset F) = F.V0 :=
  cmatK_cut_image_eq F (cmat_cut_reset F hP hw) (cmat_image_sub_V0 F w Finset.univ)

/-- Stack images from band words ending with a reset and a fixed word. -/
theorem cmatK_stkImg (hP : IsPisot β) {n : ℕ} [NeZero n] :
    ∀ (N : ℕ) (L : List (Dig β)) (P : Fin N → Fin n → List (Dig β)),
      (∀ m, LegalLF β (L ++ cmatStk N P m)) →
      (∀ v, (∀ a, P v a = P v 0) ∨
        ∃ (Qw : Fin n → List (Dig β)) (T : List (Dig β)), ∀ a, P v a = Qw a ++ cmatReset F ++ T) →
      CMatStkImg (Nm := Nm) (Nm.image Finset.univ L) N P
  | 0, _, _, _, _ => trivial
  | N + 1, L, P, hleg, hst => by
    have hβ : 1 < β := hP.2.1
    refine ⟨fun a => ?_, ?_⟩
    · rcases hst 0 with hc | ⟨Qw, T, hQ⟩
      · rw [hc a]
      · have key : ∀ a, Nm.image (Nm.image Finset.univ L) (P 0 a) = Nm.image F.V0 T := by
          intro a
          have hl := hleg (Fin.cons a fun _ => 0)
          rw [cmat_stk_cons, hQ a] at hl
          have hl' : LegalLF β (L ++ Qw a) :=
            cmatK_legalLF_prefix hβ (b := cmatReset F ++ T ++ _) (by simpa [List.append_assoc]
              using hl)
          rw [← Nm.image_append, hQ a,
            show L ++ (Qw a ++ cmatReset F ++ T) = (L ++ Qw a ++ cmatReset F) ++ T by
              simp [List.append_assoc],
            Nm.image_append _ _ T, cmatK_image_reset F hP hl']
        rw [key a, key 0]
    · rw [← Nm.image_append]
      refine cmatK_stkImg hP N (L ++ P 0 0) (fun v => P v.succ) (fun m => ?_) fun v => hst v.succ
      have := hleg (Fin.cons 0 m)
      rw [cmat_stk_cons] at this
      simpa [List.append_assoc] using this

/-- The type after a word with two guarded blocks depends only on the outer parts. -/
theorem cmatK_type_two_blocks (hP : IsPisot β) {a : Set ℝ} (ha : a ⊆ caps β)
    {T G X X' G' Y : List ℕ} (hG : CCubeGuarded β G) (hG' : CCubeGuarded β G')
    (hX : LegalFrom β 1 X) (hX' : LegalFrom β 1 X') :
    typeAfter β a (T ++ G ++ X ++ G' ++ Y).reverse =
      typeAfter β a (T ++ G ++ X' ++ G' ++ Y).reverse := by
  ext c
  rw [cmatK_mem_typeAfter ha, cmatK_mem_typeAfter ha, List.reverse_reverse,
    List.reverse_reverse]
  have key : ∀ Z : List ℕ, LegalFrom β 1 Z → (c ∈ caps β ∧
      LegalFrom β c (T ++ G ++ Z ++ G' ++ Y) ∧ capAfter β c (T ++ G ++ Z ++ G' ++ Y) ∈ a ↔
      c ∈ caps β ∧ LegalFrom β c T ∧ LegalFrom β 1 Y ∧ capAfter β 1 Y ∈ a) := by
    intro Z hZ
    constructor
    · rintro ⟨hc, hl, hcap⟩
      simp only [legalFrom_append, capAfter_append] at hl hcap
      have hcT := capAfter_mem_caps hc hl.1.1.1.1
      have hgG := cmatK_guarded_cap hP hG hcT
      rw [hgG.2] at hl hcap
      have hcZ := capAfter_mem_caps (one_mem_caps β) hZ
      have hgG' := cmatK_guarded_cap hP hG' hcZ
      rw [hgG'.2] at hl hcap
      exact ⟨hc, hl.1.1.1.1, hl.2, hcap⟩
    · rintro ⟨hc, hT, hY, hcap⟩
      have hcT := capAfter_mem_caps hc hT
      have hgG := cmatK_guarded_cap hP hG hcT
      have hcZ := capAfter_mem_caps (one_mem_caps β) hZ
      have hgG' := cmatK_guarded_cap hP hG' hcZ
      refine ⟨hc, ?_, ?_⟩
      · simp only [legalFrom_append, capAfter_append]
        rw [hgG.2, hgG'.2]
        exact ⟨⟨⟨⟨hT, hgG.1⟩, hZ⟩, hgG'.1⟩, hY⟩
      · simp only [capAfter_append]
        rw [hgG.2, hgG'.2]
        exact hcap
  rw [key X hX, key X' hX']

/-- Paper: c:matrix-cube (exit conditions along the orbit): with a reset in the lower and in the
upper word, the exit condition of an entry does not depend on the legal middle part. -/
theorem cmatK_cond_eq (hP : IsPisot β) (E : CMatEntry Q) (hEa : E.inp.a ⊆ caps β)
    {L₁ L₂ M M' H₁ H₂ : List (Dig β)}
    (hl : LegalLF β (L₁ ++ cmatReset F ++ L₂ ++ M ++ H₁ ++ cmatReset F ++ H₂))
    (hl' : LegalLF β (L₁ ++ cmatReset F ++ L₂ ++ M' ++ H₁ ++ cmatReset F ++ H₂))
    (hU : Nm.image E.inp.U (L₁ ++ cmatReset F ++ L₂) =
      Nm.image Finset.univ (L₁ ++ cmatReset F ++ L₂)) :
    CMatCond (Nm := Nm) E (L₁ ++ cmatReset F ++ L₂ ++ M ++ H₁ ++ cmatReset F ++ H₂) ↔
      CMatCond (Nm := Nm) E (L₁ ++ cmatReset F ++ L₂ ++ M' ++ H₁ ++ cmatReset F ++ H₂) := by
  have hβ : 1 < β := hP.2.1
  set hf : List (Dig β) → List ℕ := fun w => (w.map Fin.val).reverse with hhf
  have hrev : ∀ Z : List (Dig β),
      (L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁ ++ cmatReset F ++ H₂).map Fin.val =
        (hf H₂ ++ hf (cmatReset F) ++ hf (L₂ ++ Z ++ H₁) ++ hf (cmatReset F) ++ hf L₁).reverse := by
    intro Z
    simp [hhf, List.reverse_append, List.map_append, List.append_assoc]
  have hmid : ∀ Z : List (Dig β),
      LegalLF β (L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁ ++ cmatReset F ++ H₂) →
      LegalFrom β 1 (hf (L₂ ++ Z ++ H₁)) := by
    intro Z hZ
    have : LegalLF β (L₂ ++ Z ++ H₁) :=
      LegalLF.infix hβ (a := L₁ ++ cmatReset F) (c := cmatReset F ++ H₂)
        (by simpa [List.append_assoc] using hZ)
    exact this
  have htype := cmatK_type_two_blocks hP hEa (T := hf H₂) (Y := hf L₁)
    (cmatK_reset_guarded F hP) (cmatK_reset_guarded F hP) (hmid M hl) (hmid M' hl')
  have himg : ∀ Z : List (Dig β),
      LegalLF β (L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁ ++ cmatReset F ++ H₂) →
      Nm.image E.inp.U (L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁ ++ cmatReset F ++ H₂) =
        Nm.image F.V0 H₂ := by
    intro Z hZ
    have hpre : LegalLF β (L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁) :=
      cmatK_legalLF_prefix hβ (b := cmatReset F ++ H₂) (by simpa [List.append_assoc] using hZ)
    rw [show L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁ ++ cmatReset F ++ H₂ =
        (L₁ ++ cmatReset F ++ L₂) ++ (Z ++ H₁ ++ cmatReset F ++ H₂) by simp [List.append_assoc],
      Nm.image_append, hU, ← Nm.image_append,
      show (L₁ ++ cmatReset F ++ L₂) ++ (Z ++ H₁ ++ cmatReset F ++ H₂) =
        (L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁ ++ cmatReset F) ++ H₂ by simp [List.append_assoc],
      Nm.image_append, cmatK_image_reset F hP hpre]
  unfold CMatCond
  rw [hrev M, hrev M', htype, himg M hl, himg M' hl']

end GelfondSarnak.PisotNumeration
