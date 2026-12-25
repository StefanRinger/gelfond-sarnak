import GelfondSarnak.Pisot.BandExact
import GelfondSarnak.Pisot.ChangeAvg

/-!
# The chain of band classes (Appendix E, proof of Proposition `d:pisot-integer-change`)

"At a fixed `n`, entrance and exit images and types are unchanged across choices, so the resulting
matrix coefficient on `𝓗 ⊗ ℂ^{V₂}` is a product of independent class averages, with fixed
intermediate permutations."

* `chainWord piece mid m ω = piece 0 ++ mid 0 (ω 0) ++ piece 1 ++ ⋯ ++ mid (m−1) (ω (m−1)) ++ piece
  m`; `digitsLF_chain`: the digits of a number between a reset and the top form such a word.
* `entImg`: the entrance images, independent of the choices when all choices of a middle have the
  same image from every minimal image (`image_chainWord`).
* `permOp_chainWord`: by the cocycle rule, the pair of frame permutations of two chain words is the
  ordered product `chainOp A T m ω` of `ChangeAvg.lean`, with fixed factors `A j` (the pieces) and
  chosen factors `T j c` (the middles); `chainOp_smul`: phases factor out.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

/-! ### Chain words -/

/-- `piece 0 ++ mid 0 (ω 0) ++ piece 1 ++ ⋯ ++ mid (m − 1) (ω (m − 1)) ++ piece m`. -/
def chainWord {α : Type} {P : ℕ} (piece : ℕ → List α) (mid : ℕ → Fin P → List α) :
    (m : ℕ) → (Fin m → Fin P) → List α
  | 0, _ => piece 0
  | m + 1, ω => chainWord piece mid m (Fin.init ω) ++ mid m (ω (Fin.last m)) ++ piece (m + 1)

theorem chainWord_congr {α : Type} {P P' : ℕ} {piece piece' : ℕ → List α}
    {mid : ℕ → Fin P → List α} {mid' : ℕ → Fin P' → List α} :
    ∀ (m : ℕ) (ω : Fin m → Fin P) (ω' : Fin m → Fin P'), (∀ j ≤ m, piece j = piece' j) →
      (∀ j : Fin m, mid j (ω j) = mid' j (ω' j)) →
      chainWord piece mid m ω = chainWord piece' mid' m ω'
  | 0, _, _, hp, _ => by simp only [chainWord]; exact hp 0 le_rfl
  | m + 1, ω, ω', hp, hm => by
    simp only [chainWord]
    rw [chainWord_congr m (Fin.init ω) (Fin.init ω') (fun j hj => hp j (by omega))
      (fun j => hm (Fin.castSucc j)), hp (m + 1) le_rfl]
    have := hm (Fin.last m)
    simp only [Fin.val_last] at this
    rw [this]

/-! ### Chains of digits -/

section Digits

variable {β : ℝ}

/-- The digit words of `y` on `[R, s 0)`, `[s j, t j)` and `[t j, s (j + 1))` form the chain
word of `y` on `[R, s m)`. -/
theorem digitsLF_chain (y : ℝ) (R : ℕ) (s t : ℕ → ℕ) (hR : R ≤ s 0) (hst : ∀ j, s j ≤ t j)
    (hts : ∀ j, t j ≤ s (j + 1)) :
    ∀ (m : ℕ) {P : ℕ} (ω : Fin m → Fin P),
      chainWord (fun j => toLetters β (digitsLF β y (if j = 0 then R else t (j - 1))
          (s j - if j = 0 then R else t (j - 1))))
        (fun j (_ : Fin P) => toLetters β (digitsLF β y (s j) (t j - s j))) m ω =
      toLetters β (digitsLF β y R (s m - R))
  | 0, _, _ => by simp [chainWord]
  | m + 1, P, ω => by
    simp only [chainWord]
    rw [digitsLF_chain y R s t hR hst hts m (Fin.init ω), ← toLetters_append, ← toLetters_append]
    congr 1
    have hRm : R ≤ s m := by
      clear ω
      induction m with
      | zero => exact hR
      | succ m ih => exact ih.trans ((hst m).trans (hts m))
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    have := hst m; have := hts m
    rw [show s (m + 1) - R = (s m - R) + ((t m - s m) + (s (m + 1) - t m)) by omega, digitsLF_add,
      digitsLF_add, show R + (s m - R) = s m by omega, show s m + (t m - s m) = t m by omega,
      List.append_assoc]

end Digits

/-! ### Entrance images and the cocycle -/

section Frame

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

/-- The entrance images: `entImg j` is the image of `V₀` before the middle `j`. -/
def entImg (piece mid₀ : ℕ → List (Fin q)) : ℕ → Finset Q
  | 0 => N.image F.V0 (piece 0)
  | j + 1 => N.image (N.image (entImg piece mid₀ j) (mid₀ j)) (piece (j + 1))

/-- Admissible chain data: pieces and middles of full type, and every choice of a middle has the
image of the base middle from every minimal image. -/
structure ChainOK {P : ℕ} (piece mid₀ : ℕ → List (Fin q)) (mid : ℕ → Fin P → List (Fin q)) :
    Prop where
  piece_full : ∀ j, FullLegal β (piece j)
  mid_full : ∀ j c, FullLegal β (mid j c)
  mid₀_full : ∀ j, FullLegal β (mid₀ j)
  img : ∀ j c (U : Finset Q), MinImage N β U → N.image U (mid j c) = N.image U (mid₀ j)

variable {F}

theorem entImg_min {P : ℕ} {piece mid₀ : ℕ → List (Fin q)} {mid : ℕ → Fin P → List (Fin q)}
    (h : ChainOK (N := N) (β := β) piece mid₀ mid) :
    ∀ j, MinImage N β (F.entImg piece mid₀ j)
  | 0 => (minImage_image F.V0_minImage (h.piece_full 0)).1
  | j + 1 => (minImage_image (minImage_image (entImg_min h j) (h.mid₀_full j)).1
      (h.piece_full (j + 1))).1

theorem fullLegal_chainWord {P : ℕ} {piece mid₀ : ℕ → List (Fin q)}
    {mid : ℕ → Fin P → List (Fin q)} (h : ChainOK (N := N) (β := β) piece mid₀ mid) :
    ∀ m (ω : Fin m → Fin P), FullLegal β (chainWord piece mid m ω)
  | 0, _ => h.piece_full 0
  | m + 1, ω => ((fullLegal_chainWord h m (Fin.init ω)).append (h.mid_full m _)).append
      (h.piece_full (m + 1))

theorem image_chainWord {P : ℕ} {piece mid₀ : ℕ → List (Fin q)}
    {mid : ℕ → Fin P → List (Fin q)} (h : ChainOK (N := N) (β := β) piece mid₀ mid) :
    ∀ m (ω : Fin m → Fin P), N.image F.V0 (chainWord piece mid m ω) = F.entImg piece mid₀ m
  | 0, _ => rfl
  | m + 1, ω => by
    simp only [chainWord, Automaton.image_append]
    rw [image_chainWord h m (Fin.init ω), h.img m _ _ (entImg_min h m)]
    rfl

variable (F)

/-- The fixed factors: `g(V₀, piece 0)` and `g(entrance after mid j, piece (j + 1))`. -/
def pieceP (piece mid₀ : ℕ → List (Fin q)) : ℕ → Equiv.Perm F.V0
  | 0 => F.toPerm (F.gAct F.V0 (piece 0))
  | j + 1 => F.toPerm (F.gAct (N.image (F.entImg piece mid₀ j) (mid₀ j)) (piece (j + 1)))

/-- The chosen factors `g(entImg j, mid j c)`. -/
def midP {P : ℕ} (piece mid₀ : ℕ → List (Fin q)) (mid : ℕ → Fin P → List (Fin q)) (j : ℕ)
    (c : Fin P) : Equiv.Perm F.V0 :=
  F.toPerm (F.gAct (F.entImg piece mid₀ j) (mid j c))

variable {F}

theorem toPerm_chainWord_succ {P : ℕ} {piece mid₀ : ℕ → List (Fin q)}
    {mid : ℕ → Fin P → List (Fin q)} (h : ChainOK (N := N) (β := β) piece mid₀ mid) (m : ℕ)
    (ω : Fin (m + 1) → Fin P) :
    F.toPerm (F.gAct F.V0 (chainWord piece mid (m + 1) ω)) =
      F.pieceP piece mid₀ (m + 1) * F.midP piece mid₀ mid m (ω (Fin.last m)) *
        F.toPerm (F.gAct F.V0 (chainWord piece mid m (Fin.init ω))) := by
  have hcw := fullLegal_chainWord h m (Fin.init ω)
  have hmd := h.mid_full m (ω (Fin.last m))
  simp only [chainWord]
  rw [F.toPerm_gAct_append F.V0_minImage (hcw.append hmd) (h.piece_full (m + 1)),
    F.toPerm_gAct_append F.V0_minImage hcw hmd, Automaton.image_append,
    image_chainWord h m (Fin.init ω), h.img m _ _ (entImg_min h m), mul_assoc]
  rfl

theorem pieceP_mem {P : ℕ} {piece mid₀ : ℕ → List (Fin q)} {mid : ℕ → Fin P → List (Fin q)}
    (h : ChainOK (N := N) (β := β) piece mid₀ mid) :
    ∀ j, F.pieceP piece mid₀ j ∈ F.frameGroup
  | 0 => F.toPerm_gAct_mem F.V0_minImage (h.piece_full 0)
  | j + 1 => F.toPerm_gAct_mem (minImage_image (entImg_min h j) (h.mid₀_full j)).1
      (h.piece_full (j + 1))

theorem midP_mem {P : ℕ} {piece mid₀ : ℕ → List (Fin q)} {mid : ℕ → Fin P → List (Fin q)}
    (h : ChainOK (N := N) (β := β) piece mid₀ mid) (j : ℕ) (c : Fin P) :
    F.midP piece mid₀ mid j c ∈ F.frameGroup :=
  F.toPerm_gAct_mem (entImg_min h j) (h.mid_full j c)

/-- Paper, Appendix E, proof of `d:pisot-integer-change`: the pair of frame permutations of two
chain words is the ordered product of the fixed factors and the chosen factors. -/
theorem permOp_chainWord {P : ℕ} {piece₁ mid₀₁ piece₂ mid₀₂ : ℕ → List (Fin q)}
    {mid₁ mid₂ : ℕ → Fin P → List (Fin q)} (h₁ : ChainOK (N := N) (β := β) piece₁ mid₀₁ mid₁)
    (h₂ : ChainOK (N := N) (β := β) piece₂ mid₀₂ mid₂) :
    ∀ m (ω : Fin m → Fin P),
      permOp (F.toPerm (F.gAct F.V0 (chainWord piece₁ mid₁ m ω)))
          (F.toPerm (F.gAct F.V0 (chainWord piece₂ mid₂ m ω))) =
        chainOp (fun j => permOp (F.pieceP piece₁ mid₀₁ j) (F.pieceP piece₂ mid₀₂ j))
          (fun j c => permOp (F.midP piece₁ mid₀₁ mid₁ j c) (F.midP piece₂ mid₀₂ mid₂ j c)) m ω
  | 0, _ => rfl
  | m + 1, ω => by
    rw [toPerm_chainWord_succ h₁, toPerm_chainWord_succ h₂, permOp_mul, permOp_mul,
      permOp_chainWord h₁ h₂ m (Fin.init ω)]
    rfl

end PisotFrame

end Frame

/-! ### Phases -/

section Phase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : ℕ}

theorem chainOp_smul (A : ℕ → E →L[ℂ] E) (T : ℕ → Fin P → E →L[ℂ] E) (s : ℕ → Fin P → ℂ) :
    ∀ m (ω : Fin m → Fin P),
      chainOp A (fun j c => s j c • T j c) m ω =
        (∏ i : Fin m, s i (ω i)) • chainOp A T m ω
  | 0, _ => by simp [chainOp]
  | m + 1, ω => by
    simp only [chainOp]
    rw [chainOp_smul A T s m (Fin.init ω), Fin.prod_univ_castSucc]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul,
      Fin.init]
    rw [smul_smul]
    congr 1

end Phase

end

end GelfondSarnak.Pisot
