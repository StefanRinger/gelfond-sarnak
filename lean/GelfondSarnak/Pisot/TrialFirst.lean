import GelfondSarnak.Pisot.TrialSecond

/-!
# The first word of a successful class (Appendix E, proof of Lemma `d:pisot-trial`)

"The first word consists of zeros on its two outer thirds and, in the middle, of one region for
every certificate: a correcting prefix `w_π` making the region act trivially, the slot
`Y_e(a, τ)`, and `n − 1` further copies of the `τ`-slot spaced by a multiple of the period of `β`
modulo `p`, so that the total `τ`-change lies in `p𝒪`, while the copies act trivially because
`n − 1` is a multiple of `|Sym(V₀)|`."

* `Design`: the certificates `Y e a τ`, the correcting prefixes `w_π e`, the filler lengths `j e`
  and the number `nr = n − 1` of further copies.
* `Design.reg e a τ = w_π z Y(a,τ) z (0^j z Y(0,τ) z)^{nr} z`, `Design.regions sel`,
  `Design.word L R sel = 0^L z regions z 0^R`.
* `Design.dq_mid`: the double quotient of the middle actions over the slot of region `e` is
  `S certGen(Y e) S⁻¹`, with `S` independent of `e` and of the entrance.
* `Design.image_mid`: the exit images through the middle do not depend on the slots.
* `Design.val_word_sub`: the value changes.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The word of zeros over the digit alphabet. -/
abbrev zs (β : ℝ) (l : ℕ) : List (Dig β) := zeros (Nat.succ_pos ⌊β⌋₊) l

theorem valLF_rep (u : List (Dig β)) (n : ℕ) :
    valLF β (rep u n) = valLF β u * ∑ i ∈ Finset.range n, β ^ (i * u.length) := by
  induction n with
  | zero => simp [rep_zero, valLF_nil]
  | succ n ih =>
    rw [rep_succ, valLF_append, ih, Finset.sum_range_succ']
    simp only [zero_mul, pow_zero]
    have : ∑ k ∈ Finset.range n, β ^ ((k + 1) * u.length) =
        β ^ u.length * ∑ k ∈ Finset.range n, β ^ (k * u.length) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (i + 1) * u.length = u.length + i * u.length by ring, pow_add]
    rw [this]
    ring

theorem length_rep (u : List (Dig β)) (n : ℕ) : (rep u n).length = n * u.length := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ, List.length_append, ih]; ring

/-- The data of the first word. -/
structure Design (Fr : PisotFrame (lowFirst M) β) where
  nc : ℕ
  Y : ℕ → Bool → Bool → List (Dig β)
  wπ : ℕ → List (Dig β)
  j : ℕ → ℕ
  nr : ℕ
  hY : ∀ e a τ, FullLegal β (Y e a τ)
  hlen : ∀ e a τ, (Y e a τ).length = (Y e false false).length
  hwπ : ∀ e, FullLegal β (wπ e)
  hact : ∀ e, Fr.toPerm (Fr.gAct Fr.V0 (wπ e)) = (Fr.toPerm (Fr.gAct Fr.V0 (Y e false false)))⁻¹
  hnr : ∀ σ : Equiv.Perm Fr.V0, σ ^ nr = 1

/-- The base selection. -/
def baseSel : ℕ → Bool × Bool := fun _ => (false, false)

/-- The selection varying the slot of region `e` only. -/
def varSel (e : ℕ) (a τ : Bool) : ℕ → Bool × Bool := Function.update baseSel e (a, τ)

theorem varSel_ff (e : ℕ) : varSel e false false = baseSel := by
  funext i
  by_cases h : i = e
  · subst h; simp [varSel, baseSel]
  · simp [varSel, Function.update, h]

namespace Design

variable {Fr : PisotFrame (lowFirst M) β} (X : Design Fr)

/-- The copy unit `0^j z Y(0,τ)`. -/
def unit (e : ℕ) (τ : Bool) : List (Dig β) := zs β (X.j e) ++ Fr.z ++ X.Y e false τ

/-- The region `w_π z Y(a,τ) z (0^j z Y(0,τ) z)^{nr} z`. -/
def reg (e : ℕ) (a τ : Bool) : List (Dig β) :=
  X.wπ e ++ Fr.z ++ X.Y e a τ ++ Fr.z ++ rep (X.unit e τ ++ Fr.z) X.nr ++ Fr.z

/-- All regions for a slot selection. -/
def regions (sel : ℕ → Bool × Bool) : List (Dig β) :=
  (List.range X.nc).flatMap fun e => X.reg e (sel e).1 (sel e).2


/-- The first word `0^L z regions z 0^R`. -/
def word (L R : ℕ) (sel : ℕ → Bool × Bool) : List (Dig β) :=
  zs β L ++ Fr.z ++ X.regions sel ++ Fr.z ++ zs β R

theorem fullLegal_unit (hP : IsPisot β) (e : ℕ) (τ : Bool) : FullLegal β (X.unit e τ) :=
  ((fullLegal_zeros (by linarith [hP.2.1]) _ _).append Fr.endsFull.fullLegal).append (X.hY e _ _)

theorem fullLegal_reg (hP : IsPisot β) (e : ℕ) (a τ : Bool) : FullLegal β (X.reg e a τ) := by
  have hz := Fr.endsFull.fullLegal
  exact ((((X.hwπ e).append hz).append (X.hY e a τ)).append hz |>.append
    (((X.fullLegal_unit hP e τ).append hz).rep X.nr)).append hz

theorem length_unit (e : ℕ) (τ : Bool) :
    (X.unit e τ).length = X.j e + Fr.z.length + (X.Y e false false).length := by
  simp [unit, zeros_length, X.hlen]
  omega

theorem length_reg (e : ℕ) (a τ : Bool) : (X.reg e a τ).length = (X.reg e false false).length := by
  simp only [reg, List.length_append, length_rep, X.length_unit, X.hlen e a τ]

theorem length_regions (sel : ℕ → Bool × Bool) :
    (X.regions sel).length = (X.regions baseSel).length := by
  unfold regions
  simp only [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [X.length_reg, X.length_reg e (baseSel e).1]

/-- The action of a region at `V₀`: `g(V₀, Y(a,τ)) g(V₀, w_π)`. -/
theorem act_reg (hP : IsPisot β) (e : ℕ) (a τ : Bool) :
    Fr.toPerm (Fr.gAct Fr.V0 (X.reg e a τ)) =
      Fr.toPerm (Fr.gAct Fr.V0 (X.Y e a τ)) * Fr.toPerm (Fr.gAct Fr.V0 (X.wπ e)) := by
  have hz := Fr.endsFull.fullLegal
  have hV := Fr.V0_minImage
  have hrep := ((X.fullLegal_unit hP e τ).append hz).rep X.nr
  have hB : FullLegal β (X.Y e a τ ++ Fr.z ++ rep (X.unit e τ ++ Fr.z) X.nr) :=
    ((X.hY e a τ).append hz).append hrep
  unfold reg
  rw [Fr.toPerm_gAct_append_z hV (((((X.hwπ e).append hz).append (X.hY e a τ)).append hz).append
      hrep),
    show X.wπ e ++ Fr.z ++ X.Y e a τ ++ Fr.z ++ rep (X.unit e τ ++ Fr.z) X.nr =
      X.wπ e ++ Fr.z ++ (X.Y e a τ ++ Fr.z ++ rep (X.unit e τ ++ Fr.z) X.nr) by simp,
    Fr.toPerm_gAct_append_z_append hV (X.hwπ e) hB,
    Fr.toPerm_gAct_append_z_append hV (X.hY e a τ) hrep, Fr.toPerm_gAct_rep (X.fullLegal_unit hP e τ),
    X.hnr, one_mul]

theorem act_reg_base (hP : IsPisot β) (e : ℕ) :
    Fr.toPerm (Fr.gAct Fr.V0 (X.reg e false false)) = 1 := by
  rw [X.act_reg hP, X.hact, mul_inv_cancel]

/-! ### Splitting the regions at `e` -/

theorem flatMap_range_split {α : Type} (F : ℕ → List α) {n e : ℕ} (he : e < n) :
    (List.range n).flatMap F = (List.range e).flatMap F ++ F e ++
      (List.range (n - e - 1)).flatMap fun i => F (e + 1 + i) := by
  conv_lhs => rw [show n = e + 1 + (n - e - 1) by omega, List.range_add, List.range_succ]
  simp [List.flatMap_append, List.flatMap_map, Function.comp_def]

/-- The regions below `e` and above `e` at the base selection. -/
def lt (e : ℕ) : List (Dig β) := (List.range e).flatMap fun i => X.reg i false false

def gt (e : ℕ) : List (Dig β) :=
  (List.range (X.nc - e - 1)).flatMap fun i => X.reg (e + 1 + i) false false

theorem regions_varSel {e : ℕ} (he : e < X.nc) (a τ : Bool) :
    X.regions (varSel e a τ) = X.lt e ++ X.reg e a τ ++ X.gt e := by
  unfold regions lt gt
  rw [flatMap_range_split _ he]
  have h1 : ∀ i ∈ List.range e, X.reg i (varSel e a τ i).1 (varSel e a τ i).2 =
      X.reg i false false := by
    intro i hi
    rw [List.mem_range] at hi
    simp [varSel, Function.update, show i ≠ e by omega, baseSel]
  have h2 : ∀ i ∈ List.range (X.nc - e - 1), X.reg (e + 1 + i) (varSel e a τ (e + 1 + i)).1
      (varSel e a τ (e + 1 + i)).2 = X.reg (e + 1 + i) false false := by
    intro i _
    simp [varSel, Function.update, show e + 1 + i ≠ e by omega, baseSel]
  rw [List.flatMap_congr h1, List.flatMap_congr h2]
  simp [varSel]

theorem regions_baseSel {e : ℕ} (he : e < X.nc) :
    X.regions baseSel = X.lt e ++ X.reg e false false ++ X.gt e := by
  have := X.regions_varSel he false false
  have e1 : varSel e false false = baseSel := by
    funext i; by_cases h : i = e
    · subst h; simp [varSel, baseSel]
    · simp [varSel, Function.update, h]
  rwa [e1] at this

theorem fullLegal_flatMap (hP : IsPisot β) (l : List ℕ) (f : ℕ → Bool × Bool) :
    FullLegal β (l.flatMap fun i => X.reg i (f i).1 (f i).2) := by
  induction l with
  | nil => exact fullLegal_nil β
  | cons i l ih => rw [List.flatMap_cons]; exact (X.fullLegal_reg hP _ _ _).append ih

theorem fullLegal_regions (hP : IsPisot β) (sel : ℕ → Bool × Bool) :
    FullLegal β (X.regions sel) := X.fullLegal_flatMap hP _ sel

theorem fullLegal_lt (hP : IsPisot β) (e : ℕ) : FullLegal β (X.lt e) :=
  X.fullLegal_flatMap hP _ baseSel

theorem fullLegal_gt (hP : IsPisot β) (e : ℕ) : FullLegal β (X.gt e) := by
  unfold gt
  induction (List.range (X.nc - e - 1)) with
  | nil => exact fullLegal_nil β
  | cons i l ih => rw [List.flatMap_cons]; exact (X.fullLegal_reg hP _ _ _).append ih

/-- Each region ends with `z`. -/
theorem reg_eq (e : ℕ) (a τ : Bool) : ∃ B, X.reg e a τ = B ++ Fr.z ∧
    B = X.wπ e ++ Fr.z ++ X.Y e a τ ++ Fr.z ++ rep (X.unit e τ ++ Fr.z) X.nr :=
  ⟨_, rfl, rfl⟩

/-- The part below region `e` in the middle ends with `z`. -/
theorem pre_endsZ (a e : ℕ) : ∃ A, zs β a ++ Fr.z ++ X.lt e = A ++ Fr.z := by
  cases e with
  | zero => exact ⟨zs β a, by simp [lt]⟩
  | succ e =>
    refine ⟨zs β a ++ Fr.z ++ X.lt e ++
      (X.wπ e ++ Fr.z ++ X.Y e false false ++ Fr.z ++ rep (X.unit e false ++ Fr.z) X.nr), ?_⟩
    simp [lt, List.range_succ, List.flatMap_append, reg]

/-- Base regions followed by `z T` act as `T` at `V₀`. -/
theorem act_base_regions (hP : IsPisot β) (g : ℕ → ℕ) (l : List ℕ) {T : List (Dig β)}
    (hT : FullLegal β T) :
    Fr.toPerm (Fr.gAct Fr.V0 (l.flatMap (fun i => X.reg (g i) false false) ++ Fr.z ++ T)) =
      Fr.toPerm (Fr.gAct Fr.V0 T) := by
  have hz := Fr.endsFull.fullLegal
  have hV := Fr.V0_minImage
  induction l with
  | nil => simpa using Fr.toPerm_gAct_z_append hV hT
  | cons i l ih =>
    have hfl : FullLegal β (l.flatMap fun i => X.reg (g i) false false) := by
      clear ih
      induction l with
      | nil => exact fullLegal_nil β
      | cons i l ih => rw [List.flatMap_cons]; exact (X.fullLegal_reg hP _ _ _).append ih
    obtain ⟨B, hB, hBdef⟩ := X.reg_eq (g i) false false
    have hBz : FullLegal β (B ++ Fr.z) := hB ▸ X.fullLegal_reg hP (g i) false false
    rw [List.flatMap_cons, hB,
      show B ++ Fr.z ++ l.flatMap (fun i => X.reg (g i) false false) ++ Fr.z ++ T =
        B ++ Fr.z ++ (l.flatMap (fun i => X.reg (g i) false false) ++ Fr.z ++ T) by simp,
      Fr.toPerm_gAct_append_z' hV hBz ((hfl.append hz).append hT), ih, ← hB,
      X.act_reg_base hP, mul_one]

/-! ### The middle word -/

/-- The middle `0^a z regions z 0^t`. -/
def midWord (a t : ℕ) (sel : ℕ → Bool × Bool) : List (Dig β) :=
  zs β a ++ Fr.z ++ X.regions sel ++ Fr.z ++ zs β t

theorem mid_append3 {α : Type} (A B C : List α) :
    mid A.length (A.length + B.length) (A ++ B ++ C) = B := by
  rw [mid_eq, Nat.add_sub_cancel_left, List.append_assoc, List.drop_left, List.take_left]

theorem mid_append3' {α : Type} (A B C : List α) {a b : ℕ} (ha : A.length = a)
    (hb : a + B.length = b) : mid a b (A ++ B ++ C) = B := by
  subst ha hb; exact mid_append3 A B C

theorem zs_add (k l : ℕ) : zs β (k + l) = zs β k ++ zs β l := zeros_add _ _ _

/-- The middle of the first word between split points in its outer zero thirds. -/
theorem mid_word {L R e₁ f₁ : ℕ} (sel : ℕ → Bool × Bool) (he₁ : e₁ ≤ L)
    (hf₁ : L + 2 * Fr.z.length + (X.regions baseSel).length ≤ f₁)
    (hf₁' : f₁ ≤ L + 2 * Fr.z.length + (X.regions baseSel).length + R) :
    mid e₁ f₁ (X.word L R sel) =
      X.midWord (L - e₁) (f₁ - (L + 2 * Fr.z.length + (X.regions baseSel).length)) sel := by
  set t := f₁ - (L + 2 * Fr.z.length + (X.regions baseSel).length)
  have e1 : X.word L R sel = zs β e₁ ++ X.midWord (L - e₁) t sel ++ zs β (R - t) := by
    unfold word midWord
    conv_lhs => rw [show L = e₁ + (L - e₁) by omega, zs_add, show R = t + (R - t) by omega,
      zs_add]
    simp only [List.append_assoc]
  have hlen : (X.midWord (L - e₁) t sel).length = f₁ - e₁ := by
    simp only [midWord, List.length_append, zeros_length, X.length_regions sel]
    omega
  rw [e1]
  exact mid_append3' _ _ _ (zeros_length _ _) (by rw [hlen]; omega)

/-- The action of the middle word with the slot of region `e` selected. -/
theorem act_mid (hP : IsPisot β) {U : Finset (S → S)} (hU : MinImage (lowFirst M) β U)
    {e : ℕ} (he : e < X.nc) (a t : ℕ) :
    ∃ W : Equiv.Perm Fr.V0, (∀ a'' τ'', Fr.toPerm (Fr.gAct U (X.midWord a t (varSel e a'' τ''))) =
      Fr.toPerm (Fr.gAct Fr.V0 (zs β t)) *
        (Fr.toPerm (Fr.gAct Fr.V0 (X.Y e a'' τ'')) * Fr.toPerm (Fr.gAct Fr.V0 (X.wπ e))) * W) := by
  have hz := Fr.endsFull.fullLegal
  have hV := Fr.V0_minImage
  have hβ0 : (0 : ℝ) < β := by linarith [hP.2.1]
  obtain ⟨A, hA⟩ := X.pre_endsZ a e
  have hAz : FullLegal β (A ++ Fr.z) := by
    rw [← hA]; exact ((fullLegal_zeros hβ0 _ _).append hz).append (X.fullLegal_lt hP e)
  have hpost : FullLegal β (X.gt e ++ Fr.z ++ zs β t) :=
    ((X.fullLegal_gt hP e).append hz).append (fullLegal_zeros hβ0 _ _)
  refine ⟨Fr.toPerm (Fr.gAct U (A ++ Fr.z)), fun a'' τ'' => ?_⟩
  obtain ⟨B, hB, -⟩ := X.reg_eq e a'' τ''
  have hBz : FullLegal β (B ++ Fr.z) := hB ▸ X.fullLegal_reg hP e a'' τ''
  have e1 : X.midWord a t (varSel e a'' τ'') =
      A ++ Fr.z ++ (B ++ Fr.z ++ (X.gt e ++ Fr.z ++ zs β t)) := by
    unfold midWord
    rw [X.regions_varSel he, hB,
      show zs β a ++ Fr.z ++ (X.lt e ++ (B ++ Fr.z) ++ X.gt e) ++ Fr.z ++ zs β t =
        (zs β a ++ Fr.z ++ X.lt e) ++ (B ++ Fr.z ++ (X.gt e ++ Fr.z ++ zs β t)) by simp, hA]
  rw [e1, Fr.toPerm_gAct_append_z' hU hAz (hBz.append hpost), Fr.toPerm_gAct_append_z' hV hBz hpost,
    ← hB, X.act_reg hP]
  have hgt : Fr.toPerm (Fr.gAct Fr.V0 (X.gt e ++ Fr.z ++ zs β t)) =
      Fr.toPerm (Fr.gAct Fr.V0 (zs β t)) := by
    unfold gt
    exact X.act_base_regions hP (fun i => e + 1 + i) _ (fullLegal_zeros hβ0 _ _)
  rw [hgt]

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: the double quotient of the middle
actions over the slot of region `e` is `S certGen(Y e) S⁻¹`, with `S = g(V₀, 0^t)`. -/
theorem dq_mid (hP : IsPisot β) {U : Finset (S → S)} (hU : MinImage (lowFirst M) β U)
    {e : ℕ} (he : e < X.nc) (a t : ℕ) :
    Fr.toPerm (Fr.gAct U (X.midWord a t (varSel e true true))) *
        (Fr.toPerm (Fr.gAct U (X.midWord a t (varSel e true false))))⁻¹ *
      (Fr.toPerm (Fr.gAct U (X.midWord a t (varSel e false true))) *
        (Fr.toPerm (Fr.gAct U (X.midWord a t (varSel e false false))))⁻¹)⁻¹ =
      Fr.toPerm (Fr.gAct Fr.V0 (zs β t)) * Fr.certGen (X.Y e) *
        (Fr.toPerm (Fr.gAct Fr.V0 (zs β t)))⁻¹ := by
  obtain ⟨W, hW⟩ := X.act_mid hP hU he a t
  rw [hW, hW, hW, hW]
  unfold PisotFrame.certGen PisotFrame.R
  group

/-- The exit images through the middle word do not depend on the slots. -/
theorem image_mid (hP : IsPisot β) {U : Finset (S → S)} (hU : MinImage (lowFirst M) β U)
    (a t : ℕ) (sel : ℕ → Bool × Bool) :
    (lowFirst M).image U (X.midWord a t sel) = (lowFirst M).image Fr.V0 (zs β t) := by
  have hz := Fr.endsFull.fullLegal
  have hβ0 : (0 : ℝ) < β := by linarith [hP.2.1]
  exact Fr.image_append_z_append hU ((((fullLegal_zeros hβ0 _ _).append hz).append
    (X.fullLegal_regions hP sel)).append hz) _

/-! ### Values -/

/-- The common length `Λ_e` of the copy units `0^j z Y(0,τ) z`. -/
def Λ (e : ℕ) : ℕ := (X.unit e false ++ Fr.z).length

theorem length_unit_z (e : ℕ) (τ : Bool) : (X.unit e τ ++ Fr.z).length = X.Λ e := by
  simp only [Λ, List.length_append, X.length_unit]

theorem val_unit_sub (e : ℕ) (τ : Bool) :
    valLF β (X.unit e τ ++ Fr.z) - valLF β (X.unit e false ++ Fr.z) =
      β ^ (X.j e + Fr.z.length) * (valLF β (X.Y e false τ) - valLF β (X.Y e false false)) := by
  simp only [unit, valLF_append, List.length_append, zeros_length, valLF_zeros, X.hlen e false τ]
  ring

theorem val_sandwich (P Q Q' T : List (Dig β)) (h : Q.length = Q'.length) :
    valLF β (P ++ Q ++ T) - valLF β (P ++ Q' ++ T) = β ^ P.length * (valLF β Q - valLF β Q') := by
  simp only [valLF_append, List.length_append, h]
  ring

theorem val_reg_shape (W Y Y' U U' : List (Dig β)) (n : ℕ) (hY : Y.length = Y'.length)
    (hU : U.length = U'.length) :
    valLF β (W ++ Fr.z ++ Y ++ Fr.z ++ rep U n ++ Fr.z) -
        valLF β (W ++ Fr.z ++ Y' ++ Fr.z ++ rep U' n ++ Fr.z) =
      β ^ (W.length + Fr.z.length) * (valLF β Y - valLF β Y') +
        β ^ (W.length + Fr.z.length + Y.length + Fr.z.length) * (valLF β U - valLF β U') *
          ∑ i ∈ Finset.range n, β ^ (i * U.length) := by
  simp only [valLF_append, List.length_append, valLF_rep, length_rep, hY, hU]
  ring

/-- The value change of a region: `β^{|w_π|+|z|}((Y(a,τ) − Y(0,0)) + ∑_{i<nr} β^{(i+1)Λ}
(Y(0,τ) − Y(0,0)))`. -/
theorem val_reg_sub (e : ℕ) (a τ : Bool) :
    valLF β (X.reg e a τ) - valLF β (X.reg e false false) =
      β ^ ((X.wπ e).length + Fr.z.length) * ((valLF β (X.Y e a τ) - valLF β (X.Y e false false)) +
        (∑ i ∈ Finset.range X.nr, β ^ ((i + 1) * X.Λ e)) *
          (valLF β (X.Y e false τ) - valLF β (X.Y e false false))) := by
  have hu := X.val_unit_sub e τ
  have hΛ' := X.length_unit_z e τ
  have hj : X.Λ e = X.j e + Fr.z.length + (X.Y e false false).length + Fr.z.length := by
    simp only [Λ, List.length_append, X.length_unit]
  unfold reg
  rw [val_reg_shape (Fr := Fr) _ _ _ _ _ _ (X.hlen e a τ) (by rw [hΛ']; rfl), hu, hΛ', X.hlen e a τ]
  have hsum : ∑ i ∈ Finset.range X.nr, β ^ ((i + 1) * X.Λ e) =
      β ^ X.Λ e * ∑ i ∈ Finset.range X.nr, β ^ (i * X.Λ e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (i + 1) * X.Λ e = X.Λ e + i * X.Λ e by ring, pow_add]
  rw [hsum, show β ^ X.Λ e = β ^ (X.j e + Fr.z.length + (X.Y e false false).length +
    Fr.z.length) from by rw [hj]]
  ring

/-- The offset `P_e` of the slot of region `e` in the first word `0^L z regions z 0^R`. -/
def slot (L e : ℕ) : ℕ := L + Fr.z.length + (X.lt e).length + (X.wπ e).length + Fr.z.length

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: the value change of the first word when
the slot of region `e` is set to `(a, τ)`. -/
theorem val_word_sub {e : ℕ} (he : e < X.nc) (L R : ℕ) (a τ : Bool) :
    valLF β (X.word L R (varSel e a τ)) - valLF β (X.word L R baseSel) =
      β ^ X.slot L e * ((valLF β (X.Y e a τ) - valLF β (X.Y e false false)) +
        (∑ i ∈ Finset.range X.nr, β ^ ((i + 1) * X.Λ e)) *
          (valLF β (X.Y e false τ) - valLF β (X.Y e false false))) := by
  have h1 := X.val_reg_sub e a τ
  have hl := X.length_reg e a τ
  unfold word
  have hre : ∀ Q : List (Dig β), zs β L ++ Fr.z ++ (X.lt e ++ Q ++ X.gt e) ++ Fr.z ++ zs β R =
      (zs β L ++ Fr.z ++ X.lt e) ++ Q ++ (X.gt e ++ Fr.z ++ zs β R) := fun Q => by simp
  rw [X.regions_varSel he, X.regions_baseSel he, hre (X.reg e a τ), hre (X.reg e false false),
    val_sandwich _ _ _ _ hl, h1]
  unfold slot
  simp only [List.length_append, zeros_length]
  rw [show L + Fr.z.length + (X.lt e).length + (X.wπ e).length + Fr.z.length =
    (L + Fr.z.length + (X.lt e).length) + ((X.wπ e).length + Fr.z.length) by ring, pow_add]
  ring

theorem length_word (L R : ℕ) (sel : ℕ → Bool × Bool) :
    (X.word L R sel).length = L + 2 * Fr.z.length + (X.regions baseSel).length + R := by
  simp only [word, List.length_append, zeros_length, X.length_regions sel]
  ring

/-- The region `e` lies inside the regions: `|lt e| + |reg e| ≤ |regions|`. -/
theorem lt_reg_le {e : ℕ} (he : e < X.nc) :
    (X.lt e).length + (X.reg e false false).length ≤ (X.regions baseSel).length := by
  rw [X.regions_baseSel he]
  simp

theorem length_reg_eq (e : ℕ) : (X.reg e false false).length = (X.wπ e).length + Fr.z.length +
    (X.Y e false false).length + Fr.z.length + X.nr * X.Λ e + Fr.z.length := by
  simp only [reg, List.length_append, length_rep, X.length_unit_z]

/-! ### Legality and the outer thirds -/

theorem fullLegal_word (hP : IsPisot β) (L R : ℕ) (sel : ℕ → Bool × Bool) :
    FullLegal β (X.word L R sel) := by
  have hz := Fr.endsFull.fullLegal
  have hβ0 : (0 : ℝ) < β := by linarith [hP.2.1]
  exact (((((fullLegal_zeros hβ0 _ _).append hz).append (X.fullLegal_regions hP sel)).append
    hz).append (fullLegal_zeros hβ0 _ _))

theorem zs_eq (k : ℕ) : zs β k = List.replicate k 0 := by
  simp [zeros, Fin.mk_zero]

theorem word_eq (L R : ℕ) (sel : ℕ → Bool × Bool) :
    X.word L R sel = zs β L ++ (Fr.z ++ X.regions sel ++ Fr.z) ++ zs β R := by
  simp [word]

theorem take_word {L R c : ℕ} (sel : ℕ → Bool × Bool) (hc : c ≤ L) :
    (X.word L R sel).take c = List.replicate c 0 := by
  rw [X.word_eq, List.append_assoc, List.take_append_of_le_length (by simp [zeros_length]; omega),
    zs_eq, List.take_replicate, min_eq_left hc]

theorem drop_word {L R c : ℕ} (sel : ℕ → Bool × Bool)
    (hc : L + 2 * Fr.z.length + (X.regions baseSel).length ≤ c) :
    (X.word L R sel).drop c =
      List.replicate (L + 2 * Fr.z.length + (X.regions baseSel).length + R - c) 0 := by
  have hl : (zs β L ++ (Fr.z ++ X.regions sel ++ Fr.z)).length =
      L + 2 * Fr.z.length + (X.regions baseSel).length := by
    simp only [List.length_append, zeros_length, X.length_regions sel]; ring
  rw [X.word_eq, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl, zs_eq,
    List.drop_replicate]
  congr 1
  omega

/-- The first word has split points `⌊2C₀/3⌋` and `2C₀` in its zero thirds. -/
theorem bandSplit_word {C₀ L R : ℕ} (sel : ℕ → Bool × Bool)
    (hlen : L + 2 * Fr.z.length + (X.regions baseSel).length + R = 2 * C₀)
    (hg : g0 β ≤ 2 * C₀ / 3) (hL : 2 * C₀ / 3 ≤ L) (hR : 2 * C₀ / 3 ≤ R) :
    BandSplit β C₀ (X.word L R sel) (2 * C₀ / 3) (2 * C₀) := by
  refine ⟨by rw [X.length_word, hlen], hg, le_rfl, by omega, le_rfl, ?_, ?_⟩
  · rw [X.take_word sel hL, List.drop_replicate]
    congr 1; omega
  · rw [List.take_of_length_le (by rw [X.length_word]; omega), X.drop_word sel (by omega)]
    congr 1; omega

/-- All selections agree on the zero thirds. -/
theorem agreeThirds_word {C₀ L R : ℕ} (sel sel' : ℕ → Bool × Bool)
    (hlen : L + 2 * Fr.z.length + (X.regions baseSel).length + R = 2 * C₀)
    (hL : 2 * C₀ / 3 ≤ L) (hR : 2 * C₀ / 3 ≤ R) :
    AgreeThirds C₀ (X.word L R sel) (X.word L R sel') := by
  refine ⟨by rw [X.length_word, X.length_word], by rw [X.take_word sel hL, X.take_word sel' hL], ?_⟩
  rw [X.drop_word sel (by omega), X.drop_word sel' (by omega)]

end Design

end

end GelfondSarnak.Pisot
