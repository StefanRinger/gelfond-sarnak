import GelfondSarnak.Pisot.ClassCycle
import GelfondSarnak.Pisot.TraceChange

/-!
# Class shapes, integer traces and exact changes (Appendix E, proof of `d:pisot-integer-change`)

* `fullLegal_digitsLF`: a digit factor whose top `g₀` digits vanish has full type.
* `trInt`: `Tr(β^k δ)` as an integer (`trInt_eq` for integral `δ`).
* `Shp`, `ShpOK`, `ShpContr`, `shp`: a canonical choice of a class shape for every band pair,
  preferring a contracting one (`shp_ok`, `shp_contr`, `shp_none`); `dlt w c`: the change of the
  `c`-th member of the cycle of the class of `w`.
* `exact_change`: "The remaining error tending to zero is absorbed into the lower remainder at zero,
  preserving its cap": band substitutions plus a small change `t` of the remainder, when the
  remainder is `ε`-far from `0` and from every cap and `|t| < ε`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-! ### Padded digit factors -/

theorem fullLegal_digitsLF (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) (hg : g0 β ≤ n)
    (hz : ∀ i, m + n - g0 β ≤ i → i < m + n → digitAt β x i = 0) :
    FullLegal β (toLetters β (digitsLF β x m n)) := by
  have hβ : 1 < β := hP.2.1
  set g := g0 β with hgdef
  set K := max (m + n) (topPlace β x) with hKdef
  have hK : x < β ^ (K + 1) :=
    (lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (by omega))
  have hleg := (greedy_expansion hβ hx hK).1
  have hrd : (digitsFromTo β x K 0).reverse = digitsLF β x 0 (K + 1) := by
    have := reverse_digitsFromTo (β := β) x (K := K) (L := 0) (Nat.zero_le _)
    rwa [Nat.sub_zero] at this
  have hsplit : digitsLF β x 0 (K + 1) = digitsLF β x 0 m ++ digitsLF β x m (n - g) ++
      digitsLF β x (m + (n - g)) g ++ digitsLF β x (m + n) (K + 1 - (m + n)) := by
    have hK1 : K + 1 = m + ((n - g) + (g + (K + 1 - (m + n)))) := by
      have : m + n ≤ K := le_max_left _ _
      omega
    conv_lhs => rw [hK1]
    rw [digitsLF_add, digitsLF_add, digitsLF_add, zero_add, show m + (n - g) + g = m + n by omega]
    simp only [List.append_assoc]
  have hZ : digitsLF β x (m + (n - g)) g = List.replicate g 0 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [digitsLF, List.getElem_map, List.getElem_range, List.getElem_replicate]
    simp only [length_digitsLF] at h1
    exact hz _ (by omega) (by omega)
  have hW : digitsFromTo β x K 0 = (digitsLF β x (m + n) (K + 1 - (m + n))).reverse ++
      List.replicate g 0 ++ ((digitsLF β x m (n - g)).reverse ++ (digitsLF β x 0 m).reverse) := by
    rw [← List.reverse_reverse (digitsFromTo β x K 0), hrd, hsplit, hZ]
    simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [hW, legal_zsplit hP] at hleg
  have hB : Legal β (digitsLF β x m (n - g)).reverse := by
    have := hleg.2
    unfold Legal at this ⊢
    rw [legalFrom_append] at this
    exact this.1
  intro c hc
  rw [map_val_toLetters_digitsLF hβ hx, show n = (n - g) + g by omega, digitsLF_add,
    List.reverse_append, hZ, List.reverse_replicate, legalFrom_append]
  exact ⟨(zeros_reset hP hc).1, by rw [(zeros_reset hP hc).2]; exact hB⟩

/-! ### Integer traces -/

variable (β) in
/-- `Tr(β^k δ)` as an integer. -/
def trInt (k : ℕ) (δ : Fld β) : ℤ := round (trPow β k δ)

theorem trInt_eq [Fact (IsIntegral ℤ β)] {δ : Fld β} (hδ : IsIntegral ℤ δ) (k : ℕ) :
    ((trInt β k δ : ℤ) : ℝ) = trPow β k δ := by
  obtain ⟨z, hz⟩ := trPow_eq_int hδ k
  rw [trInt, hz, round_intCast]

theorem trInt_zero (k : ℕ) : trInt β k 0 = 0 := by
  simp [trInt, trPow]

/-! ### Canonical class shapes -/

/-- Shape data `(e₁, f₁, e₂, f₂, δ)`. -/
abbrev Shp (β : ℝ) := ℕ × ℕ × ℕ × ℕ × (WPair β → Fld β)

variable {S : Type} [Fintype S] [DecidableEq S]

/-- A class shape for the class of `w`. -/
def ShpOK (M : Automaton (⌊β⌋₊ + 1) S) (p q C₀ : ℕ) (cls : WPair β → Finset (WPair β))
    (w : WPair β) (sh : Shp β) : Prop :=
  ClassShape M p q C₀ w (cls w) sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1 sh.2.2.2.2

/-- The contraction of the class mean with the shape `sh`. -/
def ShpContr {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) (ε₁ : ℝ)
    (cls : WPair β → Finset (WPair β)) (w : WPair β) (sh : Shp β) : Prop :=
  ∀ (θ : ℝ) (k : ℕ) (U₁ U₂ : Finset (S → S)), MinImage (lowFirst M) β U₁ →
    MinImage (lowFirst M) β U₂ → ∀ v ∈ perpSub (V₂ := Fr.V0) Fr.frameK,
      ‖(((cls w).card : ℂ))⁻¹ • ∑ w' ∈ cls w, ePhase (θ * trPow β k (sh.2.2.2.2 w')) •
        permOp (Fr.toPerm (Fr.gAct U₁ (mid sh.1 sh.2.1 w'.1)))
          (Fr.toPerm (Fr.gAct U₂ (mid sh.2.2.1 sh.2.2.2.1 w'.2))) v‖ ≤ (1 - ε₁) * ‖v‖

theorem contracts_iff {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β)
    (p q C₀ : ℕ) (ε₁ : ℝ) (cls : WPair β → Finset (WPair β)) (w : WPair β) :
    Contracts Fr p q C₀ ε₁ cls w ↔ ∃ sh, ShpOK M p q C₀ cls w sh ∧ ShpContr Fr ε₁ cls w sh :=
  ⟨fun ⟨e₁, f₁, e₂, f₂, δ, h1, h2⟩ => ⟨(e₁, f₁, e₂, f₂, δ), h1, h2⟩,
    fun ⟨⟨e₁, f₁, e₂, f₂, δ⟩, h1, h2⟩ => ⟨e₁, f₁, e₂, f₂, δ, h1, h2⟩⟩

open Classical in
/-- The canonical shape of the class of `w`: a contracting one if there is one, else any shape,
else none (then the class is a singleton). -/
def shp {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) (p q C₀ : ℕ) (ε₁ : ℝ)
    (cls : WPair β → Finset (WPair β)) (w : WPair β) : Option (Shp β) :=
  if h : ∃ sh, ShpOK M p q C₀ cls w sh ∧ ShpContr Fr ε₁ cls w sh then some h.choose
  else if h' : ∃ sh, ShpOK M p q C₀ cls w sh then some h'.choose else none

section ShpLemmas

variable {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) {p q C₀ : ℕ} {ε₁ : ℝ}
  {cls : WPair β → Finset (WPair β)}

theorem shp_ok {w : WPair β} {sh : Shp β} (h : shp Fr p q C₀ ε₁ cls w = some sh) :
    ShpOK M p q C₀ cls w sh := by
  unfold shp at h
  split_ifs at h with h1 h2
  · cases h; exact h1.choose_spec.1
  · cases h; exact h2.choose_spec

theorem shp_contr {w : WPair β} (hc : Contracts Fr p q C₀ ε₁ cls w) :
    ∃ sh, shp Fr p q C₀ ε₁ cls w = some sh ∧ ShpContr Fr ε₁ cls w sh := by
  have h1 := (contracts_iff Fr p q C₀ ε₁ cls w).1 hc
  refine ⟨h1.choose, ?_, h1.choose_spec.2⟩
  unfold shp
  rw [dif_pos h1]

theorem shp_none (hpart : IsBandPartition M p q C₀ cls) {w : WPair β}
    (h : shp Fr p q C₀ ε₁ cls w = none) : cls w = {w} := by
  rcases hpart.2.2 w with h1 | ⟨e₁, f₁, e₂, f₂, δ, hs⟩
  · exact h1
  · exfalso
    unfold shp at h
    split_ifs at h with h2 h3
    exact h3 ⟨(e₁, f₁, e₂, f₂, δ), hs⟩

end ShpLemmas

/-- The change `δ` of the `c`-th member of the cycle of the class of `w` (zero without shape). -/
def dlt {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) (p q C₀ : ℕ) (ε₁ : ℝ)
    (cls : WPair β → Finset (WPair β)) (w : WPair β) (c : ℕ) : Fld β :=
  match shp Fr p q C₀ ε₁ cls w with
  | some sh => sh.2.2.2.2 (cyc (cls w) w c)
  | none => 0

/-! ### Exact changes of one input -/

theorem digitAt_eq_of_dft (hβ : 1 < β) {x y : ℝ} {K : ℕ} (hx : x < β ^ (K + 1))
    (hy : y < β ^ (K + 1)) (h : digitsFromTo β x K 0 = digitsFromTo β y K 0) (i : ℕ) :
    digitAt β x i = digitAt β y i := by
  by_cases hi : i ≤ K
  · have := congrArg (fun l => l[K - i]?) h
    simp only [digitsFromTo, Nat.sub_zero, List.getElem?_map,
      List.getElem?_range (show K - i < K + 1 by omega), Option.map_some, Option.some.injEq] at this
    rwa [show K - (K - i) = i by omega] at this
  · rw [digitAt_eq_zero_of_lt hβ hx (by omega), digitAt_eq_zero_of_lt hβ hy (by omega)]

/-- Paper, Appendix E, proof of `d:pisot-integer-change`: band substitutions and a small change
of the remainder at cut zero give the greedy digits of `x + Σ β^{a_j}(val w'_j − val w_j) + t`, when
the remainder of `x` stays `ε`-away from `0` and from every cap and `|t| < ε`. -/
theorem exact_change (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) {K C₀ : ℕ} (hK : x < β ^ (K + 1))
    (a : ℕ → ℕ) (w' : ℕ → List (Dig β)) (m : ℕ)
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1)) (htop : ∀ j < m, a j + 2 * C₀ ≤ K + 1)
    (hok : ∀ j < m, w' j = bandAt β x (a j) C₀ ∨
      ((∃ e f, BandSplit β C₀ (bandAt β x (a j) C₀) e f) ∧
        AgreeThirds C₀ (bandAt β x (a j) C₀) (w' j) ∧ LegalLF β (w' j)))
    {t εr : ℝ} (ht : |t| < εr) (hr0 : εr ≤ rh β x 0) (hrc : ∀ c ∈ caps β, εr ≤ |rh β x 0 - c|) :
    0 ≤ x + bandShift β x C₀ a w' m + t ∧
      (∀ i, (∀ j < m, i < a j ∨ a j + 2 * C₀ ≤ i) →
        digitAt β (x + bandShift β x C₀ a w' m + t) i = digitAt β x i) ∧
      ∀ j < m, digitsLF β (x + bandShift β x C₀ a w' m + t) (a j) (2 * C₀) = (w' j).map Fin.val := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨h0, hK', hrh, hcap, hout, hin⟩ := multi_band hP hx hK a w' m hmono htop hok
  set y := x + bandShift β x C₀ a w' m with hy
  obtain ⟨hleg, -, hlt⟩ := greedy_expansion hβ hx hK
  have hcaps : capAfter β 1 (digitsFromTo β x K 0) ∈ caps β := ⟨_, hleg, rfl⟩
  have hd := hrc _ hcaps
  have habs := abs_lt.1 ht
  have hle : rh β x 0 ≤ capAfter β 1 (digitsFromTo β x K 0) - εr := by
    rw [abs_sub_comm, abs_of_pos (by linarith)] at hd
    linarith
  obtain ⟨g0', g1', g2', -⟩ := rem_shift hβ h0 hK' (t := t) (by rw [hrh]; linarith)
    (by rw [hrh, hcap]; linarith)
  have hdig : ∀ i, digitAt β (y + t) i = digitAt β y i := digitAt_eq_of_dft hβ g1' hK' g2'
  refine ⟨g0', fun i hi => by rw [hdig, hout i hi], fun j hj => ?_⟩
  rw [← hin j hj]
  unfold digitsLF
  exact List.map_congr_left fun i _ => hdig _

end

end GelfondSarnak.Pisot
