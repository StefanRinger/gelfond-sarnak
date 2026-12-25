import GelfondSarnak.PisotNumeration.CTermStatement

/-!
# The terminal table depends only on the reading data

Paper, Lemma `c:ray-tori` (proof of the hyperplane statement): the table `𝒯_{U,t,w}(x)` is a
function of the marker tests at the lower and upper levels, the lattice vector of the upper
marker box, the consistency of the chart remainder and the chart digits. This file proves the
corresponding congruence lemma: two points with the same reading data have the same table value.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

namespace CTermSetup

variable {M : Automaton (⌊β⌋₊ + 1) S} (St : CTermSetup β M)

/-- The consistency of the chart remainder at the level `l` (the condition of `table`). -/
def consAt (w l : ℕ) (x : Fin (dimP β) → ℝ) : Prop :=
  0 ≤ St.chartR w l x ∧ ∀ j ≤ St.h₀, St.chartR w l x + (j : ℝ) / (St.c * β ^ l) < 1

theorem cterm_min'_congr {s t : Finset ℕ} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by subst h; rfl

/-- Paper: c:ray-tori (proof). The terminal table is determined by the reading data: the
lower and upper marker sets, and, at the upper markers, the lattice vector of the box, the
consistency of the remainder and (when consistent) the chart digits. -/
theorem table_congr (tab : TermTable β S St.h₀) (U : Finset (S → S)) (t w : ℕ)
    (x x' : Fin (dimP β) → ℝ)
    (hL : St.lowerSet w x = St.lowerSet w x') (hU : St.upperSet w x = St.upperSet w x')
    (hcons : ∀ l ∈ St.upperSet w x, (St.consAt w l x ↔ St.consAt w l x'))
    (hdig : ∀ l ∈ St.upperSet w x, St.consAt w l x → ∀ j ≤ St.h₀, ∀ i,
      St.chartDigit w l x j i = St.chartDigit w l x' j i)
    (hbox : ∀ l ∈ St.upperSet w x,
      boxVec St.D0 St.B.P (St.chartPt w l x) = boxVec St.D0 St.B.P (St.chartPt w l x')) :
    St.table tab U t w x = St.table tab U t w x' := by
  unfold table
  by_cases hlo : (St.lowerSet w x).Nonempty
  swap
  · rw [dif_neg hlo, dif_neg (hL ▸ hlo)]
  have hlo' : (St.lowerSet w x').Nonempty := hL ▸ hlo
  rw [dif_pos hlo, dif_pos hlo']
  by_cases hup : (St.upperSet w x).Nonempty
  swap
  · rw [dif_neg hup, dif_neg (hU ▸ hup)]
  have hup' : (St.upperSet w x').Nonempty := hU ▸ hup
  rw [dif_pos hup, dif_pos hup']
  have hmin : (St.upperSet w x').min' hup' = (St.upperSet w x).min' hup :=
    (cterm_min'_congr hU hup hup').symm
  have hlmem : (St.upperSet w x).min' hup ∈ St.upperSet w x := Finset.min'_mem _ _
  rw [hmin]
  generalize (St.upperSet w x).min' hup = l at hlmem ⊢
  by_cases hc : 0 ≤ St.chartR w l x ∧
      ∀ j ≤ St.h₀, St.chartR w l x + (j : ℝ) / (St.c * β ^ l) < 1
  swap
  · have hc' : ¬ (0 ≤ St.chartR w l x' ∧
        ∀ j ≤ St.h₀, St.chartR w l x' + (j : ℝ) / (St.c * β ^ l) < 1) :=
      fun h => hc ((hcons l hlmem).2 h)
    rw [dif_neg hc, dif_neg hc']
  have hc' : 0 ≤ St.chartR w l x' ∧
      ∀ j ≤ St.h₀, St.chartR w l x' + (j : ℝ) / (St.c * β ^ l) < 1 := (hcons l hlmem).1 hc
  rw [dif_pos hc, dif_pos hc']
  have hd := hdig l hlmem hc
  have hd0 : ∀ i, St.chartDigit w l x 0 i = St.chartDigit w l x' 0 i :=
    fun i => by exact_mod_cast hd 0 (Nat.zero_le _) i
  have hdj : ∀ (j : Fin St.h₀) (i : ℕ), St.chartDigit w l x (j : ℕ) i =
      St.chartDigit w l x' (j : ℕ) i := fun j i => hd j j.2.le i
  have hW : ∀ m n, St.chartWordLF w l x m n = St.chartWordLF w l x' m n := by
    intro m n; unfold chartWordLF; simp only [hd0]
  have hR : St.resetSet w l x = St.resetSet w l x' := by
    unfold resetSet; simp only [hW]
  by_cases hres : (St.resetSet w l x).Nonempty
  swap
  · rw [dif_neg hres, dif_neg (hR ▸ hres)]
  have hres' : (St.resetSet w l x').Nonempty := hR ▸ hres
  rw [dif_pos hres, dif_pos hres']
  have hmin2 : (St.resetSet w l x').min' hres' = (St.resetSet w l x).min' hres :=
    (cterm_min'_congr hR hres hres').symm
  rw [hmin2]
  generalize (St.resetSet w l x).min' hres = j₀
  by_cases hst : (lowFirst M).run (toLetters β (St.chartWordLF w l x (cTermL β St.s w)
      (j₀ + (cTermRho St.Fr).length - cTermL β St.s w))) id ∈ St.Fr.V0
  swap
  · rw [dif_neg hst, dif_neg (by rw [← hW]; exact hst)]
  have hst' : (lowFirst M).run (toLetters β (St.chartWordLF w l x' (cTermL β St.s w)
      (j₀ + (cTermRho St.Fr).length - cTermL β St.s w))) id ∈ St.Fr.V0 := by
    rw [← hW]; exact hst
  rw [dif_pos hst, dif_pos hst']
  have hy : (⟨_, hst⟩ : St.Fr.V0) = ⟨_, hst'⟩ := Subtype.ext (by simp only [hW])
  rw [hy]
  unfold tableAt
  simp only [hdj, hd0, hbox l hlmem]

end CTermSetup

end GelfondSarnak.PisotNumeration
