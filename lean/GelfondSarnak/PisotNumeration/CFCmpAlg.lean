import GelfondSarnak.PisotNumeration.CFCmpOK

/-!
# Algebra for the path summands

Paper, Appendix C, proof of Proposition `c:finite-state-comparison`: "There are fixed many
terms, all coefficients of modulus at most one", and "The other group uses ordinary entries and
its terminal half-difference."

* `cfcmp_orbitAvg_sum`, `cfcmp_term_sum`: the orbit expectation and the terminal rows are linear
  in the table: `T = ∑_q T(q) e_q` moves the coefficients `T(q)` (which depend on the lower words
  and the integer remainder) into the central factor;
* `cfcmp_term_pt_norm_le`: the terminal rows of the point tables `e_q` are bounded by one;
* `cfcmp_half_ord_eq`: the fully ordinary expansion (second group of Type II);
* `cfcmp_cmatLetters_clocWord`, `cfcmp_clocWord_drop`: the high-first window words of
  `c:pisot-lower-elimination` versus the low-first digit words, and the lower words at `L` as
  suffixes of the central words.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The point table `e_q`. -/
def cfcmpPt (q : Q) : Q → ℂ := fun y => if y = q then 1 else 0

omit [Fintype Q] in
theorem cfcmp_pt_norm_le (q y : Q) : ‖cfcmpPt q y‖ ≤ 1 := by
  unfold cfcmpPt; split_ifs <;> simp

theorem cfcmp_tab_sum (tab : Q → ℂ) (y : Q) : tab y = ∑ q, tab q * cfcmpPt q y := by
  simp only [cfcmpPt, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

/-- The orbit expectation is linear in the table. -/
theorem cfcmp_orbitAvg_sum (Fr : PisotFrame Nm β) (U : Finset Q) (tab : Q → ℂ) (x : Q) :
    Fr.orbitAvg U tab x = ∑ q, tab q * Fr.orbitAvg U (cfcmpPt q) x := by
  classical
  unfold PisotFrame.orbitAvg
  split_ifs
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cfcmp_tab_sum tab, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · exact cfcmp_tab_sum tab x

/-- The terminal rows are linear in the table. -/
theorem cfcmp_term_sum (Fr : PisotFrame Nm β) (wtop : List (Dig β)) (tab : Q → ℂ) (p : Prop)
    (t : CMatTriple Q) :
    cfcmpTerm Fr wtop tab p t = ∑ q, tab q * cfcmpTerm Fr wtop (cfcmpPt q) p t := by
  classical
  unfold cfcmpTerm
  split_ifs
  · rw [cfcmp_tab_sum tab, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · rw [cfcmp_tab_sum tab (Nm.run wtop t.u), cfcmp_orbitAvg_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring

/-- The terminal rows of point tables are bounded by one. -/
theorem cfcmp_term_pt_norm_le (Fr : PisotFrame Nm β) (wtop : List (Dig β)) (q : Q) (p : Prop)
    (t : CMatTriple Q) : ‖cfcmpTerm Fr wtop (cfcmpPt q) p t‖ ≤ 1 := by
  classical
  have h1 := cfcmp_pt_norm_le q (Nm.run wtop t.u)
  have h2 := Fr.norm_orbitAvg_le (Nm.image t.U wtop) (cfcmpPt q) (cfcmp_pt_norm_le q)
    (Nm.run wtop t.u)
  unfold cfcmpTerm
  split_ifs
  · rw [norm_mul]; norm_num; linarith
  · rw [norm_mul]
    have := norm_sub_le (cfcmpPt q (Nm.run wtop t.u))
      (Fr.orbitAvg (Nm.image t.U wtop) (cfcmpPt q) (Nm.run wtop t.u))
    norm_num
    linarith

/-- The fully ordinary expansion: half the centred output of `w_c ws w_top` is the ordinary
path sum through the windows `ws` ending in the terminal half-difference. -/
theorem cfcmp_half_ord_eq (Fr : PisotFrame Nm β) (hfin : (caps β).Finite) (wc wtop : List (Dig β))
    (ws : List (List (Dig β))) (s : Q) (tab : Q → ℂ) :
    (1 / 2 : ℂ) * (tab (Nm.run (wc ++ (ws.flatten ++ wtop)) s) -
        Fr.orbitAvg (Nm.image Finset.univ (wc ++ (ws.flatten ++ wtop))) tab
          (Nm.run (wc ++ (ws.flatten ++ wtop)) s)) =
      cfcmpPathSum Nm hfin ws (cfcmpTerm Fr wtop tab False) (cfcmpStart Nm wc s) := by
  classical
  rw [cfcmp_pathSum_eq hfin ws _ (cfcmp_start_mem hfin wc s)]
  simp only [cfcmpTerm, cfcmpStep, cfcmpStart, ite_false, Nm.image_append, Nm.run_append]

omit [Fintype Q] [DecidableEq Q] in
/-- A high-first window word, reversed into letters, is the low-first digit word. -/
theorem cfcmp_cmatLetters_clocWord [Fact (IsIntegral ℤ β)] (x : ℝ) {h n : ℕ} (hn : n ≤ h) :
    cmatLetters β (clocWord β x h n) = toLetters β (digitsLF β x (h - n) n) := by
  unfold cmatLetters toLetters
  rw [← List.map_reverse]
  congr 1
  refine List.ext_getElem (by simp [clocWord, digitsLF]) fun i h1 h2 => ?_
  simp only [List.getElem_reverse, clocWord, digitsLF, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range]
  have hc : (clocWord β x h n).length = n := by simp [clocWord]
  have ha : (digitsLF β x (h - n) n).length = n := by simp [digitsLF]
  congr 1
  simp only [List.length_reverse] at h1
  omega

omit [Fintype Q] [DecidableEq Q] in
/-- The lower words at the cut `L` are the suffixes of the central words at `A ≥ L`. -/
theorem cfcmp_clocWord_drop [Fact (IsIntegral ℤ β)] (y : ℝ) {L A : ℕ} (hLA : L ≤ A) :
    clocWord β y L L = (clocWord β y A A).drop (A - L) := by
  refine List.ext_getElem (by simp [clocWord]; omega) fun i h1 h2 => ?_
  simp only [List.getElem_drop, clocWord, List.getElem_map, List.getElem_range]
  congr 1
  simp only [clocWord, List.length_map, List.length_range] at h1
  omega

end GelfondSarnak.PisotNumeration
