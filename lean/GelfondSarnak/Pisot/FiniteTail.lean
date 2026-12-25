import GelfondSarnak.Pisot.FrameXi
import GelfondSarnak.Pisot.Tables

/-!
# Finite tail information (Appendix C, Lemma `c:finite-tail`, algebraic part)

"The reset puts the image at `V₀` and makes its actual state `u` known from the lower readout. The
remaining word is padded. Apply Lemma `c:frame-quotient` [...]. For any lift `g` of the displayed
coset the value is `|K|⁻¹ ∑_{k∈K} o(f_U k g u)`, independently of the lift by normality."

* the orbit value `|K|⁻¹ ∑_k T(f_U(k c y))` of a class `c ∈ G/K` (`orbitVal`), independent of the
  lift (`orbitVal_qcls`);
* at an image reached through the frame word `z`, the orbit expectation is the orbit value of the
  class of the padded word above `z` (`orbitAvg_reset`);
* greedy digit strings are legal (`legalFrom_greedy`, `legal_digitsFromTo`);
* (c:finite-tail-formula) for the orbit table: if the low-first upper word of `u` is `p z w` with
  `w` padded, then `V_L(u)` is the orbit value at `V₀·w` of `A₀^{|w|} Ξ(val_β w)` at the state
  `δ_{pz}(id)` (`orbitTable_reset`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

/-! ### Orbit values of classes -/

section Frame

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

open Classical in
/-- The orbit value of a class `c ∈ G/K` at `y ∈ V₀`: `|K|⁻¹ ∑_{k ∈ K} T(f_U(k g y))` for a lift
`g` of `c`. -/
def orbitVal (U : Finset Q) (T : Q → ℂ) (c : F.FQ) (y : F.V0) : ℂ :=
  ((Fintype.card F.frameK : ℕ) : ℂ)⁻¹ *
    ∑ k : F.frameK, T (F.frameMap U ((k : Equiv.Perm F.V0)
      (((Quotient.out c : F.frameGroup) : Equiv.Perm F.V0) y)))

open Classical in
/-- The orbit value does not depend on the lift (normality of `K`). -/
theorem orbitVal_qcls (U : Finset Q) (T : Q → ℂ) {σ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup)
    (y : F.V0) :
    F.orbitVal U T (F.qcls σ) y = ((Fintype.card F.frameK : ℕ) : ℂ)⁻¹ *
      ∑ k : F.frameK, T (F.frameMap U ((k : Equiv.Perm F.V0) (σ y))) := by
  unfold orbitVal
  congr 1
  rw [F.qcls_of_mem hσ]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (F.frameK.subgroupOf F.frameGroup)
    (⟨σ, hσ⟩ : F.frameGroup)
  have hh' : ((Quotient.out (QuotientGroup.mk (⟨σ, hσ⟩ : F.frameGroup) :
      F.frameGroup ⧸ F.frameK.subgroupOf F.frameGroup) : F.frameGroup) : Equiv.Perm F.V0) =
      σ * (((h : F.frameGroup)) : Equiv.Perm F.V0) := by
    have := congrArg (fun g : F.frameGroup => (g : Equiv.Perm F.V0)) hh
    simpa using this
  rw [hh']
  have hhK : (((h : F.frameGroup)) : Equiv.Perm F.V0) ∈ F.frameK := h.2
  set k₁ : F.frameK := ⟨σ * ((h : F.frameGroup) : Equiv.Perm F.V0) * σ⁻¹,
    F.conj_mem_frameK hσ hhK⟩
  have e : ∀ k : F.frameK, ((k : Equiv.Perm F.V0)
      ((σ * ((h : F.frameGroup) : Equiv.Perm F.V0)) y)) =
      (((k * k₁ : F.frameK) : Equiv.Perm F.V0) (σ y)) := by
    intro k
    simp only [k₁, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  simp_rw [e]
  exact Fintype.sum_equiv (Equiv.mulRight k₁) _ _ (fun k => rfl)

/-- At an image reached through the frame word `z`, the orbit expectation is the orbit value of the
class of the padded word above `z`. -/
theorem orbitAvg_reset (hP : IsPisot β) {p w : List (Fin q)}
    (hl : LegalLF β (p ++ F.z ++ w)) (hpw : Padded β w) (T : Q → ℂ) (s : Q) :
    F.orbitAvg (N.image Finset.univ (p ++ F.z ++ w)) T (N.run (p ++ F.z ++ w) s) =
      F.orbitVal (N.image F.V0 w) T (F.cls F.V0 w)
        ⟨N.run (p ++ F.z) s, by rw [N.run_append]; exact F.run_z_mem _⟩ := by
  classical
  have hl' := hl
  unfold LegalLF Legal at hl'
  rw [List.map_append, List.reverse_append, legalFrom_append] at hl'
  have hw : LegalLF β w := hl'.1
  have hwf : FullLegal β w := fullLegal_of_padded hP hw hpw
  have himg : N.image Finset.univ (p ++ F.z) = F.V0 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [N.image_append]
      exact N.image_mono (Finset.subset_univ _) F.z
    · refine F.minimal.2 _ ?_
      have hz : LegalLF β F.z := F.legal
      unfold LegalLF Legal
      rw [List.map_append, List.reverse_append, legalFrom_append]
      refine ⟨hz, ?_⟩
      have hzc := hl'.2
      rw [List.map_append, List.reverse_append, legalFrom_append] at hzc
      -- the cap after the reversed `z` does not depend on the starting cap
      have hcap : ∀ c ∈ caps β, capAfter β c (F.z.map Fin.val).reverse =
          capAfter β 1 (F.z.map Fin.val).reverse := by
        intro c hc
        obtain ⟨hlen, hzero⟩ := F.padded
        set n := F.z.length - g0 β
        have hsplit : F.z = F.z.take n ++ F.z.drop n := (List.take_append_drop n F.z).symm
        have hdrop : (F.z.drop n).map Fin.val = List.replicate (g0 β) 0 := by
          rw [List.eq_replicate_iff]
          refine ⟨by simp [n]; omega, fun b hb => ?_⟩
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
          exact hzero d hd
        have hrev : (F.z.map Fin.val).reverse =
            List.replicate (g0 β) 0 ++ ((F.z.take n).map Fin.val).reverse := by
          conv_lhs => rw [hsplit]
          rw [List.map_append, List.reverse_append, hdrop, List.reverse_replicate]
        have hβ : 1 < β := hP.2.1
        obtain ⟨hc0, hc1⟩ := caps_mem hc
        rw [hrev, capAfter_append, capAfter_append, capAfter_zeros hβ.le hc0.le hc1,
          capAfter_zeros hβ.le zero_le_one le_rfl, min_eq_left (g0_spec hP c hc), mul_one,
          min_eq_left (one_le_pow₀ hβ.le)]
      have hc1 : capAfter β 1 (w.map Fin.val).reverse ∈ caps β :=
        capAfter_mem_caps (one_mem_caps β) hw
      rw [← hcap _ hc1]
      exact hzc.2
  have hU : N.image Finset.univ (p ++ F.z ++ w) = N.image F.V0 w := by
    rw [N.image_append, himg]
  have hmin : MinImage N β (N.image F.V0 w) := (minImage_image F.V0_minImage hwf).1
  have hy : N.run (p ++ F.z) s ∈ F.V0 := by rw [N.run_append]; exact F.run_z_mem _
  have hσ := F.toPerm_gAct_mem F.V0_minImage hwf
  rw [hU]
  unfold cls
  rw [F.orbitVal_qcls _ _ hσ]
  unfold orbitAvg
  split_ifs
  congr 1
  have hx : (⟨N.run F.z (N.run (p ++ F.z ++ w) s), F.run_z_mem _⟩ : F.V0) =
      F.toPerm (F.gAct F.V0 w) ⟨N.run (p ++ F.z) s, hy⟩ := by
    apply Subtype.ext
    rw [F.toPerm_gAct_apply F.V0_minImage hwf]
    simp only [gAct, F.frameMap_V0 hy]
    rw [N.run_append (p ++ F.z) w]
  refine Fintype.sum_congr _ _ fun k => ?_
  rw [hx]

end PisotFrame

end Frame

/-! ### Greedy digit strings are legal -/

section Greedy

variable {β : ℝ}

/-- The greedy digits of `t ∈ [0, c)`, `c ≤ 1`, are legal from the cap `c`. -/
theorem legalFrom_greedy (hβ : 1 < β) : ∀ (n : ℕ) (t c : ℝ), 0 ≤ t → t < c → c ≤ 1 →
    LegalFrom β c ((List.range n).map fun j => ⌊β * (betaMap β)^[j] t⌋₊)
  | 0, _, _, _, _, _ => by simp [LegalFrom]
  | n + 1, t, c, ht0, htc, hc1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hbt : 0 ≤ β * t := mul_nonneg (by linarith) ht0
    have hfl : ((⌊β * t⌋₊ : ℕ) : ℝ) = ((⌊β * t⌋ : ℤ) : ℝ) := by
      rw [← Int.natCast_floor_eq_floor hbt, Int.cast_natCast]
    have hj : (⌊β * t⌋₊ : ℝ) ≤ β * t := Nat.floor_le hbt
    have hbc : β * t < β * c := mul_lt_mul_of_pos_left htc (by linarith)
    have hT0 : 0 ≤ betaMap β t := by unfold betaMap; linarith [Int.floor_le (β * t)]
    have hT1 : betaMap β t < 1 := by unfold betaMap; linarith [Int.lt_floor_add_one (β * t)]
    have hTc : betaMap β t < capStep β c ⌊β * t⌋₊ := by
      unfold capStep
      refine lt_min hT1 ?_
      unfold betaMap
      rw [← hfl]
      linarith
    have hrest := legalFrom_greedy hβ n (betaMap β t) _ hT0 hTc (min_le_left _ _)
    show LegalFrom β c (⌊β * t⌋₊ :: _)
    refine ⟨by linarith, ?_⟩
    convert hrest using 2
    funext j
    simp only [Function.comp_apply, Function.iterate_succ_apply]

theorem legal_greedyDigitsAt (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : x < β ^ (K + 1)) :
    Legal β (greedyDigitsAt β x K) := by
  have hp : 0 < β ^ (K + 1) := pow_pos (by linarith) _
  exact legalFrom_greedy hβ (K + 1) _ 1 (div_nonneg hx hp.le) ((div_lt_one hp).2 hK) le_rfl

theorem legal_digitsFromTo (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {K L : ℕ} (hL : L ≤ K + 1)
    (hK : x < β ^ (K + 1)) : Legal β (digitsFromTo β x K L) := by
  have h := legal_greedyDigitsAt hβ hx hK
  rw [greedyDigitsAt_split hβ hx hL hK] at h
  unfold Legal at h
  rw [legalFrom_append] at h
  exact h.1

end Greedy

/-! ### The orbit table after a reset -/

section Table

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S]

theorem toLetters_val {l : List ℕ} (h : ∀ d ∈ l, d ≤ ⌊β⌋₊) :
    (toLetters β l).map Fin.val = l := by
  unfold toLetters
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun d hd => ?_
  simp [digitLetter, min_eq_left (h d hd)]

/-- The low-first upper word is legal. -/
theorem legalLF_upperWord (hβ : 1 < β) (u L : ℕ) :
    LegalLF β (upperWord β S u L).reverse := by
  have hK : ((u : ℕ) : ℝ) < β ^ (termHeight β S u L + 1) :=
    (lt_pow_topPlace hβ _).trans_le (pow_le_pow_right₀ hβ.le
      (by have := topPlace_le_termHeight (β := β) (S := S) u L; omega))
  have hl : Legal β (digitsFromTo β (u : ℝ) (termHeight β S u L) L) :=
    legal_digitsFromTo hβ (Nat.cast_nonneg u) (Nat.le_succ_of_le (le_termHeight u L)) hK
  have hdig : ∀ d ∈ digitsFromTo β (u : ℝ) (termHeight β S u L) L, d ≤ ⌊β⌋₊ := fun d hd =>
    Nat.le_floor (legalFrom_digit_lt (by linarith) _ 1 one_pos le_rfl hl d hd).le
  unfold LegalLF upperWord
  rw [List.map_reverse, List.reverse_reverse, toLetters_val hdig]
  exact hl

/-- Paper, Appendix C, Lemma `c:finite-tail`, (c:finite-tail-formula): if the low-first upper
word of `u` at the cut `L` is `p z w` with `w` padded, then the orbit table `V_L(u)` is the orbit
value at the terminal image `V₀·w` of the class `A₀^{|w|} Ξ(val_β w)` at the reset state
`δ_{pz}(id)`. -/
theorem orbitTable_reset (hP : IsPisot β) {M : Automaton (⌊β⌋₊ + 1) S}
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ) (L u : ℕ)
    {p w : List (Dig β)} (hsplit : (upperWord β S u L).reverse = p ++ Fr.z ++ w)
    (hpw : Padded β w) :
    orbitTable Fr tab I L u =
      Fr.orbitVal ((lowFirst M).image Fr.V0 w) (tab fun j => lowerWord β (u + I j) L)
        (Fr.A0 (Nat.succ_pos _) ^ w.length * Fr.xi (Nat.succ_pos _) (valLF β w))
        ⟨(lowFirst M).run (p ++ Fr.z) id, by
          rw [(lowFirst M).run_append]; exact Fr.run_z_mem _⟩ := by
  have hl := legalLF_upperWord (S := S) hP.2.1 u L
  rw [hsplit] at hl
  have hl' := hl
  unfold LegalLF Legal at hl'
  rw [List.map_append, List.reverse_append, legalFrom_append] at hl'
  have hw : LegalLF β w := hl'.1
  unfold orbitTable upperImage upperMap
  rw [hsplit, Fr.orbitAvg_reset hP hl hpw,
    Fr.cls_eq_A0_xi hP (Nat.succ_pos _) Fr.V0_minImage hw hpw]

end Table

end

end GelfondSarnak.Pisot
