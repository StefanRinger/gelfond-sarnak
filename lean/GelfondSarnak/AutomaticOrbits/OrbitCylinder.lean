import GelfondSarnak.AutomaticOrbits.OrbitInterfaces
import GelfondSarnak.Automata.IntegerConversion
import GelfondSarnak.Automata.ResetOccurrence
import GelfondSarnak.Automata.ResetPowerSaving
import GelfondSarnak.Automata.ResetProbability
import GelfondSarnak.Automata.FramedWordComposition
import GelfondSarnak.Automata.ResetWord

/-!
# Lemma `b:z1-cylinder` ("One transformation for a long cylinder")

Paper, Lemma `b:z1-cylinder` and its proof: "Put `h = ⌊l/2⌋`. Discard residues with
`r mod q^h > q^h − H` … Discard also residues whose digits from `h` to `l − 1` do not contain
`z` … On the rest the words `[r+j]_l` for `0 ≤ j < H` have the same upper segment and no carry
into it. That segment contains `z` and forces a common minimal image. Consequently for each `j`
there exists a state `s_j` with `δ_{[r]_l}(s_j) = δ_{[r+j]_l}(ι)`. Reading the same remaining high
word gives `a(y+j) = A^♯(y)_{s_j}`."

The reset word `z` is the word of the frame `M.resetFrame`; the bound on the residues missing it
is `Automata.avoidsReset_fraction_le` with `Automata.resetProbability_power_bound`.

* `zOneCylinder_holds : ZOneCylinderStatement`, with `ε = min(1/4, ρ/2)`, `ρ` the reset saving
  exponent.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata

namespace OrbitCyl

variable {q : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- The automaton with another initial state. -/
def withInit (M : Automaton q S) (s : S) : Automaton q S := { M with initial := s }

theorem withInit_run (M : Automaton q S) (s : S) (w : List (Fin q)) (x : S) :
    (withInit M s).run w x = M.run w x := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih => exact ih _

/-- For padding-invariant rows the output after reading a word from any state depends only on
the value of the word. -/
theorem out_run_value (M : Automaton q S) (hq : 2 ≤ q) {A : Type*} (o : S → A)
    (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) (s : S) (w : List (Fin q)) :
    o (M.run w s) = o (M.run (lsdDigits hq (lsdWordValue w)) s) := by
  have hpad : ∀ w : List (Fin q), o ((withInit M s).run (w ++ [⟨0, by omega⟩])
      (withInit M s).initial) = o ((withInit M s).run w (withInit M s).initial) := fun w => by
    rw [Automaton.run_append, Automaton.run_singleton]
    exact hzero _
  have h := (withInit M s).output_eq_lsdOutput_value hq o hpad w
  unfold Automaton.lsdOutput at h
  rw [withInit_run, withInit_run] at h
  exact h

/-- The digits `h, …, h+k−1` of `r` as a block. -/
def midBlock (hq : 0 < q) (h k r : ℕ) : DigitBlock q k :=
  finFunctionFinEquiv.symm ⟨(r / q ^ h) % q ^ k, Nat.mod_lt _ (pow_pos hq k)⟩

theorem ofFn_midBlock (hq : 0 < q) (h k r : ℕ) :
    List.ofFn (midBlock hq h k r) = fixedLSDWord hq k (r / q ^ h) := rfl

/-- Paper: proof of `b:z1-cylinder`, the state `s_j`. -/
theorem window_state (M : Automaton q S) (hq : 2 ≤ q) (F : ResetFrame M) {A : Type*}
    (o : S → A) (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) (h k r j : ℕ)
    (hj : r % q ^ h + j < q ^ h) (hr : r < q ^ (h + k))
    (hgood : ¬ AvoidsReset F.resetDigits (midBlock (by omega) h k r)) :
    ∃ s : S, ∀ y : ℕ, y % q ^ (h + k) = r →
      M.lsdOutput hq o (y + j) = o (M.run (lsdDigits hq y) s) := by
  have hq0 : 0 < q := by omega
  set low0 := fixedLSDWord hq0 h r
  set lowj := fixedLSDWord hq0 h (r + j)
  set mid := fixedLSDWord hq0 k (r / q ^ h)
  have hpos : 0 < q ^ h := pow_pos hq0 h
  have hdiv : (r + j) / q ^ h = r / q ^ h := by
    have h1 : r + j = (r % q ^ h + j) + q ^ h * (r / q ^ h) := by
      have := Nat.mod_add_div r (q ^ h)
      omega
    rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
  have hw0 : fixedLSDWord hq0 (h + k) r = low0 ++ mid := fixedLSDWord_split hq h k r
  have hwj : fixedLSDWord hq0 (h + k) (r + j) = lowj ++ mid := by
    rw [fixedLSDWord_split hq h k (r + j), hdiv]
  -- the two minimal images agree
  have hmid : M.MinimalImage (M.image Finset.univ mid) := by
    have := F.minimal_image_of_not_avoidsReset (midBlock hq0 h k r) [] hgood
    rwa [M.image_nil, ofFn_midBlock] at this
  have hlow : M.MinimalImage (M.image (M.image Finset.univ low0) mid) := by
    have := F.minimal_image_of_not_avoidsReset (midBlock hq0 h k r) low0 hgood
    rwa [ofFn_midBlock] at this
  have hsub : M.image (M.image Finset.univ low0) mid ⊆ M.image Finset.univ mid :=
    M.image_mono (Finset.subset_univ _) mid
  have heqU : M.image (M.image Finset.univ low0) mid = M.image Finset.univ mid := by
    apply Finset.eq_of_subset_of_card_le hsub
    have := hmid.2 (low0 ++ mid)
    rwa [M.image_append] at this
  have hmem : M.run (lowj ++ mid) M.initial ∈ M.image (M.image Finset.univ low0) mid := by
    rw [heqU, M.run_append]
    exact M.run_mem_image mid (Finset.mem_univ _)
  rw [← M.image_append, M.mem_image_iff] at hmem
  obtain ⟨s, -, hs⟩ := hmem
  refine ⟨s, fun y hy => ?_⟩
  have hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial) := fun w => by
    rw [M.run_append, M.run_singleton]
    exact hzero _
  set m := y / q ^ (h + k)
  have hyd : y = r + q ^ (h + k) * m := by
    have := Nat.mod_add_div y (q ^ (h + k))
    rw [hy] at this
    exact this.symm
  have hrj : r + j < q ^ (h + k) := by
    have h1 : r / q ^ h < q ^ k := by
      rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, add_comm]
      exact hr
    have h2 : r + j = (r % q ^ h + j) + q ^ h * (r / q ^ h) := by
      have := Nat.mod_add_div r (q ^ h)
      omega
    calc r + j = (r % q ^ h + j) + q ^ h * (r / q ^ h) := h2
      _ < q ^ h + q ^ h * (r / q ^ h) := by omega
      _ = q ^ h * (r / q ^ h + 1) := by ring
      _ ≤ q ^ h * q ^ k := Nat.mul_le_mul_left _ h1
      _ = q ^ (h + k) := (pow_add _ _ _).symm
  have hvalj : lsdWordValue (fixedLSDWord hq0 (h + k) (r + j) ++ lsdDigits hq m) = y + j := by
    rw [lsdWordValue_append, fixedLSDWord_length, fixedLSDWord_value_of_lt _ _ _ hrj,
      show lsdWordValue (lsdDigits hq m) = m from lsdDigits_value hq m, hyd]
    ring
  have hval0 : lsdWordValue (fixedLSDWord hq0 (h + k) r ++ lsdDigits hq m) = y := by
    rw [lsdWordValue_append, fixedLSDWord_length, fixedLSDWord_value_of_lt _ _ _ hr,
      show lsdWordValue (lsdDigits hq m) = m from lsdDigits_value hq m, hyd]
  calc M.lsdOutput hq o (y + j)
      = o (M.run (fixedLSDWord hq0 (h + k) (r + j) ++ lsdDigits hq m) M.initial) := by
        rw [M.output_eq_lsdOutput_value hq o hpad, hvalj]
    _ = o (M.run (lsdDigits hq m) (M.run (lowj ++ mid) M.initial)) := by
        rw [hwj, M.run_append]
    _ = o (M.run (lsdDigits hq m) (M.run (low0 ++ mid) s)) := by rw [hs]
    _ = o (M.run (fixedLSDWord hq0 (h + k) r ++ lsdDigits hq m) s) := by
        rw [hw0, M.run_append (low0 ++ mid) (lsdDigits hq m) s]
    _ = o (M.run (lsdDigits hq y) s) := by rw [out_run_value M hq o hzero, hval0]

/-- The discarded residues. -/
def badResidues (hq : 2 ≤ q) (M : Automaton q S) (F : ResetFrame M) (h k H : ℕ) : Finset ℕ :=
  (Finset.range (q ^ (h + k))).filter fun r =>
    q ^ h < r % q ^ h + H ∨ AvoidsReset F.resetDigits (midBlock (by omega) h k r)

theorem badResidues_card_le (hq : 2 ≤ q) (M : Automaton q S) (F : ResetFrame M) (h k H : ℕ) :
    (badResidues hq M F h k H).card ≤
      H * q ^ k + q ^ h * Fintype.card {w : DigitBlock q k // AvoidsReset F.resetDigits w} := by
  have hq0 : 0 < q := by omega
  have hpos : 0 < q ^ h := pow_pos hq0 h
  unfold badResidues
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
  · -- carries into the middle segment
    have hsub : (Finset.range (q ^ (h + k))).filter (fun r => q ^ h < r % q ^ h + H) ⊆
        (Finset.range (q ^ k)).biUnion
          (fun m => (Finset.Ico (q ^ h - H) (q ^ h)).image (fun x => x + q ^ h * m)) := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_biUnion]
      refine ⟨r / q ^ h, ?_, ?_⟩
      · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hpos, ← pow_add, add_comm]
        exact hr.1
      · rw [Finset.mem_image]
        refine ⟨r % q ^ h, ?_, Nat.mod_add_div r (q ^ h)⟩
        rw [Finset.mem_Ico]
        exact ⟨Nat.sub_le_iff_le_add.mpr hr.2.le, Nat.mod_lt _ hpos⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ m ∈ Finset.range (q ^ k),
          ((Finset.Ico (q ^ h - H) (q ^ h)).image (fun x => x + q ^ h * m)).card
        ≤ ∑ _m ∈ Finset.range (q ^ k), H := by
          refine Finset.sum_le_sum fun m _ => (Finset.card_image_le).trans ?_
          rw [Nat.card_Ico]
          omega
      _ = H * q ^ k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · -- middle segments missing the reset word
    have hsub : (Finset.range (q ^ (h + k))).filter
        (fun r => AvoidsReset F.resetDigits (midBlock hq0 h k r)) ⊆
        ((Finset.range (q ^ h)) ×ˢ
          (Finset.univ.filter fun w : DigitBlock q k => AvoidsReset F.resetDigits w)).image
          (fun p => p.1 + q ^ h * (finFunctionFinEquiv p.2).val) := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_image]
      refine ⟨(r % q ^ h, midBlock hq0 h k r), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
        exact ⟨Nat.mod_lt _ hpos, Finset.mem_univ _, hr.2⟩
      · have hlt : r / q ^ h < q ^ k := by
          rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, add_comm]
          exact hr.1
        simp only [midBlock, Equiv.apply_symm_apply, Nat.mod_eq_of_lt hlt]
        exact Nat.mod_add_div r (q ^ h)
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_range, ← Fintype.card_subtype]

/-- `H ≤ q^{l/4}` from `H^4 ≤ q^l`. -/
theorem le_rpow_quarter {q l H : ℕ} (hq : 2 ≤ q) (hHl : H ^ 4 ≤ q ^ l) :
    (H : ℝ) ≤ (q : ℝ) ^ ((l : ℝ) / 4) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  by_contra hlt
  push Not at hlt
  have h1 : ((q : ℝ) ^ ((l : ℝ) / 4)) ^ 4 < (H : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have h2 : ((q : ℝ) ^ ((l : ℝ) / 4)) ^ 4 = (q : ℝ) ^ l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : ((H : ℝ)) ^ 4 ≤ (q : ℝ) ^ l := by exact_mod_cast hHl
  linarith

end OrbitCyl

open OrbitCyl

/-- Paper: Lemma `b:z1-cylinder` ("One transformation for a long cylinder"). -/
theorem zOneCylinder_holds : ZOneCylinderStatement := by
  intro q hq S _ _ M o hzero
  set F := M.resetFrame (by omega : 0 < q) with hF
  have hr : 0 < F.word.length := List.length_pos_of_ne_nil F.word_nonempty
  set ρ := resetSavingExponent q F.word.length with hρdef
  have hρ : 0 < ρ := resetSavingExponent_pos hq hr
  set E := Real.exp (((q : ℝ) ^ F.word.length)⁻¹) with hEdef
  have hE : 0 < E := Real.exp_pos _
  set ε := min (1 / 4 : ℝ) (ρ / 2) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ ρ / 2 := min_le_right _ _
  refine ⟨ε, q + E, hε, ?_⟩
  intro l H hH hHl
  set h := l / 2 with hhdef
  set k := l - h with hkdef
  have hhk : h + k = l := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  refine ⟨badResidues hq M F h k H, ?_, ?_, ?_⟩
  · intro r hr'
    unfold badResidues at hr'
    rw [Finset.mem_filter, Finset.mem_range] at hr'
    rw [Finset.mem_range, ← hhk]
    exact hr'.1
  · -- the number of discarded residues
    have hcard := badResidues_card_le hq M F h k H
    have hav := avoidsReset_fraction_le (by omega : 1 ≤ q) F.resetDigits k
    have hrp := resetProbability_power_bound hq hr k
    have hqk : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq0 k
    rw [div_le_iff₀ hqk] at hav
    set T := (q : ℝ) ^ ((1 - ε) * (l : ℝ)) with hT
    have hA : (H : ℝ) * (q : ℝ) ^ k ≤ q * T := by
      have h1 := le_rpow_quarter hq hHl
      have h2 : (q : ℝ) ^ k ≤ (q : ℝ) ^ ((l : ℝ) / 2 + 1) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hq1
        have : 2 * k ≤ l + 1 := by omega
        have : (2 * k : ℝ) ≤ l + 1 := by exact_mod_cast this
        linarith
      calc (H : ℝ) * (q : ℝ) ^ k ≤ (q : ℝ) ^ ((l : ℝ) / 4) * (q : ℝ) ^ ((l : ℝ) / 2 + 1) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (q : ℝ) ^ (1 + (3 / 4) * (l : ℝ)) := by
            rw [← Real.rpow_add hq0]
            congr 1
            ring
        _ ≤ (q : ℝ) ^ (1 + (1 - ε) * (l : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hq1
            have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            nlinarith
        _ = q * T := by rw [Real.rpow_add hq0, Real.rpow_one]
    have hB : (q : ℝ) ^ h *
        (Fintype.card {w : DigitBlock q k // AvoidsReset F.resetDigits w} : ℝ) ≤ E * T := by
      have h1 : (Fintype.card {w : DigitBlock q k // AvoidsReset F.resetDigits w} : ℝ) ≤
          (q : ℝ) ^ k * (E * ((q : ℝ) ^ k) ^ (-ρ)) := by
        calc _ ≤ resetProbability q F.word.length k * (q : ℝ) ^ k := hav
          _ ≤ (E * ((q : ℝ) ^ k) ^ (-ρ)) * (q : ℝ) ^ k := mul_le_mul_of_nonneg_right hrp hqk.le
          _ = _ := by ring
      have h2 : ((q : ℝ) ^ k) ^ (-ρ) ≤ (q : ℝ) ^ (-(ρ * ((l : ℝ) / 2))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
        apply Real.rpow_le_rpow_of_exponent_le hq1
        have : l ≤ 2 * k := by omega
        have : (l : ℝ) ≤ 2 * k := by exact_mod_cast this
        nlinarith
      have h3 : (q : ℝ) ^ h * (q : ℝ) ^ k = (q : ℝ) ^ (l : ℝ) := by
        rw [← pow_add, hhk, Real.rpow_natCast]
      calc (q : ℝ) ^ h * (Fintype.card {w : DigitBlock q k // AvoidsReset F.resetDigits w} : ℝ)
          ≤ (q : ℝ) ^ h * ((q : ℝ) ^ k * (E * (q : ℝ) ^ (-(ρ * ((l : ℝ) / 2))))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine h1.trans ?_
            apply mul_le_mul_of_nonneg_left _ hqk.le
            exact mul_le_mul_of_nonneg_left h2 hE.le
        _ = E * ((q : ℝ) ^ (l : ℝ) * (q : ℝ) ^ (-(ρ * ((l : ℝ) / 2)))) := by
            rw [← h3]; ring
        _ = E * (q : ℝ) ^ ((1 - ρ / 2) * (l : ℝ)) := by
            rw [← Real.rpow_add hq0]
            congr 2
            ring
        _ ≤ E * T := by
            apply mul_le_mul_of_nonneg_left _ hE.le
            apply Real.rpow_le_rpow_of_exponent_le hq1
            have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            nlinarith
    have hcardR : ((badResidues hq M F h k H).card : ℝ) ≤
        (H : ℝ) * (q : ℝ) ^ k +
          (q : ℝ) ^ h * (Fintype.card {w : DigitBlock q k // AvoidsReset F.resetDigits w} : ℝ) := by
      exact_mod_cast hcard
    calc ((badResidues hq M F h k H).card : ℝ) ≤ q * T + E * T := by linarith
      _ = (q + E) * T := by ring
  · intro r hrl hrbad
    have hrl' : r < q ^ (h + k) := by rw [hhk]; exact hrl
    have hgood : ¬ (q ^ h < r % q ^ h + H ∨
        AvoidsReset F.resetDigits (midBlock (by omega) h k r)) := by
      intro hb
      apply hrbad
      unfold badResidues
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hrl', hb⟩
    push Not at hgood
    have hs : ∀ j : Fin H, ∃ s : S, ∀ y : ℕ, y % q ^ (h + k) = r →
        M.lsdOutput hq o (y + j) = o (M.run (lsdDigits hq y) s) := fun j =>
      window_state M hq F o hzero h k r j (by have := j.isLt; omega) hrl' hgood.2
    choose sj hsj using hs
    refine ⟨fun v j => v (sj j), fun y hy => ?_⟩
    funext j
    exact hsj j y (by rw [hhk]; exact hy)

end GelfondSarnak.AutomaticOrbits
