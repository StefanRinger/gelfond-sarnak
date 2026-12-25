import GelfondSarnak.Morphic.TransitionRows

/-!
# Counting lemmas for the discarded classes and the two-ends exceptions in `d:integral-pair`

Paper, proof of Lemma d:integral-pair: "If either low residue is above `L₀ − H`, discard that
class. The upper density discarded is at most `(a + a')H/L₀`." and "At the low end this follows
by counting residues; at the top end, the bad cylinders total `O(K^W ρ_t)` integers."

The counts are elementary: affine images of `[0, N)`, residues modulo `L`, quotients by `L`,
and the reset-avoiding residues `resetBad` of `Automata/` (whose proportion is at most
`resetProbability`).
-/

set_option autoImplicit false

open Filter

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-- Counting along an affine progression is counting its values. -/
theorem card_affine_le (Q : ℕ → Prop) [DecidablePred Q] (a b N : ℕ) (ha : 1 ≤ a) :
    ((Finset.range N).filter fun n => Q (b + a * n)).card ≤
      ((Finset.Ico b (b + a * N)).filter Q).card := by
  apply Finset.card_le_card_of_injOn (fun n => b + a * n)
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
    refine ⟨⟨by omega, ?_⟩, hn.2⟩
    have : a * n < a * N := Nat.mul_lt_mul_of_pos_left hn.1 (by omega)
    omega
  · intro n _ m _ h
    have h' : a * n = a * m := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'

theorem div_add_le (b X L : ℕ) (hL : 1 ≤ L) : (b + X) / L ≤ b / L + X / L + 1 := by
  have h1 := Nat.div_add_mod b L
  have h2 := Nat.div_add_mod X L
  have h3 := Nat.mod_lt b (show 0 < L by omega)
  have h4 := Nat.mod_lt X (show 0 < L by omega)
  have h5 := Nat.div_mul_le_self (b + X) L
  have : (b + X) / L * L < (b / L + X / L + 2) * L := by
    rw [Nat.add_mul, Nat.add_mul]; nlinarith
  have := Nat.lt_of_mul_lt_mul_right this
  omega

/-- A single residue class meets an interval of length `X` in at most `X / L + 2` points. -/
theorem card_residue_le (b X L r : ℕ) (hL : 1 ≤ L) :
    ((Finset.Ico b (b + X)).filter fun v => v % L = r).card ≤ X / L + 2 := by
  calc _ ≤ (Finset.Icc (b / L) ((b + X) / L)).card := by
        apply Finset.card_le_card_of_injOn (fun v => v / L)
        · intro v hv
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hv
          simp only [Finset.coe_Icc, Set.mem_Icc]
          exact ⟨Nat.div_le_div_right hv.1.1, Nat.div_le_div_right hv.1.2.le⟩
        · intro v hv v' hv' h
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hv hv'
          simp only at h
          calc v = L * (v / L) + v % L := (Nat.div_add_mod v L).symm
            _ = L * (v' / L) + v' % L := by rw [h, hv.2, hv'.2]
            _ = v' := Nat.div_add_mod v' L
    _ ≤ X / L + 2 := by
        rw [Nat.card_Icc]
        have := div_add_le b X L hL
        generalize (b + X) / L = A at this ⊢
        generalize b / L = B at this ⊢
        generalize X / L = C at this ⊢
        omega

/-- Residues in a set `Bad` meet an interval of length `X` in at most `(X/L + 2)|Bad|` points. -/
theorem card_mod_le (b X L : ℕ) (hL : 1 ≤ L) (Bad : Finset ℕ) :
    ((Finset.Ico b (b + X)).filter fun v => v % L ∈ Bad).card ≤ (X / L + 2) * Bad.card := by
  have hsub : ((Finset.Ico b (b + X)).filter fun v => v % L ∈ Bad) ⊆
      Bad.biUnion fun r => (Finset.Ico b (b + X)).filter fun v => v % L = r := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨v % L, hv.2, hv.1, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Bad, ((Finset.Ico b (b + X)).filter fun v => v % L = r).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Bad, (X / L + 2) :=
        Finset.sum_le_sum fun r _ => card_residue_le b X L r hL
    _ = (X / L + 2) * Bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Counting through the quotient by `L` loses at most a factor `L`. -/
theorem card_div_le (Q : ℕ → Prop) [DecidablePred Q] (b X L : ℕ) (hL : 1 ≤ L) :
    ((Finset.Ico b (b + X)).filter fun v => Q (v / L)).card ≤
      L * ((Finset.range ((b + X) / L + 1)).filter Q).card := by
  have hsub : ((Finset.Ico b (b + X)).filter fun v => Q (v / L)) ⊆
      ((Finset.range ((b + X) / L + 1)).filter Q).biUnion fun h => Finset.Ico (h * L) (h * L + L) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_Ico] at hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    refine ⟨v / L, ⟨?_, hv.2⟩, Nat.div_mul_le_self v L, ?_⟩
    · have := Nat.div_le_div_right (c := L) hv.1.2.le
      omega
    · have := Nat.lt_div_mul_add (a := v) (show 0 < L by omega)
      linarith
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ h ∈ (Finset.range ((b + X) / L + 1)).filter Q, (Finset.Ico (h * L) (h * L + L)).card :=
        Finset.card_biUnion_le
    _ = L * ((Finset.range ((b + X) / L + 1)).filter Q).card := by
        simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Integers whose quotient by `Lq` lies in `Bad`. -/
theorem card_quot_le (Hm Lq : ℕ) (hLq : 1 ≤ Lq) (Bad : Finset ℕ) :
    ((Finset.range Hm).filter fun h => h / Lq ∈ Bad).card ≤ Lq * Bad.card := by
  have hsub : ((Finset.range Hm).filter fun h => h / Lq ∈ Bad) ⊆
      Bad.biUnion fun c => Finset.Ico (c * Lq) (c * Lq + Lq) := by
    intro h hh
    simp only [Finset.mem_filter] at hh
    simp only [Finset.mem_biUnion, Finset.mem_Ico]
    refine ⟨h / Lq, hh.2, Nat.div_mul_le_self h Lq, ?_⟩
    have := Nat.lt_div_mul_add (a := h) (show 0 < Lq by omega)
    linarith
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ Bad, (Finset.Ico (c * Lq) (c * Lq + Lq)).card := Finset.card_biUnion_le
    _ = Lq * Bad.card := by
        simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- The reset-avoiding residues modulo `k^T`, as natural representatives. -/
def resetBad {k r : ℕ} (hk : 0 < k) (z : DigitBlock k r) (T : ℕ) : Finset ℕ :=
  (Finset.range (k ^ T)).filter fun c => lowResetResidue hk z T (c : ZMod (k ^ T))

open Classical in
theorem resetBad_subset {k r : ℕ} (hk : 0 < k) (z : DigitBlock k r) (T : ℕ) :
    resetBad hk z T ⊆ Finset.range (k ^ T) := by
  unfold resetBad; exact Finset.filter_subset _ _

open Classical in
theorem card_resetBad {k r : ℕ} (hk : 0 < k) (z : DigitBlock k r) (T : ℕ) :
    (resetBad hk z T).card = Nat.card {y : ZMod (k ^ T) // lowResetResidue hk z T y} := by
  classical
  have : NeZero (k ^ T) := ⟨pow_ne_zero _ hk.ne'⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun (c : ℕ) _ => ((c : ZMod (k ^ T)))) ?_ ?_ ?_
  · intro c hc
    simp only [resetBad, Finset.mem_filter] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc.2
  · intro c hc c' hc' h
    simp only [resetBad, Finset.mem_filter, Finset.mem_range] at hc hc'
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hc.1, ZMod.val_natCast_of_lt hc'.1] at h1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    simp only [resetBad, Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt y, by rwa [ZMod.natCast_zmod_val]⟩

/-- At most a proportion `resetProbability` of the residues avoids the reset. -/
theorem card_resetBad_le {k r : ℕ} (hk : 0 < k) (z : DigitBlock k r) (T : ℕ) :
    ((resetBad hk z T).card : ℝ) ≤ (k : ℝ) ^ T * resetProbability k r T := by
  have h := lowResetResidue_fraction_le hk z T
  rw [← card_resetBad] at h
  have hpos : (0 : ℝ) < (k : ℝ) ^ T := pow_pos (by exact_mod_cast hk) T
  rw [div_le_iff₀ hpos] at h
  linarith

open Classical in
theorem low_bad_iff {k r : ℕ} (hk : 0 < k) (z : DigitBlock k r) (T h : ℕ) :
    lowResetResidue hk z T (h : ZMod (k ^ T)) ↔ h % k ^ T ∈ resetBad hk z T := by
  simp only [resetBad, Finset.mem_filter, Finset.mem_range]
  rw [ZMod.natCast_mod]
  exact ⟨fun h1 => ⟨Nat.mod_lt _ (pow_pos hk T), h1⟩, fun h1 => h1.2⟩

open Classical in
theorem high_bad_iff {k r : ℕ} (hk : 0 < k) (z : DigitBlock k r) (W T h : ℕ) (hTW : T ≤ W)
    (hh : h < k ^ W) :
    AvoidsReset z (highDigitWord hk W T h) ↔ h / k ^ (W - T) ∈ resetBad hk z T := by
  simp only [resetBad, Finset.mem_filter, Finset.mem_range]
  have hlt := high_quotient_lt hk W T h hTW hh
  exact ⟨fun h1 => ⟨hlt, h1⟩, fun h1 => h1.2⟩

end

end GelfondSarnak.Morphic
