import GelfondSarnak.PisotNumeration.CCubeMeas
import GelfondSarnak.PisotNumeration.CTorLegal

/-!
# Guarded windows and the greedy shift (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Between these runs the forward
replacement is unique and injective by greedy uniqueness, and is valid for every legal exterior";
"The certificates for its color provide strict interior lower and upper guards for both the
original and changed words."

A word is *guarded* if it is `0^{g₀} M 0^{g₀}` with `M` legal. A guarded word is legal from every
reachable cap and resets the cap to `1` (`c:cap-reset`). Hence (`ccube_greedy_shift`) if the
greedy word of `ρ ∈ [0,1)` contains the guarded word `P` at `[p, p + |P|)` and `P'` is guarded
of the same length, then the greedy word of `ρ + (val P' − val P)/β^{p+|P|}` is obtained by
replacing `P` by `P'`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ}

/-- The greedy word of length `n` of `r`. -/
def ccubeGreedy (β : ℝ) (n : ℕ) (r : ℝ) : List ℕ := (List.range n).map (dg β r)

/-- A guarded word `0^{g₀} M 0^{g₀}`, `M` legal. -/
def CCubeGuarded (β : ℝ) (P : List ℕ) : Prop :=
  ∃ M : List ℕ, Legal β M ∧ P = List.replicate (g0 β) 0 ++ M ++ List.replicate (g0 β) 0

theorem ccube_length_greedy (n : ℕ) (r : ℝ) : (ccubeGreedy β n r).length = n := by
  simp [ccubeGreedy]

theorem ccube_zeros_cap (hP : IsPisot β) {c : ℝ} (hc : c ∈ caps β) :
    LegalFrom β c (List.replicate (g0 β) 0) ∧ capAfter β c (List.replicate (g0 β) 0) = 1 := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hc0, hc1⟩ := caps_mem hc
  refine ⟨legalFrom_zeros (by linarith) hc0 _, ?_⟩
  rw [capAfter_zeros hβ.le hc0.le hc1]
  exact min_eq_left (g0_spec hP c hc)

/-- A guarded word is legal from every reachable cap and resets the cap to `1`. -/
theorem ccube_guarded_cap (hP : IsPisot β) {P : List ℕ} (hg : CCubeGuarded β P) {c : ℝ}
    (hc : c ∈ caps β) : LegalFrom β c P ∧ capAfter β c P = 1 := by
  obtain ⟨M, hM, rfl⟩ := hg
  obtain ⟨hz1, hz2⟩ := ccube_zeros_cap hP hc
  have hcM : capAfter β 1 M ∈ caps β := capAfter_mem_caps (one_mem_caps β) hM
  obtain ⟨hz3, hz4⟩ := ccube_zeros_cap hP hcM
  have e1 : capAfter β c (List.replicate (g0 β) 0 ++ M) = capAfter β 1 M := by
    rw [capAfter_append, hz2]
  refine ⟨?_, ?_⟩
  · rw [legalFrom_append, legalFrom_append, e1, hz2]
    exact ⟨⟨hz1, hM⟩, hz3⟩
  · rw [capAfter_append, e1, hz4]

theorem ccube_guarded_legal (hP : IsPisot β) {P : List ℕ} (hg : CCubeGuarded β P) : Legal β P :=
  (ccube_guarded_cap hP hg (one_mem_caps β)).1

theorem ccube_split_has {p : ℕ} {P w : List ℕ} (h : CCubeHas p P w) :
    w = w.take p ++ P ++ w.drop (p + P.length) := by
  unfold CCubeHas at h
  conv_lhs => rw [← List.take_append_drop p w, ← List.take_append_drop P.length (w.drop p)]
  rw [h, List.drop_drop, List.append_assoc]

/-- Paper: c:cube (the greedy shift for guarded windows). -/
theorem ccube_greedy_shift (hP : IsPisot β) {n p : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {P P' : List ℕ} (hg : CCubeGuarded β P) (hg' : CCubeGuarded β P') (hlen : P'.length = P.length)
    (hpn : p + P.length ≤ n) (hhas : CCubeHas p P (ccubeGreedy β n ρ)) :
    0 ≤ ρ + (hornerR β P' - hornerR β P) / β ^ (p + P.length) ∧
      ρ + (hornerR β P' - hornerR β P) / β ^ (p + P.length) < 1 ∧
      ccubeGreedy β n (ρ + (hornerR β P' - hornerR β P) / β ^ (p + P.length)) =
        ccubeRepl p P' (ccubeGreedy β n ρ) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set g := ccubeGreedy β n ρ with hgdef
  have hglen : g.length = n := ccube_length_greedy n ρ
  set A := g.take p
  set B := g.drop (p + P.length)
  have hsplit : g = A ++ P ++ B := ccube_split_has hhas
  have hAlen : A.length = p := List.length_take_of_le (by omega)
  have hBlen : B.length = n - (p + P.length) := by simp [B, hglen]
  have hleg : Legal β g := legalFrom_greedy hβ n ρ 1 hρ0 hρ1 le_rfl
  have hrem : hornerR β g + (betaMap β)^[n] ρ = β ^ n * ρ := pre_add_iterate hβ0.le hρ0 hρ1 n
  have hremcap : (betaMap β)^[n] ρ < capAfter β 1 g := ctorTor_greedy_lt_cap hβ n ρ 1 hρ0 hρ1 le_rfl
  have hT0 := (iterate_betaMap_mem (β := β) hρ0 hρ1 n).1
  rw [hsplit, Legal, legalFrom_append, legalFrom_append] at hleg
  have hcA : capAfter β 1 A ∈ caps β := capAfter_mem_caps (one_mem_caps β) hleg.1.1
  obtain ⟨hPl, hPc⟩ := ccube_guarded_cap hP hg hcA
  obtain ⟨hP'l, hP'c⟩ := ccube_guarded_cap hP hg' hcA
  set g' := A ++ P' ++ B with hg'def
  have hleg' : Legal β g' := by
    rw [Legal, legalFrom_append, legalFrom_append, capAfter_append, hP'c]
    have := hleg.2
    rw [capAfter_append, hPc] at this
    exact ⟨⟨hleg.1.1, hP'l⟩, this⟩
  have hcap' : capAfter β 1 g' = capAfter β 1 g := by
    rw [hsplit, hg'def, capAfter_append, capAfter_append, capAfter_append, capAfter_append, hPc,
      hP'c]
  have hg'len : g'.length = n := by
    simp only [hg'def, List.length_append, hAlen, hlen, hBlen]; omega
  have hval : hornerR β g' = hornerR β g + (hornerR β P' - hornerR β P) * β ^ B.length := by
    rw [hsplit, hg'def, hornerR_append', hornerR_append', hornerR_append', hornerR_append', hlen]
    ring
  set ρ' := ρ + (hornerR β P' - hornerR β P) / β ^ (p + P.length)
  have hpow : β ^ n = β ^ B.length * β ^ (p + P.length) := by
    rw [← pow_add, hBlen]; congr 1; omega
  have hkey : β ^ n * ρ' - hornerR β g' = (betaMap β)^[n] ρ := by
    have hne : β ^ (p + P.length) ≠ 0 := (pow_pos hβ0 _).ne'
    have h2 : β ^ n * ((hornerR β P' - hornerR β P) / β ^ (p + P.length)) =
        (hornerR β P' - hornerR β P) * β ^ B.length := by
      rw [hpow]; field_simp
    simp only [ρ']
    rw [mul_add, hval, h2]
    linarith [hrem]
  have hρ'0 : 0 ≤ ρ' := by
    have h1 : 0 ≤ β ^ n * ρ' := by
      have := hornerR_nonneg hβ0.le g'
      linarith
    exact nonneg_of_mul_nonneg_right (by linarith) (pow_pos hβ0 n)
  have hle := hornerR_add_capAfter_le hβ0.le g' 1 hleg'
  rw [hg'len, mul_one] at hle
  have hρ'1 : ρ' < 1 := by
    by_contra hge
    push Not at hge
    have : β ^ n ≤ β ^ n * ρ' := le_mul_of_one_le_right (pow_pos hβ0 n).le hge
    rw [hcap'] at hle
    linarith
  refine ⟨hρ'0, hρ'1, ?_⟩
  have hgr := greedy_of_legal hβ g' 1 ρ' hρ'0 le_rfl hleg' (by rw [hg'len, hkey]; exact hT0)
    (by rw [hg'len, hkey, hcap']; exact hremcap)
  have hrepl : ccubeRepl p P' g = g' := by
    unfold ccubeRepl
    rw [hlen]
  rw [hrepl]
  refine List.ext_get (by rw [ccube_length_greedy, hg'len]) fun k h1 h2 => ?_
  simp only [ccubeGreedy, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  exact hgr.1 k h2

end GelfondSarnak.PisotNumeration
