import GelfondSarnak.PisotNumeration.CCarryStatement
import GelfondSarnak.PisotNumeration.CAlgResidue

/-!
# Legal words, the digit sum `s_β` of a finite expansion, and evaluation at `β = 1`

Auxiliary lemmas for `c:carry-ideal` (Paper, Appendix C, `c:finite-changes`).

* `ccarry_word_eq`: two legal words of the same length and value are equal (greedy uniqueness,
  from `greedy_of_legal`).
* `ccarryDigitSum_eq`: `s_β(x) = ∑ l` for *every* legal `l` with `x = val(l)/β^e`; the zpow form
  `ccarryDigitSum_zpow`.
* `ccarryDigitSum_ev`: `s_β(x) ≡ ev(x) (mod D)` (evaluation `β ↦ 1`, `calgEv`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ}

theorem ccarry_capAfter_zeros_one (hβ : 1 < β) (p : ℕ) :
    capAfter β 1 (List.replicate p 0) = 1 := by
  rw [capAfter_zeros hβ.le zero_le_one le_rfl, mul_one, min_eq_left (one_le_pow₀ hβ.le)]

theorem ccarry_legal_zeros_append (hβ : 1 < β) (p : ℕ) {l : List ℕ} (hl : Legal β l) :
    Legal β (List.replicate p 0 ++ l) := by
  unfold Legal
  rw [legalFrom_append, ccarry_capAfter_zeros_one hβ]
  exact ⟨legalFrom_zeros (by linarith) one_pos p, hl⟩

theorem ccarry_legal_append_zeros (hβ : 1 < β) {l : List ℕ} (hl : Legal β l) (n : ℕ) :
    Legal β (l ++ List.replicate n 0) := by
  unfold Legal
  rw [legalFrom_append]
  exact ⟨hl, legalFrom_zeros (by linarith) (capAfter_mem l 1 one_pos le_rfl hl).1 n⟩

theorem ccarry_hornerR_zeros_append (p : ℕ) (l : List ℕ) :
    hornerR β (List.replicate p 0 ++ l) = hornerR β l := by
  rw [hornerR_append', hornerR_replicate_zero, zero_mul, zero_add]

theorem ccarry_hornerR_append_zeros (l : List ℕ) (n : ℕ) :
    hornerR β (l ++ List.replicate n 0) = hornerR β l * β ^ n := by
  rw [hornerR_append', hornerR_replicate_zero, add_zero, List.length_replicate]

theorem ccarry_sum_zeros (n : ℕ) : (List.replicate n (0 : ℕ)).sum = 0 := by
  simp

/-- Greedy uniqueness: two legal words of the same length and the same value are equal. -/
theorem ccarry_word_eq (hβ : 1 < β) {w w' : List ℕ} (hw : Legal β w) (hw' : Legal β w')
    (hlen : w.length = w'.length) (hval : hornerR β w = hornerR β w') : w = w' := by
  have hβ0 : 0 < β := by linarith
  set s := hornerR β w / β ^ w.length with hs
  have hp : 0 < β ^ w.length := pow_pos hβ0 _
  have hs0 : 0 ≤ s := div_nonneg (hornerR_nonneg hβ0.le w) hp.le
  have e1 : β ^ w.length * s - hornerR β w = 0 := by rw [hs]; field_simp; ring
  have e2 : β ^ w'.length * s - hornerR β w' = 0 := by rw [← hlen, ← hval, e1]
  obtain ⟨h1, -⟩ := greedy_of_legal hβ w 1 s hs0 le_rfl hw (by rw [e1])
    (by rw [e1]; exact (capAfter_mem w 1 one_pos le_rfl hw).1)
  obtain ⟨h2, -⟩ := greedy_of_legal hβ w' 1 s hs0 le_rfl hw' (by rw [e2])
    (by rw [e2]; exact (capAfter_mem w' 1 one_pos le_rfl hw').1)
  refine List.ext_get hlen fun k hk hk' => ?_
  rw [← h1 k hk, ← h2 k hk']

/-- Two legal representations of the same finite expansion have the same digit sum. -/
theorem ccarry_sum_eq_of_val (hβ : 1 < β) {l l' : List ℕ} {e e' : ℕ} (hl : Legal β l)
    (hl' : Legal β l') (h : hornerR β l / β ^ e = hornerR β l' / β ^ e') : l.sum = l'.sum := by
  have hβ0 : 0 < β := by linarith
  set m := l ++ List.replicate e' 0
  set m' := l' ++ List.replicate e 0
  have hm : hornerR β m = hornerR β m' := by
    simp only [m, m', ccarry_hornerR_append_zeros]
    have h1 : 0 < β ^ e := pow_pos hβ0 _
    have h2 : 0 < β ^ e' := pow_pos hβ0 _
    rw [div_eq_div_iff h1.ne' h2.ne'] at h
    linarith
  set w := List.replicate m'.length 0 ++ m
  set w' := List.replicate m.length 0 ++ m'
  have hw : w = w' :=
    ccarry_word_eq hβ (ccarry_legal_zeros_append hβ _ (ccarry_legal_append_zeros hβ hl _))
      (ccarry_legal_zeros_append hβ _ (ccarry_legal_append_zeros hβ hl' _))
      (by simp only [w, w', List.length_append, List.length_replicate]; ring)
      (by simp only [w, w', ccarry_hornerR_zeros_append, hm])
  have := congrArg List.sum hw
  simpa [w, w', m, m'] using this

/-- `s_β(x) = ∑ l` for every legal `l` with `x = val(l)/β^e`. -/
theorem ccarryDigitSum_eq (hβ : 1 < β) {x : ℝ} {l : List ℕ} {e : ℕ} (hl : Legal β l)
    (h : x = hornerR β l / β ^ e) : ccarryDigitSum β x = l.sum := by
  have hx : FinExp β x := ⟨l, e, hl, h⟩
  unfold ccarryDigitSum
  split
  · rename_i hx'
    obtain ⟨e₁, hl₁, h₁⟩ := Classical.choose_spec hx'
    exact ccarry_sum_eq_of_val hβ hl₁ hl (h₁.symm.trans h)
  · exact absurd hx ‹_›

/-- The zpow form `x = val(l) β^n`, `n ∈ ℤ`, of a finite expansion. -/
theorem ccarry_zpow_repr (hβ : 1 < β) {l : List ℕ} (hl : Legal β l) (n : ℤ) :
    ∃ (l' : List ℕ) (e : ℕ), Legal β l' ∧ l'.sum = l.sum ∧
      hornerR β l * β ^ n = hornerR β l' / β ^ e := by
  have hβ0 : 0 < β := by linarith
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · refine ⟨l ++ List.replicate k 0, 0, ccarry_legal_append_zeros hβ hl k, by simp, ?_⟩
    rw [ccarry_hornerR_append_zeros, zpow_natCast, pow_zero, div_one]
  · refine ⟨l, k, hl, rfl, ?_⟩
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem ccarry_finExp_zpow (hβ : 1 < β) {l : List ℕ} (hl : Legal β l) (n : ℤ) :
    FinExp β (hornerR β l * β ^ n) := by
  obtain ⟨l', e, hl', -, h⟩ := ccarry_zpow_repr hβ hl n
  exact ⟨l', e, hl', h⟩

theorem ccarryDigitSum_zpow (hβ : 1 < β) {l : List ℕ} (hl : Legal β l) (n : ℤ) :
    ccarryDigitSum β (hornerR β l * β ^ n) = l.sum := by
  obtain ⟨l', e, hl', hs, h⟩ := ccarry_zpow_repr hβ hl n
  rw [ccarryDigitSum_eq hβ hl' h, hs]

/-- A finite expansion has legal representations `x = val(l) β^{−e}` for all large `e`. -/
theorem ccarry_finExp_refine (hβ : 1 < β) {x : ℝ} (hx : FinExp β x) :
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ l : List ℕ, Legal β l ∧ x = hornerR β l * β ^ (-(e : ℤ)) := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨l, e₀, hl, rfl⟩ := hx
  refine ⟨e₀, fun e he => ⟨l ++ List.replicate (e - e₀) 0, ccarry_legal_append_zeros hβ hl _, ?_⟩⟩
  rw [ccarry_hornerR_append_zeros, zpow_neg, zpow_natCast]
  have : β ^ e = β ^ e₀ * β ^ (e - e₀) := by rw [← pow_add, Nat.add_sub_cancel' he]
  rw [this]
  field_simp

theorem ccarryDigitSum_zero (hβ : 1 < β) : ccarryDigitSum β 0 = 0 := by
  rw [ccarryDigitSum_eq (l := []) (e := 0) hβ trivial (by simp [hornerR])]
  rfl

theorem ccarry_legal_one (hβ : 1 < β) : Legal β [1] :=
  ⟨by simpa using hβ, trivial⟩

theorem ccarry_finExp_zpow_one (hβ : 1 < β) (j : ℤ) : FinExp β (β ^ j) := by
  have := ccarry_finExp_zpow hβ (ccarry_legal_one hβ) j
  simpa [hornerR] using this

theorem ccarryDigitSum_zpow_one (hβ : 1 < β) (j : ℤ) : ccarryDigitSum β (β ^ j) = 1 := by
  have := ccarryDigitSum_zpow hβ (ccarry_legal_one hβ) j
  simpa [hornerR] using this

/-- `s_β(x) ≡ ev(x) (mod D)`: every finite expansion evaluates to its digit sum. -/
theorem ccarryDigitSum_ev [Fact (IsIntegral ℤ β)] (hβ : 1 < β) {x : ℝ} (hx : FinExp β x)
    (hxz : x ∈ ZInv β) :
    ((ccarryDigitSum β x : ℕ) : ZMod (resonanceD β)) = calgEv β ⟨x, hxz⟩ := by
  obtain ⟨l, e, hl, h⟩ := hx
  rw [ccarryDigitSum_eq hβ hl h, calgEv_finExp_repr (by linarith) hxz l e h]

end GelfondSarnak.PisotNumeration
