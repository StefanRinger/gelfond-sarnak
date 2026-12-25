import GelfondSarnak.PisotNumeration.CRankObj
import GelfondSarnak.Pisot.CodeFormula
import GelfondSarnak.Pisot.FrameXi

/-!
# The rank displacement (eq. `c:rank-displacement`)

Paper, Appendix `pisot.tex`, proof of Lemma `c:rank-reading`: "Put `Y(t) = ∑_i d_i(t)β^i`.
Equation (c:rank-value) and (c:rank-trace) give `|Y(t) − t/c| ≤ C`. The initial defects and copy
number are bounded, and the remaining stable contribution is at most
`⌊β⌋ ∑_{σ≠1} |c^σ|/(1 − |β_σ|)`." And: "For `l ≥ i₀`, the high contribution to the rank is
`Tr(cβ^l Y_l)`."

* `crank_HR_trace`: for `l ≥ i₀` the rank contribution of a high word is `Tr(cβ^l Y)`;
* `crank_HR_near`: it differs from `cβ^lY` by at most `crankE β c l`, a bound that tends to `0`
  (`crank_E_tendsto`);
* `crank_disp`: `|u − c·Y| ≤ C_d` for the object of rank `u` from any reachable cap.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Topology

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {m : ℝ → ℕ}

omit [Fact (IsIntegral ℤ β)] in
theorem crank_hornerK_cons (d : ℕ) (l : List ℕ) :
    hornerK β (d :: l) = (d : Fld β) * gen β ^ l.length + hornerK β l := by
  apply Subtype.val_injective
  rw [coe_hornerK, hornerR_cons]
  push_cast
  rw [coe_hornerK, coe_gen]

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:rank-reading (proof). For `l ≥ i₀` the rank contribution of a high word above
`l` places is `Tr(cβ^l Y)`, `Y` the value of the word. -/
theorem crank_HR_trace (c : Fld β) {i₀ : ℕ}
    (htr : ∀ i, i₀ ≤ i → (crankG β m i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    {l : ℕ} (hl : i₀ ≤ l) : ∀ w : List ℕ,
    (crankHR β m w l : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ l * hornerK β w) : ℚ) : ℝ)
  | [] => by simp [crankHR, hornerK]
  | j :: w => by
    rw [crankHR, crank_hornerK_cons]
    push_cast
    rw [crank_HR_trace c htr hl w, htr _ (by omega)]
    have e : c * gen β ^ l * ((j : Fld β) * gen β ^ w.length + hornerK β w) =
        j • (c * gen β ^ (w.length + l)) + c * gen β ^ l * hornerK β w := by
      rw [nsmul_eq_mul, pow_add]; ring
    rw [e, map_add, map_nsmul, nsmul_eq_mul]
    push_cast
    ring

open Classical in
/-- The stable-trace bound `∑_{σ≠1} |σ(c)||σ(β)|^l ⌊β⌋/(1 − |σ(β)|)`. -/
def crankE (β : ℝ) [Fact (IsIntegral ℤ β)] (c : Fld β) (l : ℕ) : ℝ :=
  ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
    ‖ψ c‖ * ‖ψ (gen β)‖ ^ l * (⌊β⌋₊ * (1 - ‖ψ (gen β)‖)⁻¹)

theorem crank_E_nonneg (hP : IsPisot β) (c : Fld β) (l : ℕ) : 0 ≤ crankE β c l := by
  classical
  unfold crankE
  refine Finset.sum_nonneg fun ψ hψ => ?_
  have := norm_emb_gen_lt_one hP ψ (Finset.ne_of_mem_erase hψ)
  have : 0 < 1 - ‖ψ (gen β)‖ := by linarith
  positivity

theorem crank_E_anti (hP : IsPisot β) (c : Fld β) {l l' : ℕ} (h : l ≤ l') :
    crankE β c l' ≤ crankE β c l := by
  classical
  unfold crankE
  refine Finset.sum_le_sum fun ψ hψ => ?_
  have h1 := norm_emb_gen_lt_one hP ψ (Finset.ne_of_mem_erase hψ)
  have : 0 < 1 - ‖ψ (gen β)‖ := by linarith
  have h2 : ‖ψ (gen β)‖ ^ l' ≤ ‖ψ (gen β)‖ ^ l := pow_le_pow_of_le_one (norm_nonneg _) h1.le h
  have : 0 ≤ ‖ψ c‖ * (⌊β⌋₊ * (1 - ‖ψ (gen β)‖)⁻¹) := by positivity
  nlinarith

theorem crank_E_tendsto (hP : IsPisot β) (c : Fld β) :
    Tendsto (fun l => crankE β c l) atTop (𝓝 0) := by
  classical
  unfold crankE
  rw [show (0 : ℝ) = ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun ψ hψ => ?_
  have h1 := norm_emb_gen_lt_one hP ψ (Finset.ne_of_mem_erase hψ)
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (ψ (gen β))) h1
  have h2 := (this.const_mul ‖ψ c‖).mul_const (⌊β⌋₊ * (1 - ‖ψ (gen β)‖)⁻¹)
  simpa using h2

open Classical in
/-- The trace of `x ∈ ℚ(β)` differs from `x` by at most the sum of the other conjugates. -/
theorem crank_trace_sub_le (x : Fld β) :
    |((Algebra.trace ℚ (Fld β) x : ℚ) : ℝ) - (x : ℝ)| ≤
      ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), ‖ψ x‖ := by
  have h := congrArg Complex.re (trace_eq_real_add x)
  rw [Complex.add_re, Complex.ofReal_re, Complex.ratCast_re] at h
  have h' : ((Algebra.trace ℚ (Fld β) x : ℚ) : ℝ) =
      (x : ℝ) + (∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), ψ x).re := by
    rw [← h]
  rw [h', add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)

/-- Paper: c:rank-displacement, stable part: `|Tr(cβ^l Y) − cβ^l Y| ≤ crankE l` for a word with
digits `≤ ⌊β⌋`. -/
theorem crank_trace_word_near (hP : IsPisot β) (c : Fld β) (l : ℕ) {w : List ℕ}
    (hw : ∀ d ∈ w, d ≤ ⌊β⌋₊) :
    |((Algebra.trace ℚ (Fld β) (c * gen β ^ l * hornerK β w) : ℚ) : ℝ) -
        (c : ℝ) * β ^ l * hornerR β w| ≤ crankE β c l := by
  classical
  have h := crank_trace_sub_le (c * gen β ^ l * hornerK β w)
  have e : ((c * gen β ^ l * hornerK β w : Fld β) : ℝ) = (c : ℝ) * β ^ l * hornerR β w := by
    push_cast; rw [coe_gen, coe_hornerK]
  rw [e] at h
  refine h.trans (Finset.sum_le_sum fun ψ hψ => ?_)
  have hψ' := Finset.ne_of_mem_erase hψ
  rw [map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow]
  have := norm_emb_hornerK_le hP ψ hψ' hw
  gcongr

theorem crank_HR_near (hP : IsPisot β) (c : Fld β) {i₀ : ℕ}
    (htr : ∀ i, i₀ ≤ i → (crankG β m i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    {l : ℕ} (hl : i₀ ≤ l) {w : List ℕ} (hw : ∀ d ∈ w, d ≤ ⌊β⌋₊) :
    |(crankHR β m w l : ℝ) - (c : ℝ) * β ^ l * hornerR β w| ≤ crankE β c l := by
  rw [crank_HR_trace c htr hl w]
  exact crank_trace_word_near hP c l hw

/-- `G_l ≥ cβ^l − crankE l` for `l ≥ i₀`. -/
theorem crank_G_lower (hP : IsPisot β) (c : Fld β) {i₀ : ℕ}
    (htr : ∀ i, i₀ ≤ i → (crankG β m i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    {l : ℕ} (hl : i₀ ≤ l) : (c : ℝ) * β ^ l - crankE β c l ≤ crankG β m l := by
  have hb : 1 ≤ ⌊β⌋₊ := Nat.le_floor (by simpa using hP.2.1.le)
  have := crank_HR_near hP c htr hl (w := [1]) (by simpa using hb)
  simp only [crankHR, List.length_nil, zero_add, one_mul, add_zero] at this
  have e : hornerR β [1] = 1 := by simp [hornerR]
  rw [e, mul_one] at this
  have := (abs_le.1 this).1
  linarith

omit [Fact (IsIntegral ℤ β)] in
/-- The digits of a word legal from a cap `≤ 1` are `≤ ⌊β⌋`. -/
theorem crank_digits_le (hβ : 1 < β) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {w : List ℕ}
    (hw : LegalFrom β a w) : ∀ d ∈ w, d ≤ ⌊β⌋₊ := fun d hd =>
  Nat.le_floor (legalFrom_digit_lt (by linarith) w a ha0 ha1 hw d hd).le

omit [Fact (IsIntegral ℤ β)] in
/-- `crankRankW w ≤ ⌊β⌋ ∑_{k < |w|} G_k` for digits `≤ ⌊β⌋`. -/
theorem crank_rankW_le : ∀ w : List ℕ, (∀ d ∈ w, d ≤ ⌊β⌋₊) →
    crankRankW β m w ≤ ⌊β⌋₊ * ∑ k ∈ Finset.range w.length, crankG β m k
  | [], _ => by simp [crankRankW]
  | j :: w, hw => by
    have ih := crank_rankW_le w fun d hd => hw d (List.mem_cons_of_mem _ hd)
    have hj := hw j List.mem_cons_self
    rw [crankRankW, List.length_cons, Finset.sum_range_succ, mul_add]
    have := Nat.mul_le_mul_right (crankG β m w.length) hj
    omega

/-- Paper: c:rank-displacement. There is `C_d` with `|u − c·Y| ≤ C_d` for the object of rank `u`
(word value `Y`) of any length from any reachable cap. -/
theorem crank_disp (hP : IsPisot β) (c : Fld β) {i₀ : ℕ}
    (htr : ∀ i, i₀ ≤ i → (crankG β m i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ)) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ a ∈ caps β, ∀ (i u : ℕ) (o : CRankObj),
      (crankObjs β m a i)[u]? = some o → |(u : ℝ) - (c : ℝ) * hornerR β o.1| ≤ Cd := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℕ, ∀ a ∈ caps β, m a ≤ Mx := by
    refine ⟨∑ a ∈ (caps_finite hP).toFinset, m a, fun a ha => ?_⟩
    exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
      ((caps_finite hP).mem_toFinset.2 ha)
  set K₁ : ℝ := Mx + ⌊β⌋₊ * ∑ k ∈ Finset.range i₀, (crankG β m k : ℝ) with hK₁
  have hc0 : (0 : ℝ) ≤ |(c : ℝ)| := abs_nonneg _
  refine ⟨crankE β c 0 + K₁ + |(c : ℝ)| * β ^ i₀, by
    have := crank_E_nonneg hP c 0; positivity, ?_⟩
  -- the low part: an object of length `≤ i₀`
  have hlow : ∀ a ∈ caps β, ∀ (i u : ℕ) (o : CRankObj), i ≤ i₀ →
      (crankObjs β m a i)[u]? = some o → (u : ℝ) ≤ K₁ ∧ 0 ≤ hornerR β o.1 ∧
        hornerR β o.1 ≤ β ^ i₀ := by
    intro a ha i u o hi ho
    obtain ⟨hlen, hleg, hcap, hcopy⟩ := crank_mem i a o (List.mem_of_getElem? ho)
    have ha' := caps_mem ha
    have hcapm : o.2.1 ∈ caps β := by rw [hcap]; exact capAfter_mem_caps ha hleg
    have hd := crank_digits_le hβ ha'.1 ha'.2 hleg
    have hr := crank_rank i a u o ho
    have hrw := crank_rankW_le (m := m) o.1 hd
    rw [hlen] at hrw
    have hsum : ∑ k ∈ Finset.range i, crankG β m k ≤ ∑ k ∈ Finset.range i₀, crankG β m k :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hi)
    have hu : u ≤ Mx + ⌊β⌋₊ * ∑ k ∈ Finset.range i₀, crankG β m k := by
      have := hMx _ hcapm
      have := Nat.mul_le_mul_left ⌊β⌋₊ hsum
      omega
    refine ⟨by rw [hK₁]; exact_mod_cast hu, hornerR_nonneg hβ0.le _, ?_⟩
    have hcyl := hornerR_add_capAfter_le hβ0.le o.1 a hleg
    have hC := capAfter_mem o.1 a ha'.1 ha'.2 hleg
    rw [hlen] at hcyl
    have : β ^ i * a ≤ β ^ i₀ := by
      calc β ^ i * a ≤ β ^ i * 1 := mul_le_mul_of_nonneg_left ha'.2 (by positivity)
        _ ≤ β ^ i₀ := by rw [mul_one]; exact pow_le_pow_right₀ hβ.le hi
    linarith [hC.1]
  intro a ha i u o ho
  have hE0 := crank_E_nonneg hP c 0
  rcases le_or_gt i i₀ with hi | hi
  · obtain ⟨h1, h2, h3⟩ := hlow a ha i u o hi ho
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    rw [abs_le]
    have hb1 : (c : ℝ) * hornerR β o.1 ≤ |(c : ℝ)| * β ^ i₀ := by
      calc (c : ℝ) * hornerR β o.1 ≤ |(c : ℝ)| * hornerR β o.1 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc0
    have hb2 : -(|(c : ℝ)| * β ^ i₀) ≤ (c : ℝ) * hornerR β o.1 := by
      have : -|(c : ℝ)| * hornerR β o.1 ≤ (c : ℝ) * hornerR β o.1 :=
        mul_le_mul_of_nonneg_right (neg_abs_le _) h2
      nlinarith [mul_le_mul_of_nonneg_left h3 hc0]
    constructor <;> linarith
  · -- split off the high word above `i₀`
    obtain ⟨n, rfl⟩ : ∃ n, i = n + i₀ := ⟨i - i₀, by omega⟩
    obtain ⟨u', hu', hsplit⟩ := crank_split n i₀ a u o ho
    obtain ⟨hlen, hleg, -, -⟩ := crank_mem _ a o (List.mem_of_getElem? ho)
    have ha' := caps_mem ha
    have hleg' : LegalFrom β a (o.1.take n ++ o.1.drop n) := by rw [List.take_append_drop]; exact hleg
    rw [legalFrom_append] at hleg'
    have hcap' : capAfter β a (o.1.take n) ∈ caps β := capAfter_mem_caps ha hleg'.1
    obtain ⟨h1, h2, h3⟩ := hlow _ hcap' i₀ u' _ le_rfl hu'
    have hd := crank_digits_le hβ ha'.1 ha'.2 hleg'.1
    have hnear := crank_HR_near hP c htr le_rfl hd
    have hY : hornerR β o.1 = hornerR β (o.1.take n) * β ^ i₀ + hornerR β (o.1.drop n) := by
      conv_lhs => rw [← List.take_append_drop n o.1]
      rw [hornerR_append']
      congr 2
      simp [List.length_drop, hlen]
    simp only at h2 h3
    have hE := crank_E_anti hP c (Nat.zero_le i₀)
    rw [hsplit, hY]
    push_cast
    rw [abs_le] at hnear ⊢
    have hu0 : (0 : ℝ) ≤ u' := Nat.cast_nonneg u'
    have hb1 : (c : ℝ) * hornerR β (o.1.drop n) ≤ |(c : ℝ)| * β ^ i₀ := by
      calc (c : ℝ) * hornerR β (o.1.drop n) ≤ |(c : ℝ)| * hornerR β (o.1.drop n) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc0
    have hb2 : -(|(c : ℝ)| * β ^ i₀) ≤ (c : ℝ) * hornerR β (o.1.drop n) := by
      have : -|(c : ℝ)| * hornerR β (o.1.drop n) ≤ (c : ℝ) * hornerR β (o.1.drop n) :=
        mul_le_mul_of_nonneg_right (neg_abs_le _) h2
      nlinarith [mul_le_mul_of_nonneg_left h3 hc0]
    constructor <;> nlinarith

end GelfondSarnak.PisotNumeration
