import GelfondSarnak.PisotNumeration.CCarryIdealOne

/-!
# Certificates and the locally constant digit increment (Paper, `c:carry-ideal`, proof)

"A certificate at `y` consists of finite `t, t+Δ`, a lower cut `a`, and `y = t + v`,
`0 < v < β^a`, with both finite supports above `a + g₀`. … set `R(y) = s_β(t+Δ) − s_β(t)`.
This is constant on an open interval. Certificates give the same answer on overlaps, because
moving the lower cut adds identical digits. Their union is dense … Every selected original pair
colour occurs."

* `ccarry_prefix`: the greedy word of a point is determined by the point (a coarser cut is a
  prefix; the block in between is a legal word of the prescribed length).
* `ccarry_cert_unique`: certificates agree on overlaps; `ccarryR_of_cert`.
* `ccarry_cert_of_pair`: every finite pair yields certificates just to its right.
* `ccarry_incrementFunction`: `CCarryIncrementFunction β Δ` for `Δ ∈ ℤ[1/β]_{>0}`.
* `ccarryR_ev`: `R ≡ ev(Δ) (mod D)` on the domain.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ}

/-- A legal word followed by `g₀` zeros ends at the cap `1`. -/
theorem ccarry_capAfter_sep (hP : IsPisot β) {l : List ℕ} (hl : Legal β l) :
    capAfter β 1 (l ++ List.replicate (g0 β) 0) = 1 := by
  have hc := capAfter_mem_caps (one_mem_caps β) hl
  obtain ⟨hc0, hc1⟩ := caps_mem hc
  rw [capAfter_append, capAfter_zeros hP.2.1.le hc0.le hc1]
  exact min_eq_left (g0_spec hP _ hc)

/-- The prefix lemma: if `Y ∈ val(W) + [0,1)` and `Y/β^n ∈ val(V) + [0,1)` for legal `W, V` ending
at the cap `1`, then `W = 0^* V M` for a legal block `M` of length `n`. -/
theorem ccarry_prefix (hβ : 1 < β) {W V : List ℕ} (hW : Legal β W) (hV : Legal β V)
    (hW1 : capAfter β 1 W = 1) (hV1 : capAfter β 1 V = 1) {Y : ℝ} (n : ℕ)
    (h1 : 0 ≤ Y - hornerR β W) (h2 : Y - hornerR β W < 1)
    (h3 : 0 ≤ Y / β ^ n - hornerR β V) (h4 : Y / β ^ n - hornerR β V < 1) :
    ∃ M : List ℕ, Legal β M ∧ M.length = n ∧
      hornerR β W = hornerR β V * β ^ n + hornerR β M ∧ W.sum = V.sum + M.sum := by
  have hβ0 : 0 < β := by linarith
  set L := W.length + V.length + n with hL
  set W' := List.replicate (L - W.length) 0 ++ W with hW'
  set V' := List.replicate (L - n - V.length) 0 ++ V with hV'
  have hW'len : W'.length = L := by simp only [hW', List.length_append, List.length_replicate]; omega
  have hV'len : V'.length = L - n := by
    simp only [hV', List.length_append, List.length_replicate]; omega
  have hW'l : Legal β W' := ccarry_legal_zeros_append hβ _ hW
  have hV'l : Legal β V' := ccarry_legal_zeros_append hβ _ hV
  have cW : capAfter β 1 W' = 1 := by
    rw [hW', capAfter_append, ccarry_capAfter_zeros_one hβ, hW1]
  have cV : capAfter β 1 V' = 1 := by
    rw [hV', capAfter_append, ccarry_capAfter_zeros_one hβ, hV1]
  have vW : hornerR β W' = hornerR β W := ccarry_hornerR_zeros_append _ _
  have vV : hornerR β V' = hornerR β V := ccarry_hornerR_zeros_append _ _
  set s := Y / β ^ L with hs
  have hpL : 0 < β ^ L := pow_pos hβ0 _
  have hpn : 0 < β ^ n := pow_pos hβ0 _
  have hsplit : β ^ L = β ^ (L - n) * β ^ n := by rw [← pow_add]; congr 1; omega
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hornerR_nonneg hβ0.le W]) hpL.le
  have e1 : β ^ W'.length * s - hornerR β W' = Y - hornerR β W := by
    rw [hW'len, vW, hs]; field_simp
  have e2 : β ^ V'.length * s - hornerR β V' = Y / β ^ n - hornerR β V := by
    rw [hV'len, vV, hs, hsplit]; field_simp
  obtain ⟨g1, -⟩ := greedy_of_legal hβ W' 1 s hs0 le_rfl hW'l (by rw [e1]; exact h1)
    (by rw [e1, cW]; exact h2)
  obtain ⟨g2, -⟩ := greedy_of_legal hβ V' 1 s hs0 le_rfl hV'l (by rw [e2]; exact h3)
    (by rw [e2, cV]; exact h4)
  have htake : W'.take (L - n) = V' := by
    refine List.ext_getElem (by rw [List.length_take, hW'len, hV'len]; omega) fun k hk hk' => ?_
    rw [List.getElem_take]
    have a1 := g1 k (by rw [hW'len]; omega)
    have a2 := g2 k hk'
    simp only [List.get_eq_getElem] at a1 a2
    rw [← a1, ← a2]
  set M := W'.drop (L - n) with hM
  have hsplitW : W' = V' ++ M := by rw [← htake, List.take_append_drop]
  have hMlen : M.length = n := by rw [hM, List.length_drop, hW'len]; omega
  have hMl : Legal β M := by
    have := hW'l
    rw [hsplitW] at this
    unfold Legal at this
    rw [legalFrom_append, cV] at this
    exact this.2
  refine ⟨M, hMl, hMlen, ?_, ?_⟩
  · rw [← vW, ← vV, hsplitW, hornerR_append', hMlen]
  · have := congrArg List.sum hsplitW
    simp only [hW', hV', List.sum_append, ccarry_sum_zeros, zero_add] at this
    exact this

/-- Certificates in normal form: the data of `CCarryCert` with the colour in digit sums. -/
theorem ccarry_cert_colour (hβ : 1 < β) {Δ : ℝ} {t : ℝ} {a : ℤ} {l l' : List ℕ}
    (hl : Legal β l) (hl' : Legal β l') (ht : t = hornerR β l * β ^ (a + (g0 β : ℤ)))
    (htΔ : t + Δ = hornerR β l' * β ^ (a + (g0 β : ℤ))) :
    ccarryIncr β Δ t = (l'.sum : ℤ) - l.sum := by
  unfold ccarryIncr
  rw [htΔ, ht, ccarryDigitSum_zpow hβ hl', ccarryDigitSum_zpow hβ hl]

/-- One direction of the overlap argument (`a₁ ≤ a₂`). -/
theorem ccarry_cert_unique_le (hP : IsPisot β) {Δ y : ℝ} {t₁ t₂ : ℝ} {a₁ a₂ : ℤ}
    {l₁ l₁' l₂ l₂' : List ℕ} (ha : a₁ ≤ a₂)
    (hl₁ : Legal β l₁) (hl₁' : Legal β l₁') (ht₁ : t₁ = hornerR β l₁ * β ^ (a₁ + (g0 β : ℤ)))
    (htΔ₁ : t₁ + Δ = hornerR β l₁' * β ^ (a₁ + (g0 β : ℤ))) (hy₁ : t₁ < y)
    (hy₁' : y < t₁ + β ^ a₁)
    (hl₂ : Legal β l₂) (hl₂' : Legal β l₂') (ht₂ : t₂ = hornerR β l₂ * β ^ (a₂ + (g0 β : ℤ)))
    (htΔ₂ : t₂ + Δ = hornerR β l₂' * β ^ (a₂ + (g0 β : ℤ))) (hy₂ : t₂ < y)
    (hy₂' : y < t₂ + β ^ a₂) :
    (l₁'.sum : ℤ) - l₁.sum = (l₂'.sum : ℤ) - l₂.sum := by
  have hβ := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a₂ = a₁ + n := ⟨(a₂ - a₁).toNat, by omega⟩
  set g := g0 β
  set Z := List.replicate g 0
  have hpa : 0 < β ^ a₁ := zpow_pos hβ0 _
  have hpn : 0 < β ^ n := pow_pos hβ0 _
  have hz2 : β ^ a₂ = β ^ a₁ * β ^ n := by rw [hn, zpow_add₀ hβ0.ne', zpow_natCast]
  have hzg : ∀ a : ℤ, β ^ (a + (g : ℤ)) = β ^ a * β ^ g := fun a => by
    rw [zpow_add₀ hβ0.ne', zpow_natCast]
  -- the four separated words
  have vW : ∀ l : List ℕ, hornerR β (l ++ Z) = hornerR β l * β ^ g := fun l =>
    ccarry_hornerR_append_zeros l g
  have key : ∀ (u : ℝ) (m₁ m₂ : List ℕ), Legal β m₁ → Legal β m₂ →
      u - hornerR β m₁ * β ^ (a₁ + (g : ℤ)) > 0 →
      u - hornerR β m₁ * β ^ (a₁ + (g : ℤ)) < β ^ a₁ →
      u - hornerR β m₂ * β ^ (a₂ + (g : ℤ)) > 0 →
      u - hornerR β m₂ * β ^ (a₂ + (g : ℤ)) < β ^ a₂ →
      ∃ M : List ℕ, Legal β M ∧ M.length = n ∧
        hornerR β (m₁ ++ Z) = hornerR β (m₂ ++ Z) * β ^ n + hornerR β M ∧
        m₁.sum = m₂.sum + M.sum := by
    intro u m₁ m₂ hm₁ hm₂ p1 p2 p3 p4
    have Y1 : u / β ^ a₁ - hornerR β (m₁ ++ Z) = (u - hornerR β m₁ * β ^ (a₁ + (g : ℤ))) /
        β ^ a₁ := by rw [vW, hzg]; field_simp
    have Y2 : u / β ^ a₁ / β ^ n - hornerR β (m₂ ++ Z) =
        (u - hornerR β m₂ * β ^ (a₂ + (g : ℤ))) / β ^ a₂ := by
      rw [vW, hzg, hz2]; field_simp
    obtain ⟨M, hM, hMl, hv, hs⟩ := ccarry_prefix hβ (ccarry_legal_append_zeros hβ hm₁ g)
      (ccarry_legal_append_zeros hβ hm₂ g) (ccarry_capAfter_sep hP hm₁) (ccarry_capAfter_sep hP hm₂)
      (Y := u / β ^ a₁) n
      (by rw [Y1]; exact (div_pos p1 hpa).le)
      (by rw [Y1, div_lt_one hpa]; exact p2)
      (by rw [Y2]; exact (div_pos p3 (zpow_pos hβ0 _)).le)
      (by rw [Y2, div_lt_one (zpow_pos hβ0 _)]; exact p4)
    refine ⟨M, hM, hMl, hv, ?_⟩
    simpa [Z, List.sum_append] using hs
  obtain ⟨M, hM, hMl, hv, hs⟩ := key y l₁ l₂ hl₁ hl₂ (by rw [← ht₁]; linarith)
    (by rw [← ht₁]; linarith) (by rw [← ht₂]; linarith) (by rw [← ht₂]; linarith)
  obtain ⟨M', hM', hMl', hv', hs'⟩ := key (y + Δ) l₁' l₂' hl₁' hl₂' (by rw [← htΔ₁]; linarith)
    (by rw [← htΔ₁]; linarith) (by rw [← htΔ₂]; linarith) (by rw [← htΔ₂]; linarith)
  -- the two blocks have the same value, hence are equal
  have hval : hornerR β M = hornerR β M' := by
    rw [vW, vW] at hv hv'
    have d1 : (hornerR β l₁' - hornerR β l₁) * β ^ (a₁ + (g : ℤ)) = Δ := by
      rw [sub_mul, ← htΔ₁, ← ht₁]; ring
    have d2 : (hornerR β l₂' - hornerR β l₂) * β ^ (a₂ + (g : ℤ)) = Δ := by
      rw [sub_mul, ← htΔ₂, ← ht₂]; ring
    rw [hzg, hz2] at d2
    rw [hzg] at d1
    have hpg : 0 < β ^ g := pow_pos hβ0 _
    have : (hornerR β M' - hornerR β M) * β ^ a₁ = 0 := by
      have e : hornerR β M' - hornerR β M =
          (hornerR β l₁' - hornerR β l₁) * β ^ g -
            (hornerR β l₂' - hornerR β l₂) * β ^ g * β ^ n := by
        linarith
      rw [e]
      nlinarith [d1, d2]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hpa.ne'
  have hMM : M = M' := ccarry_word_eq hβ hM hM' (by rw [hMl, hMl']) hval
  rw [hs, hs', hMM]
  push_cast
  ring

/-- Paper: c:carry-ideal (proof). Certificates give the same colour on overlaps. -/
theorem ccarry_cert_unique (hP : IsPisot β) {Δ y : ℝ} {r₁ r₂ : ℤ}
    (h₁ : CCarryCert β Δ y r₁) (h₂ : CCarryCert β Δ y r₂) : r₁ = r₂ := by
  have hβ := hP.2.1
  obtain ⟨t₁, a₁, l₁, l₁', hl₁, hl₁', ht₁, htΔ₁, hy₁, hy₁', rfl⟩ := h₁
  obtain ⟨t₂, a₂, l₂, l₂', hl₂, hl₂', ht₂, htΔ₂, hy₂, hy₂', rfl⟩ := h₂
  rw [ccarry_cert_colour hβ hl₁ hl₁' ht₁ htΔ₁, ccarry_cert_colour hβ hl₂ hl₂' ht₂ htΔ₂]
  rcases le_total a₁ a₂ with ha | ha
  · exact ccarry_cert_unique_le hP ha hl₁ hl₁' ht₁ htΔ₁ hy₁ hy₁' hl₂ hl₂' ht₂ htΔ₂ hy₂ hy₂'
  · exact (ccarry_cert_unique_le hP ha hl₂ hl₂' ht₂ htΔ₂ hy₂ hy₂' hl₁ hl₁' ht₁ htΔ₁ hy₁
      hy₁').symm

/-- Every certificate gives the value of `R`. -/
theorem ccarryR_of_cert (hP : IsPisot β) {Δ y : ℝ} {r : ℤ} (h : CCarryCert β Δ y r) :
    ccarryR β Δ y = r := by
  have hex : ∃ r, CCarryCert β Δ y r := ⟨r, h⟩
  unfold ccarryR
  split
  · rename_i h'
    exact ccarry_cert_unique hP h'.choose_spec h
  · exact absurd hex ‹_›

/-- A certificate is valid on its whole interval `(t, t + β^a)`. -/
theorem ccarry_cert_interval {Δ y : ℝ} {r : ℤ} (h : CCarryCert β Δ y r) :
    ∃ t u : ℝ, t < y ∧ y < u ∧ ∀ z, t < z → z < u → CCarryCert β Δ z r := by
  obtain ⟨t, a, l, l', hl, hl', ht, htΔ, hy, hy', hr⟩ := h
  exact ⟨t, t + β ^ a, hy, hy', fun z hz hz' => ⟨t, a, l, l', hl, hl', ht, htΔ, hz, hz', hr⟩⟩

theorem ccarry_exists_small_pow (hβ : 1 < β) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ e : ℕ, M ≤ e ∧ β ^ (-(e : ℤ)) < δ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / δ) hβ
  refine ⟨max M k, le_max_left _ _, ?_⟩
  have hpk : β ^ k ≤ β ^ (max M k) := pow_le_pow_right₀ hβ.le (le_max_right _ _)
  rw [zpow_neg, zpow_natCast]
  have hp : 0 < β ^ (max M k) := pow_pos (by linarith) _
  rw [inv_lt_comm₀ hp hδ, ← one_div]
  linarith

/-- Paper: c:carry-ideal (proof). A finite pair `t, t + Δ` gives certificates of colour
`s_β(t+Δ) − s_β(t)` at points arbitrarily close to the right of `t`. -/
theorem ccarry_cert_of_pair (hβ : 1 < β) {Δ t : ℝ} (ht : FinExp β t) (htΔ : FinExp β (t + Δ))
    {δ : ℝ} (hδ : 0 < δ) : ∃ y, t < y ∧ y < t + δ ∧ CCarryCert β Δ y (ccarryIncr β Δ t) := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨e₀, he₀⟩ := ccarry_finExp_refine hβ ht
  obtain ⟨e₁, he₁⟩ := ccarry_finExp_refine hβ htΔ
  obtain ⟨e, he, hsmall⟩ := ccarry_exists_small_pow hβ hδ (max e₀ e₁)
  obtain ⟨l, hl, hlt⟩ := he₀ e (le_trans (le_max_left _ _) he)
  obtain ⟨l', hl', hlt'⟩ := he₁ e (le_trans (le_max_right _ _) he)
  set a : ℤ := -(e : ℤ) - (g0 β : ℤ)
  have hag : a + (g0 β : ℤ) = -(e : ℤ) := by simp [a]
  have hpa : 0 < β ^ a := zpow_pos hβ0 _
  have hale : β ^ a ≤ β ^ (-(e : ℤ)) := zpow_le_zpow_right₀ hβ.le (by simp [a])
  refine ⟨t + β ^ a / 2, by linarith, by linarith, t, a, l, l', hl, hl', ?_, ?_, by linarith,
    by linarith, rfl⟩
  · rw [hag]; exact hlt
  · rw [hag]; exact hlt'

/-- `ℤ[1/β]` is dense: it meets every open interval. -/
theorem ccarry_zinv_dense (hβ : 1 < β) {a b : ℝ} (hab : a < b) :
    ∃ z ∈ ZInv β, a < z ∧ z < b := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b - a)) hβ
  have hpk : 0 < β ^ k := pow_pos hβ0 _
  set m : ℤ := ⌊a * β ^ k⌋ + 1
  refine ⟨(m : ℝ) * (β⁻¹) ^ k, Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
    (Subalgebra.pow_mem _ (inv_mem_zinv β) _), ?_, ?_⟩
  · rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hpk]
    have := Int.lt_floor_add_one (a * β ^ k)
    simp only [m]; push_cast; linarith
  · rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hpk]
    have h1 := Int.floor_le (a * β ^ k)
    have h2 : 1 < (b - a) * β ^ k := by
      rw [div_lt_iff₀ (by linarith)] at hk; linarith [mul_comm (b - a) (β ^ k)]
    simp only [m]; push_cast; nlinarith

/-- Paper: c:carry-ideal (proof). The union of certificates is dense in `(0, ∞)`. -/
theorem ccarry_dom_dense (hW : WeakFiniteness) (hP : IsPisot β) {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔz : Δ ∈ ZInv β) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ y ∈ ccarryDom β Δ, a < y ∧ y < b := by
  have hβ := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  obtain ⟨z, hz, haz, hzb⟩ := ccarry_zinv_dense hβ hab
  obtain ⟨t', ht'0, ht'ε, -, h⟩ := simultaneousFiniteness_of hW hP [z, z + Δ]
    (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨hz, by linarith⟩
      · exact ⟨Subalgebra.add_mem _ hz hΔz, by linarith⟩) (b - z) (by linarith)
  have ht : FinExp β (z + t') := h z (by simp)
  have htΔ : FinExp β (z + t' + Δ) := by
    have := h (z + Δ) (by simp)
    rwa [show z + Δ + t' = z + t' + Δ by ring] at this
  obtain ⟨y, hy1, hy2, hc⟩ := ccarry_cert_of_pair hβ ht htΔ (δ := b - (z + t')) (by linarith)
  exact ⟨y, ⟨_, hc⟩, by linarith, by linarith⟩

theorem ccarry_dom_pos (hβ : 1 < β) {Δ : ℝ} : ccarryDom β Δ ⊆ Set.Ioi 0 := by
  rintro y ⟨r, t, a, l, l', -, -, ht, -, hy, -, -⟩
  have : 0 ≤ t := by
    rw [ht]; exact mul_nonneg (hornerR_nonneg (by linarith) l) (zpow_pos (by linarith) _).le
  exact lt_of_le_of_lt this hy

/-- Paper: c:carry-ideal. `R` is a locally constant digit increment on an open dense domain. -/
theorem ccarry_incrementFunction (hW : WeakFiniteness) (hP : IsPisot β) {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔz : Δ ∈ ZInv β) : CCarryIncrementFunction β Δ := by
  have hβ := hP.2.1
  have hloc : ∀ y ∈ ccarryDom β Δ, ∀ᶠ z in nhds y,
      z ∈ ccarryDom β Δ ∧ ccarryR β Δ z = ccarryR β Δ y := by
    rintro y ⟨r, hr⟩
    obtain ⟨t, u, hty, hyu, hI⟩ := ccarry_cert_interval hr
    filter_upwards [Ioo_mem_nhds hty hyu] with z hz
    exact ⟨⟨r, hI z hz.1 hz.2⟩, by rw [ccarryR_of_cert hP (hI z hz.1 hz.2), ccarryR_of_cert hP hr]⟩
  refine ⟨?_, ccarry_dom_pos hβ, ?_, fun y r h => ccarryR_of_cert hP h, hloc, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hloc y hy] with z hz using hz.1
  · intro y hy
    rw [Set.mem_Ioi] at hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, hp, h1, h2⟩ := ccarry_dom_dense hW hP hΔ hΔz (le_max_left 0 (y - ε))
      (b := y + ε) (max_lt (by linarith) (by linarith))
    refine ⟨p, hp, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right 0 (y - ε)]
  · intro x hx ε hε
    obtain ⟨y, h1, h2, hc⟩ := ccarry_cert_of_pair hβ hx.2.1 hx.2.2 hε
    exact ⟨y, ⟨_, hc⟩, h1, h2, ccarryR_of_cert hP hc⟩

/-- On its domain, `R ≡ ev(Δ) (mod D)`. -/
theorem ccarryR_ev [Fact (IsIntegral ℤ β)] (hP : IsPisot β) {Δ y : ℝ} (hΔ : 0 < Δ)
    (hΔz : Δ ∈ ZInv β) (hy : y ∈ ccarryDom β Δ) :
    ((ccarryR β Δ y : ℤ) : ZMod (resonanceD β)) = calgEv β ⟨Δ, hΔz⟩ := by
  have hβ := hP.2.1
  obtain ⟨r, hr⟩ := hy
  rw [ccarryR_of_cert hP hr]
  obtain ⟨t, a, l, l', hl, hl', ht, htΔ, -, -, rfl⟩ := hr
  have p : CCarryPair β Δ t := ⟨hΔ, by rw [ht]; exact ccarry_finExp_zpow hβ hl _,
    by rw [htΔ]; exact ccarry_finExp_zpow hβ hl' _⟩
  exact ccarryIncr_ev hP p hΔz

end GelfondSarnak.PisotNumeration
