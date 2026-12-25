import GelfondSarnak.PisotNumeration.CTermMarkC6

/-!
# The upper image is constant on `O(H)` intervals

Paper, Lemma `c:marker-failure` (3).  On `X ≤ n < 2X` the high words (places `≥ q`,
`β^q ≍ X^s/H`) of the monotone inputs `(P(n) + b)/c` change at most `O(H)` times (cylinders
are intervals with left endpoints `c_min β^{−J}` apart, and the inputs vary by `O(X^s)`).
Outside the low failures (part 1) and the inputs without an upper reset above `q`
(`cterm_high_reset`), the terminal image only depends on the high word (`cterm_image_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cterm_pow_of_rpow (hβ : 1 < β) {w : ℕ} {X : ℝ} (hX : 1 ≤ X) (N : ℕ) (hN : 0 < N)
    (h : β ^ w ≤ X ^ ((1 : ℝ) / (N : ℝ))) : (β ^ w) ^ N ≤ X := by
  have hH0 : 0 ≤ β ^ w := by positivity
  have := pow_le_pow_left₀ hH0 h N
  rwa [← Real.rpow_natCast (X ^ ((1 : ℝ) / (N : ℝ))), ← Real.rpow_mul (by linarith),
    one_div_mul_cancel (by exact_mod_cast hN.ne'), Real.rpow_one] at this

theorem cterm_Ico_sub {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : n ∈ Ico ⌈X⌉₊ ⌈2 * X⌉₊) :
    n ∈ Icc 1 ⌊2 * X⌋₊ := by
  rw [mem_Ico] at hn
  rw [mem_Icc]
  constructor
  · have : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    omega
  · apply Nat.le_floor
    have := (Nat.lt_ceil).1 hn.2
    exact this.le

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

open Classical in
/-- Paper: c:marker-failure (3). On `X ≤ n < 2X` the terminal image `U` (for any common
terminal cut `W₁` above all inputs) is constant on `O(H)` intervals, apart from
`O(XH^{−c₁} + H)` inputs. -/
theorem cterm_part_c (hW : WeakFiniteness) (hP : IsPisot β) {P : Polynomial ℚ}
    (hPI : IntegerValued P) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {c : ℝ}
    (hc : 0 < c) (Fr : PisotFrame (lowFirst M) β) (B : CTermBox β) (hB : 0 < B.ε) {D : ℕ}
    (hD : 0 < D) :
    ∃ c1 C : ℝ, 0 < c1 ∧ 0 < C ∧ ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w →
      ∀ X : ℝ, 1 ≤ X → β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) →
      ∀ (b W₁ : ℕ), (∀ n ∈ Ico ⌈X⌉₊ ⌈2 * X⌉₊,
          topPlace β (((intEval P n + b : ℤ) : ℝ) / c) ≤ W₁) →
        ∃ (m : ℕ) (a : ℕ → ℕ) (E : Finset ℕ), (m : ℝ) ≤ C * β ^ w ∧ Monotone a ∧
          a 0 ≤ ⌈X⌉₊ ∧ ⌈2 * X⌉₊ ≤ a m ∧
          ((E.card : ℕ) : ℝ) ≤ C * (X * (β ^ w) ^ (-c1) + β ^ w) ∧
          ∀ i < m, ∀ n ∈ Ico (a i) (a (i + 1)), ∀ n' ∈ Ico (a i) (a (i + 1)),
            n ∈ Ico ⌈X⌉₊ ⌈2 * X⌉₊ → n' ∈ Ico ⌈X⌉₊ ⌈2 * X⌉₊ → n ∉ E → n' ∉ E →
              cTermImage Fr P.natDegree w W₁ (((intEval P n + b : ℤ) : ℝ) / c) =
                cTermImage Fr P.natDegree w W₁ (((intEval P n' + b : ℤ) : ℝ) / c) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨c0a, Ca, hc0a, -, hCa, w0a, hA⟩ := cterm_part_a hW hP hPI hdeg hlc hc Fr B hB hD
  obtain ⟨c1h, Chh, w1h, hc1h, -, hChh, hHr⟩ := cterm_high_reset hW hP hPI hdeg hlc hc Fr
  obtain ⟨x1, k0, k3, hx1, hk0, hk3, hPb, hmono⟩ := cterm_PR_mono P hdeg hlc
  obtain ⟨cmin, hcmin0, hcmin⟩ := exists_cmin hP
  obtain ⟨Nx, hNx⟩ := pow_unbounded_of_one_lt (x1 + β * c / k0) hβ
  set s := P.natDegree with hs
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℝ, Cm = (k3 * 3 ^ s / c + 1) / cmin + 1 := ⟨_, rfl⟩
  have hCm0 : 0 < Cm := by rw [hCm]; positivity
  refine ⟨min c0a c1h, Ca + Chh + Cm, lt_min hc0a hc1h, by positivity,
    max (max w0a w1h) (max Nx 1), fun w hw X hX1 hXH b W₁ htopW => ?_⟩
  have hw0a : w0a ≤ w := le_trans (le_max_left _ _) (le_of_max_le_left hw)
  have hw1h : w1h ≤ w := le_trans (le_max_right _ _) (le_of_max_le_left hw)
  have hwNx : Nx ≤ w := le_trans (le_max_left _ _) (le_of_max_le_right hw)
  have hw1 : 1 ≤ w := le_trans (le_max_right _ _) (le_of_max_le_right hw)
  set A := cTermA3 β s with hAdef
  obtain ⟨H, hHdef⟩ : ∃ H, H = β ^ w := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hHdef]; exact one_le_pow₀ hβ.le
  have hH0 : 0 < H := by linarith
  have hHβ : β ≤ H := by rw [hHdef]; exact le_self_pow₀ hβ.le (by omega)
  have hHx : x1 + β * c / k0 < H := by
    rw [hHdef]; exact hNx.trans_le (pow_le_pow_right₀ hβ.le hwNx)
  -- `H^{100(A₃+1)} ≤ X`
  have hN : (0 : ℕ) < 100 * (A + 1) := by positivity
  have hXH' : β ^ w ≤ X ^ ((1 : ℝ) / ((100 * (A + 1) : ℕ) : ℝ)) := by
    convert hXH using 3; push_cast; ring
  have hHpow : H ^ (100 * (A + 1)) ≤ X := by
    rw [hHdef]; exact cterm_pow_of_rpow hβ hX1 _ hN hXH'
  have hH2 : H ^ 2 ≤ X :=
    (pow_le_pow_right₀ hH1 (by have := cterm_one_le_A3 (β := β) s; omega)).trans hHpow
  have hHX : H ≤ X := (le_self_pow₀ hH1 (by norm_num)).trans hH2
  have hX0 : 0 < X := by linarith
  have hXs : X ≤ X ^ s := le_self_pow₀ hX1 (by omega)
  have hXsp : 0 < X ^ s := pow_pos hX0 _
  have hY : 1 ≤ X ^ s / H := by rw [le_div_iff₀ hH0]; linarith
  obtain ⟨q, hq1, hq2⟩ := cterm_q_exists hβ hY
  rw [hHdef] at hq1 hq2
  obtain ⟨Eh, hEh, hEhp⟩ := hHr w hw1h X (by rw [← hHdef]; exact hH2) q hq1 hq2 b
  rw [← hHdef] at hq1 hq2 hEh
  -- `(A₃ + 1)w ≤ q`
  have hAq : (A + 1) * w ≤ q := by
    by_contra hlt
    push Not at hlt
    have h1 : β ^ (q + 1) ≤ H ^ (A + 1) := by
      rw [hHdef, ← pow_mul, mul_comm w]
      exact pow_le_pow_right₀ hβ.le (by omega)
    have h2 : X ^ s / H < H ^ (A + 1) := by
      calc X ^ s / H ≤ β ^ q := hq1
        _ < β ^ (q + 1) := pow_lt_pow_right₀ hβ (by omega)
        _ ≤ H ^ (A + 1) := h1
    rw [div_lt_iff₀ hH0, ← pow_succ] at h2
    have h3 : H ^ (A + 1 + 1) ≤ H ^ (100 * (A + 1)) := pow_le_pow_right₀ hH1 (by omega)
    linarith
  have hLq : cTermL β s w + w / 5 ≤ q := by
    unfold cTermL
    rw [← hAdef]
    have e : (A + 1) * w = A * w + w := by ring
    have : w / 3 + w / 5 ≤ w := by omega
    omega
  -- the inputs
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → ℝ, y = fun n => (((intEval P n + b : ℤ) : ℝ) / c) := ⟨_, rfl⟩
  have hyv : ∀ n, (((intEval P n + b : ℤ) : ℝ) / c) = y n := fun n => by rw [hydef]
  simp only [hyv] at htopW ⊢
  set N0 := ⌈X⌉₊ with hN0
  set N1 := ⌈2 * X⌉₊ with hN1
  have hN0X : X ≤ (N0 : ℝ) := Nat.le_ceil X
  have hN01 : N0 < N1 := by
    have : N0 + 1 ≤ N1 := by
      rw [hN0, hN1, ← Nat.ceil_add_one hX0.le]
      exact Nat.ceil_le_ceil (by linarith)
    omega
  have hyn : ∀ n : ℕ, y n = ((ctermPR P).eval (n : ℝ) + b) / c := by
    intro n; rw [← hyv, cterm_input_eq hPI]; push_cast; ring
  have hxX : x1 ≤ X := by
    have : 0 ≤ β * c / k0 := by positivity
    linarith
  have hIx : ∀ n ∈ Ico N0 N1, x1 ≤ (n : ℝ) := fun n hn =>
    hxX.trans (hN0X.trans (by exact_mod_cast (mem_Ico.1 hn).1))
  have hy0 : ∀ n ∈ Ico N0 N1, 0 ≤ y n := by
    intro n hn
    have h := (hPb n (hIx n hn)).1
    have hn0 : 0 < (n : ℝ) := by linarith [hIx n hn]
    have : 0 ≤ (ctermPR P).eval (n : ℝ) := le_trans (by positivity) h
    rw [hyn]; positivity
  have hyW : ∀ n ∈ Ico N0 N1, y n < β ^ W₁ := fun n hn =>
    (lt_pow_topPlace hβ _).trans_le (pow_le_pow_right₀ hβ.le (htopW n hn))
  have hymono : ∀ n ∈ Ico N0 N1, ∀ n' ∈ Ico N0 N1, n ≤ n' → y n ≤ y n' := by
    intro n hn n' hn' hnn
    rw [hyn, hyn]
    apply div_le_div_of_nonneg_right _ hc.le
    have := hmono (Set.mem_Ici.2 (hIx n hn)) (Set.mem_Ici.2 (hIx n' hn'))
      (by exact_mod_cast hnn)
    linarith
  -- `q ≤ W₁`
  have hqW : q ≤ W₁ := by
    have hN0I : N0 ∈ Ico N0 N1 := mem_Ico.2 ⟨le_rfl, hN01⟩
    have h1 : β ^ q ≤ y N0 := by
      have h2 : β * (X ^ s / H) ≤ k0 * X ^ s / c := by
        have hH' : β * c / k0 ≤ H := by linarith
        rw [div_le_iff₀ hk0] at hH'
        rw [mul_div_assoc', div_le_div_iff₀ hH0 hc]
        calc β * X ^ s * c = (β * c) * X ^ s := by ring
          _ ≤ (H * k0) * X ^ s := mul_le_mul_of_nonneg_right hH' hXsp.le
          _ = k0 * X ^ s * H := by ring
      have h3 : k0 * X ^ s / c ≤ y N0 := by
        rw [hyn]
        apply div_le_div_of_nonneg_right _ hc.le
        have h4 := (hPb N0 (hIx N0 hN0I)).1
        have : k0 * X ^ s ≤ k0 * (N0 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0.le hN0X _) hk0.le
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        linarith
      linarith
    have := (pow_lt_pow_iff_right₀ hβ).1 (h1.trans_lt (lt_pow_topPlace hβ _))
    have := htopW N0 hN0I
    omega
  -- the high words and their runs
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → List ℕ, f = fun n => ctermW β (y n / β ^ W₁) (W₁ - q) :=
    ⟨_, rfl⟩
  have hβW : 0 < β ^ W₁ := pow_pos hβ0 _
  have hconv : ∀ a b c, N0 ≤ a → a ≤ b → b ≤ c → c < N1 → f a = f c → f b = f a := by
    intro a1 b1 c1 ha hab hbc hc1 hfac
    have ha' : a1 ∈ Ico N0 N1 := mem_Ico.2 ⟨ha, by omega⟩
    have hb' : b1 ∈ Ico N0 N1 := mem_Ico.2 ⟨by omega, by omega⟩
    have hc' : c1 ∈ Ico N0 N1 := mem_Ico.2 ⟨by omega, hc1⟩
    rw [hfdef] at hfac ⊢
    exact cterm_W_convex hβ (W₁ - q) (div_nonneg (hy0 a1 ha') hβW.le)
      (div_le_div_of_nonneg_right (hymono a1 ha' b1 hb' hab) hβW.le)
      (div_le_div_of_nonneg_right (hymono b1 hb' c1 hc' hbc) hβW.le)
      ((div_lt_one hβW).2 (hyW c1 hc')) hfac
  obtain ⟨m, a, hm, ha, ha0, ham, hconst⟩ := cterm_convex_runs f hN01 hconv
  -- counting the high words
  have hN1I : N1 - 1 ∈ Ico N0 N1 := mem_Ico.2 ⟨by omega, by omega⟩
  have hN0I : N0 ∈ Ico N0 N1 := mem_Ico.2 ⟨le_rfl, hN01⟩
  have hcnt := cterm_W_count hβ hcmin0 hcmin (W₁ - q) (Ico N0 N1) (fun n => y n / β ^ W₁)
    (r0 := y N0 / β ^ W₁) (r1 := y (N1 - 1) / β ^ W₁) (div_nonneg (hy0 _ hN0I) hβW.le)
    (div_le_div_of_nonneg_right (hymono _ hN0I _ hN1I (by omega)) hβW.le)
    ((div_lt_one hβW).2 (hyW _ hN1I))
    (fun n hn => ⟨div_le_div_of_nonneg_right (hymono _ hN0I _ hn (mem_Ico.1 hn).1) hβW.le,
      div_le_div_of_nonneg_right (hymono _ hn _ hN1I (by have := mem_Ico.1 hn; omega))
        hβW.le⟩)
  have hrange : (y (N1 - 1) / β ^ W₁ - y N0 / β ^ W₁) * β ^ (W₁ - q) ≤ k3 * 3 ^ s / c * H := by
    have e : (y (N1 - 1) / β ^ W₁ - y N0 / β ^ W₁) * β ^ (W₁ - q) =
        (y (N1 - 1) - y N0) / β ^ q := by
      have : β ^ W₁ = β ^ (W₁ - q) * β ^ q := by rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    rw [e]
    have h1 : y (N1 - 1) - y N0 ≤ k3 * (3 * X) ^ s / c := by
      rw [hyn, hyn, ← sub_div]
      apply div_le_div_of_nonneg_right _ hc.le
      have hP0 := (hPb _ (hIx _ hN0I)).1
      have hP1 := (hPb _ (hIx _ hN1I)).2
      have hN0p : 0 < (N0 : ℝ) := by linarith [hIx _ hN0I]
      have hb3 : ((N1 - 1 : ℕ) : ℝ) ≤ 3 * X := by
        have : (N1 : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have : k3 * ((N1 - 1 : ℕ) : ℝ) ^ s ≤ k3 * (3 * X) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hb3 _) hk3.le
      have : 0 ≤ k0 * (N0 : ℝ) ^ s := by positivity
      linarith
    have h2 : (β ^ q)⁻¹ ≤ H / X ^ s := by
      have := inv_anti₀ (by positivity) hq1
      rwa [inv_div] at this
    have hnum0 : 0 ≤ y (N1 - 1) - y N0 := by
      linarith [hymono _ hN0I _ hN1I (by omega)]
    calc (y (N1 - 1) - y N0) / β ^ q = (y (N1 - 1) - y N0) * (β ^ q)⁻¹ := div_eq_mul_inv _ _
      _ ≤ k3 * (3 * X) ^ s / c * (H / X ^ s) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = k3 * 3 ^ s / c * H := by rw [mul_pow]; field_simp
  have hmH : (m : ℝ) ≤ Cm * H := by
    have h1 : (m : ℝ) ≤ (((Ico N0 N1).image f).card : ℝ) := by exact_mod_cast hm
    rw [hfdef] at h1
    refine h1.trans (hcnt.trans ?_)
    rw [hCm]
    have h2 : ((y (N1 - 1) / β ^ W₁ - y N0 / β ^ W₁) * β ^ (W₁ - q) + 1) / cmin ≤
        (k3 * 3 ^ s / c + 1) / cmin * H := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hcmin0.le
      have e : (k3 * 3 ^ s / c + 1) * H = k3 * 3 ^ s / c * H + H := by ring
      rw [e]
      linarith
    have e : ((k3 * 3 ^ s / c + 1) / cmin + 1) * H = (k3 * 3 ^ s / c + 1) / cmin * H + H := by
      ring
    rw [e]
    linarith
  -- the exceptional set
  set Elow := (Icc 1 ⌊2 * X⌋₊).filter fun n =>
    ¬ cTermLowSuccess β B (cTermRho Fr) c D s w ((intEval P n + b : ℤ) : ℝ) with hElow
  have hElowc := hA w hw0a X hX1 hXH b
  rw [← hHdef] at hElowc
  refine ⟨m, a, Elow ∪ Eh, ?_, ha, ha0.le, ham, ?_, ?_⟩
  · rw [← hHdef]
    have : 0 ≤ (Ca + Chh) * H := by positivity
    have e : (Ca + Chh + Cm) * H = (Ca + Chh) * H + Cm * H := by ring
    rw [e]
    linarith
  · rw [← hHdef]
    have hc1 : H ^ (-c0a) ≤ H ^ (-min c0a c1h) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg (min_le_left _ _))
    have hc2 : H ^ (-c1h) ≤ H ^ (-min c0a c1h) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg (min_le_right _ _))
    have hu := card_union_le Elow Eh
    have hu' : (((Elow ∪ Eh).card : ℕ) : ℝ) ≤ (Elow.card : ℝ) + (Eh.card : ℝ) := by
      exact_mod_cast hu
    have h1 : Ca * X * H ^ (-c0a) ≤ Ca * X * H ^ (-min c0a c1h) := by gcongr
    have h2 : Chh * X * H ^ (-c1h) ≤ Chh * X * H ^ (-min c0a c1h) := by gcongr
    have h3 : 0 ≤ X * H ^ (-min c0a c1h) := by positivity
    have h4 : 0 ≤ Cm * (X * H ^ (-min c0a c1h) + H) := by positivity
    have h5 : 0 ≤ (Ca + Chh) * H := by positivity
    have e : (Ca + Chh + Cm) * (X * H ^ (-min c0a c1h) + H) =
        Ca * X * H ^ (-min c0a c1h) + Chh * X * H ^ (-min c0a c1h) + (Ca + Chh) * H +
          Cm * (X * H ^ (-min c0a c1h) + H) := by ring
    rw [e]
    linarith
  · intro i hi n hn n' hn' hnI hn'I hnE hn'E
    rw [mem_union, not_or] at hnE hn'E
    have hfe : f n = f n' := hconst i hi n hn n' hn'
    rw [hfdef] at hfe
    have hlow : ∀ k ∈ Ico N0 N1, k ∉ Elow → ∃ j ∈ cTermResetBand β (cTermRho Fr).length s w,
        cTermResetAt β (cTermRho Fr) (y k) j := by
      intro k hk hkE
      rw [hElow, mem_filter, not_and, not_not] at hkE
      have := (hkE (cterm_Ico_sub hX1 hk)).2.1
      rwa [hyv] at this
    obtain ⟨p, hqp, hpt, hpr⟩ := hEhp n hnI hnE.2
    rw [hyv] at hpt hpr
    exact cterm_image_eq hβ Fr (hy0 n hnI) (hy0 n' hn'I) (hlow n hnI hnE.1) (hlow n' hn'I hn'E.1)
      hLq hqp (by have := htopW n hnI; omega) hpr
      (cterm_W_agree hβ (hy0 n hnI) (hy0 n' hn'I) (hyW n hnI) (hyW n' hn'I) hfe)

end GelfondSarnak.PisotNumeration
