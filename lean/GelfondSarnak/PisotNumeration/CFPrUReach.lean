import GelfondSarnak.PisotNumeration.CFPrTFinal
import GelfondSarnak.PisotNumeration.CFOrbTTable
import GelfondSarnak.PisotNumeration.CQLocDig
import GelfondSarnak.Pisot.TrialFrame
import GelfondSarnak.Pisot.BandExact

/-!
# Prescribed high words (tools)

Paper, Theorem `c:finite-state-primes`, proof of `c:terminal-calibration`: "prescribe the
high word `0^{g₀}zy0^{g₁}` … The cap-length formula gives an integer interval of length
`≫ β^{W₁}`". The tools:

* `cfprU_digits_cyl`: the cap-length formula (Appendix C, `c:cap-reset`, completion intervals)
  at the scale `β^K`: if `x/β^K` lies in `[val(w), val(w) + c_min)` for the legal word `w` of
  the digits of `y₀` at the places `j + n, …, j`, then the digits of `x` at the places
  `K, …, K + n` are those of `y₀` at `j, …, j + n`, and `x < β^{K+n+1}`;
* `cfprU_topPlace_le`: vanishing digits above `m` bound the leading place;
* `cfprU_resetEnd_spec`: the first reset of the band and its end;
* `cfprU_table_pow_congr`: the terminal table `𝒯_{U,t,w}` depends on `t` only through `A₀^t`.

## Every table of a successful input occurs on prescribed high words

Paper, Theorem `c:finite-state-primes`, proof of `c:terminal-calibration`: "Choose a legal path
`y` with `V₀y0^{g₁} = U` and prescribe the high word `0^{g₀}zy0^{g₁}`, low to high, ending at
cuts `W₁ → ∞` in residue `t`. Reset returns to the initial type; final padding permits the orbit
expectation. The cap-length formula gives an integer interval of length `≫ β^{W₁}` in
`[a₁β^{W₁}, a₂β^{W₁}]` … for an all-zero word take an interior interval away from zero."

For a successful input `v` and a terminal cut `W ≥ cfcmpTop(v/c)` the prescribed word is the
word of `v/c` from its first reset start `j` up to `W` (it begins with the reset `0^{g₀}z` and
ends with `≥ g₀ + |S^S|` zeros). It is put at the places `K = j + ord(A₀)m, …`; on the integer
interval `[c β^K (val + c_min/2), c β^K (val + c_min))` every input `v'` carries it
(`cfprU_digits_cyl`), and for successful `v'` the reset at `K` takes the image back to `V₀`
(`PisotFrame.image_append_z_append`), so the terminal image at `W' = W + ord(A₀)m` is the one
of `v` at `W`, and `A₀^{W'} = A₀^W`. Then `cfOrbT_table_eq` (Lemma `c:finite-tail`) identifies
the orbit expectation of `v'` with the table `𝒯_{U,W,w}(x_{v'})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

section Digits

variable {β : ℝ}

/-- Paper, Appendix C, `c:cap-reset` (completion intervals), at the scale `β^K`: the inputs
`x` with `x/β^K − val(w) ∈ [0, c_min)`, `w` the digits of `y₀` at the places `j + n, …, j`
(high first), carry `w` at the places `K + n, …, K` and vanish above. -/
theorem cfprU_digits_cyl (hβ : 1 < β) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (j n : ℕ)
    (hy₀K : y₀ < β ^ (j + n + 1)) {cmin : ℝ} (hcmin : ∀ a ∈ caps β, cmin ≤ a) {x : ℝ}
    (hx : 0 ≤ x) (K : ℕ) (h0 : hornerR β (digitsFromTo β y₀ (j + n) j) ≤ x / β ^ K)
    (h1 : x / β ^ K < hornerR β (digitsFromTo β y₀ (j + n) j) + cmin) :
    (∀ i ≤ n, digitAt β x (K + i) = digitAt β y₀ (j + i)) ∧ x < β ^ (K + n + 1) := by
  have hβ0 : 0 < β := by linarith
  set Wd := digitsFromTo β y₀ (j + n) j with hWd
  have hlen : Wd.length = n + 1 := by
    rw [hWd]; simp only [digitsFromTo, List.length_map, List.length_range]; omega
  have hleg : Legal β Wd := legal_digitsFromTo hβ hy₀ (by omega) hy₀K
  have hcap : cmin ≤ capAfter β 1 Wd := hcmin _ ⟨Wd, hleg, rfl⟩
  have hpK : 0 < β ^ K := pow_pos hβ0 K
  obtain ⟨-, hlt, hdig, -⟩ := digitsFromTo_eq_of_legal hβ hlen hleg (x := x / β ^ K)
    (by linarith) (by linarith)
  have hxK : x = x / β ^ K * β ^ K := by field_simp
  refine ⟨fun i hi => ?_, ?_⟩
  · have hsh := cqloc_digitAt_shift_ge hβ (div_nonneg hx hpK.le) (m := K) (h := K + i)
      (by omega)
    rw [← hxK, show K + i - K = i by omega] at hsh
    rw [hsh]
    have hm : n - i < (digitsFromTo β (x / β ^ K) n 0).length := by
      simp only [digitsFromTo, List.length_map, List.length_range]; omega
    have hm' : n - i < Wd.length := by omega
    have e := List.getElem_of_eq hdig hm
    simp only [hWd, digitsFromTo, List.getElem_map, List.getElem_range] at e
    rw [show n - (n - i) = i by omega, show j + n - (n - i) = j + i by omega] at e
    exact e
  · calc x = x / β ^ K * β ^ K := hxK
      _ < β ^ (n + 1) * β ^ K := mul_lt_mul_of_pos_right hlt hpK
      _ = β ^ (K + n + 1) := by rw [← pow_add]; congr 1; omega

/-- A nonnegative input whose digits vanish at all places `≥ m` has leading place `≤ m`. -/
theorem cfprU_topPlace_le (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {m : ℕ}
    (h : ∀ i, m ≤ i → digitAt β x i = 0) : topPlace β x ≤ m := by
  by_contra hlt
  push Not at hlt
  have hpos := digitAt_pos hβ hx (i := topPlace β x - 1) (by omega)
  rw [h _ (by omega)] at hpos
  exact lt_irrefl 0 hpos

/-- `x < β^m` bounds the leading place by `m`. -/
theorem cfprU_topPlace_le_of_lt {x : ℝ} {m : ℕ} (h : x < β ^ m) : topPlace β x ≤ m :=
  Nat.sInf_le h

end Digits

section Reset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The first reset of the band: its start `j` and the reset end `j + |ρ|`. -/
theorem cfprU_resetEnd_spec {ρ : List ℕ} {s w : ℕ} {y : ℝ}
    (h : ∃ j ∈ cTermResetBand β ρ.length s w, cTermResetAt β ρ y j) :
    ∃ j, j ∈ cTermResetBand β ρ.length s w ∧ cTermResetAt β ρ y j ∧
      cTermResetEnd β ρ s w y = j + ρ.length := by
  classical
  have hne : ((cTermResetBand β ρ.length s w).filter (cTermResetAt β ρ y)).Nonempty := by
    obtain ⟨j, hj, hr⟩ := h
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hr⟩⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1,
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, ?_⟩
  unfold cTermResetEnd
  rw [dite_eq_left hne]

/-- The reset end lies in `[L, L + w/5]`. -/
theorem cfprU_resetEnd_le {ρ : List ℕ} {s w : ℕ} {y : ℝ}
    (h : ∃ j ∈ cTermResetBand β ρ.length s w, cTermResetAt β ρ y j) :
    cTermL β s w ≤ cTermResetEnd β ρ s w y ∧
      cTermResetEnd β ρ s w y ≤ cTermL β s w + w / 5 := by
  obtain ⟨j, hj, -, he⟩ := cfprU_resetEnd_spec h
  rw [cTermResetBand, Finset.mem_filter, Finset.mem_Icc] at hj
  rw [he]
  omega

end Reset

section Table

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper, Lemma `c:finite-tail`: the terminal table depends on the terminal cut `t` only
through `A₀^t` (the terminal residue `t mod ord(A₀)`). -/
theorem cfprU_table_pow_congr (St : CTermSetup β M) {h₀ : ℕ} (tab : TermTable β S h₀)
    (U : Finset (S → S)) {t t' : ℕ}
    (h : St.Fr.A0 (Nat.succ_pos _) ^ t = St.Fr.A0 (Nat.succ_pos _) ^ t') (w : ℕ)
    (x : Fin (dimP β) → ℝ) : St.table tab U t w x = St.table tab U t' w x := by
  unfold CTermSetup.table CTermSetup.tableAt
  rw [h]

/-- A cut moved by a multiple of `ord(A₀)` keeps `A₀^t`. -/
theorem cfprU_A0_pow_add (St : CTermSetup β M) (W m : ℕ) :
    St.Fr.A0 (Nat.succ_pos _) ^ (W + orderOf (St.Fr.A0 (Nat.succ_pos _)) * m) =
      St.Fr.A0 (Nat.succ_pos _) ^ W := by
  rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

end Table

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper: c:finite-state-primes (proof of `c:terminal-calibration`): the table of a
successful input at a terminal cut above `cfcmpTop` occurs on prescribed high words, for `w`
large (`hwN`, `hwh`, the marker reading `hmark` of Section `c:terminal`). -/
theorem cfprU_reach_core (hW : WeakFiniteness) (hP : IsPisot β) (c : Fld β)
    (St : CTermSetup β M) (hSt : St.c = (c : ℝ)) (o : S → ℂ) (Φ : (Fin St.h₀ → ℂ) → ℂ)
    (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) (h2v : 2 * v₀ < cmin) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4)
    (hwh : (St.h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀)
    (hmark : ∀ v : ℕ, ∀ l : ℕ, l + St.B.J₀ ≤ cTermR β St.s w →
      cTermMarkerTest St.B St.D0 (cTermR β St.s w) l
          (cTermPt β St.c St.D0 (cTermR β St.s w) v) →
        Yh β ((v : ℝ) / St.c) l = β ^ St.B.J₀ * (St.t₀ - ∑ k, (boxVec St.D0 St.B.P
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) k :
            ℝ) * β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / St.c) l = chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / St.c) l ∧ rh β ((v : ℝ) / St.c) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / St.c) i = dg β (chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)))
            (l - 1 - i))
    (D₁ v W : ℕ) (hsucc : cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w (v : ℝ))
    (hTW : cfcmpTop β (S → S) ((v : ℝ) / (c : ℝ)) (cTermL β St.s w) ≤ W) :
    cfprtPHW c St o Φ D₁ w (cTermImage St.Fr St.s w W ((v : ℝ) / (c : ℝ)), W) := by
  classical
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hcm : 0 < cmin := by linarith
  rw [← hSt] at hTW ⊢
  set L := cTermL β St.s w with hL
  set ρ := cTermRho St.Fr with hρ
  set y₀ := (v : ℝ) / St.c with hy₀
  have hy₀0 : 0 ≤ y₀ := div_nonneg (Nat.cast_nonneg _) hc.le
  obtain ⟨-, hres, ⟨l₂, hl₂, hm₂⟩⟩ := hsucc
  obtain ⟨j, hjband, hjreset, hjend⟩ := cfprU_resetEnd_spec hres
  rw [cTermResetBand, Finset.mem_filter, Finset.mem_Icc] at hjband
  -- the marker forces the leading place above the reset end
  have hR : cTermR β St.s w = cTermA3 β St.s * w + w := by unfold cTermR; ring
  have hlb := hl₂
  unfold cTermUpperBand at hlb
  rw [Finset.mem_filter, Finset.mem_Icc] at hlb
  obtain ⟨-, -, hr1, -, -⟩ := hmark v l₂ (by rw [hR]; exact hlb.2) hm₂
  have htpl : l₂ ≤ topPlace β y₀ + N := cfOrbT_le_topPlace hβ1 hv₀ hN hr1
  set T₀ := topPlace β y₀ with hT₀
  have hT₀j : j + ρ.length + g0 β ≤ T₀ := by omega
  have hcard : 0 < Fintype.card (S → S) := Fintype.card_pos_iff.mpr ⟨id⟩
  have hTW' : T₀ + g0 β + Fintype.card (S → S) ≤ W := by
    unfold cfcmpTop at hTW
    have := le_max_right L T₀
    omega
  -- the prescribed word: the digits of `y₀` at the places `j, …, W − 1`
  set n := W - 1 - j with hn
  have hjn : j + n + 1 = W := by omega
  have hy₀K : y₀ < β ^ (j + n + 1) :=
    (lt_pow_topPlace hβ1 y₀).trans_le (pow_le_pow_right₀ hβ1.le (by omega))
  set Y₀ := hornerR β (digitsFromTo β y₀ (j + n) j) with hY₀
  have hY₀0 : 0 ≤ Y₀ := hornerR_nonneg hβ0.le _
  set ord := orderOf (St.Fr.A0 (Nat.succ_pos ⌊β⌋₊)) with hord
  have hord0 : 0 < ord := orderOf_pos _
  have hb0 : 0 < Y₀ + cmin := by linarith
  refine ⟨cmin / (4 * (Y₀ + cmin)), by positivity, fun N₀ => ?_⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max (8 / cmin) (2 * N₀ / cmin) / St.c) hβ1
  set m' := m + L + w / 5 with hm'
  set K := j + ord * m' with hK
  have hm'K : m' ≤ K := by
    have : m' ≤ ord * m' := Nat.le_mul_of_pos_left m' hord0
    omega
  set Z := St.c * β ^ K with hZ
  have hZ0 : 0 < Z := mul_pos hc (pow_pos hβ0 _)
  have hZbig : max (8 / cmin) (2 * N₀ / cmin) ≤ Z := by
    have h1 : β ^ m ≤ β ^ K := pow_le_pow_right₀ hβ1.le (by omega)
    rw [div_lt_iff₀ hc] at hm
    rw [hZ]
    nlinarith
  have hZ8 : 8 ≤ Z * cmin := by
    have := (le_max_left _ _).trans hZbig
    rwa [div_le_iff₀ hcm] at this
  have hZN : 2 * (N₀ : ℝ) ≤ Z * cmin := by
    have := (le_max_right _ _).trans hZbig
    rwa [div_le_iff₀ hcm] at this
  have ha0 : 0 ≤ Z * (Y₀ + cmin / 2) := by positivity
  have hbZ0 : 0 ≤ Z * (Y₀ + cmin) := by positivity
  refine ⟨⌈Z * (Y₀ + cmin / 2)⌉₊, ⌊Z * (Y₀ + cmin)⌋₊, ?_, ?_, fun v' hv' hv'E => ?_⟩
  · -- the scale is arbitrarily large
    have : (N₀ : ℝ) ≤ Z * (Y₀ + cmin / 2) := by nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  · -- the interval has length `≫ β^K`
    have h1 := Nat.ceil_lt_add_one ha0
    have h2 := Nat.sub_one_lt_floor (Z * (Y₀ + cmin))
    have h3 := Nat.floor_le hbZ0
    have hθ0 : 0 ≤ cmin / (4 * (Y₀ + cmin)) := by positivity
    have h4 : cmin / (4 * (Y₀ + cmin)) * (⌊Z * (Y₀ + cmin)⌋₊ : ℝ) ≤ Z * cmin / 4 := by
      calc cmin / (4 * (Y₀ + cmin)) * (⌊Z * (Y₀ + cmin)⌋₊ : ℝ) ≤
            cmin / (4 * (Y₀ + cmin)) * (Z * (Y₀ + cmin)) := mul_le_mul_of_nonneg_left h3 hθ0
        _ = Z * cmin / 4 := by field_simp
    nlinarith
  · -- the orbit expectation of a successful input of the interval is the table
    have hsucc' : cTermLowSuccess β St.B ρ St.c St.D0 St.s w (v' : ℝ) := by
      by_contra h
      exact hv'E h
    set y' := (v' : ℝ) / St.c with hy'
    have hy'0 : 0 ≤ y' := div_nonneg (Nat.cast_nonneg _) hc.le
    obtain ⟨hv'1, hv'2⟩ := Finset.mem_Ico.1 hv'
    have hlo : Z * (Y₀ + cmin / 2) ≤ (v' : ℝ) := Nat.ceil_le.1 hv'1
    have hhi : (v' : ℝ) < Z * (Y₀ + cmin) :=
      (Nat.cast_lt.2 hv'2).trans_le (Nat.floor_le hbZ0)
    have hyK : y' / β ^ K = (v' : ℝ) / Z := by rw [hy', hZ, div_div]
    have h0 : Y₀ ≤ y' / β ^ K := by
      rw [hyK, le_div_iff₀ hZ0]; nlinarith
    have h1 : y' / β ^ K < Y₀ + cmin := by
      rw [hyK, div_lt_iff₀ hZ0]; linarith
    obtain ⟨hdig, hlt⟩ := cfprU_digits_cyl hβ1 hy₀0 j n hy₀K hcmin hy'0 K h0 h1
    set W' := K + (n + 1) with hW'
    have hW'eq : W' = W + ord * m' := by omega
    -- the leading place of `y'`
    have htp' : topPlace β y' ≤ K + (T₀ - j) := by
      refine cfprU_topPlace_le hβ1 hy'0 fun i hi => ?_
      by_cases hin : i ≤ K + n
      · have := hdig (i - K) (by omega)
        rw [show K + (i - K) = i by omega] at this
        rw [this]
        exact digitAt_eq_zero hβ1 (by omega)
      · exact digitAt_eq_zero hβ1 ((cfprU_topPlace_le_of_lt hlt).trans (by omega))
    have hTW'' : cfcmpTop β (S → S) y' L ≤ W' := by
      unfold cfcmpTop
      have : max L (topPlace β y') ≤ K + (T₀ - j) := max_le (by omega) htp'
      omega
    -- the terminal image at `W'` is the one of `v` at `W`
    have hres' : ∃ j' ∈ cTermResetBand β ρ.length St.s w, cTermResetAt β ρ y' j' :=
      hsucc'.2.1
    have hj₀' := cfprU_resetEnd_le hres'
    generalize hj₀'def : cTermResetEnd β ρ St.s w y' = j₀' at hj₀'
    have hword : digitsLF β y' K (n + 1) = digitsLF β y₀ j (n + 1) := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp only [digitsLF, List.getElem_map, List.getElem_range]
      simp only [length_digitsLF] at h₁
      exact hdig i (by omega)
    have hsplit₀ : digitsLF β y₀ j (n + 1) =
        ρ ++ digitsLF β y₀ (j + ρ.length) (W - (j + ρ.length)) := by
      rw [show n + 1 = ρ.length + (W - (j + ρ.length)) by omega, digitsLF_add]
      unfold cTermResetAt at hjreset
      rw [hjreset]
    have hsplit' : digitsLF β y' j₀' (W' - j₀') =
        digitsLF β y' j₀' (K - j₀') ++ digitsLF β y' K (n + 1) := by
      rw [show W' - j₀' = (K - j₀') + (n + 1) by omega, digitsLF_add,
        show j₀' + (K - j₀') = K by omega]
    have hletters : toLetters β (digitsLF β y' j₀' (W' - j₀')) =
        (toLetters β (digitsLF β y' j₀' (K - j₀')) ++ toLetters β (List.replicate (g0 β) 0)) ++
          St.Fr.z ++ toLetters β (digitsLF β y₀ (j + ρ.length) (W - (j + ρ.length))) := by
      rw [hsplit', hword, hsplit₀, hρ]
      simp only [cTermRho, toLetters_append, toLetters_map_val, List.append_assoc]
    have hlegal : LegalLF β (toLetters β (digitsLF β y' j₀' (W' - j₀'))) :=
      cfOrbT_legalLF_digitsLF hβ1 hy'0 j₀' (W' - j₀') (by
        have h5 := hj₀'.2
        omega)
    rw [hletters] at hlegal
    have hlegu : LegalLF β (toLetters β (digitsLF β y' j₀' (K - j₀'))) :=
      LegalLF.infix hβ1 (a := []) (b := toLetters β (digitsLF β y' j₀' (K - j₀')))
        (by simpa only [List.nil_append, List.append_assoc] using hlegal)
    have hrep0 : toLetters β (List.replicate (g0 β) 0) =
        List.replicate (g0 β) (⟨0, Nat.succ_pos ⌊β⌋₊⟩ : Fin (⌊β⌋₊ + 1)) := by
      unfold toLetters
      rw [List.map_replicate]
      congr 1
    have hA : FullLegal β ((toLetters β (digitsLF β y' j₀' (K - j₀')) ++
        toLetters β (List.replicate (g0 β) 0)) ++ St.Fr.z) := by
      rw [hrep0]
      exact (fullLegal_pad hβ1 (g0_spec hP) hlegu (Nat.succ_pos _)).append
        St.Fr.endsFull.fullLegal
    have himage : cTermImage St.Fr St.s w W' y' = cTermImage St.Fr St.s w W y₀ := by
      unfold cTermImage
      rw [hj₀'def, hletters, St.Fr.image_append_z_append St.Fr.V0_minImage hA, hjend]
    -- the chain of identities
    have e1 : cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁ L (v' : ℝ) =
        cTermOrbitOut St.Fr (cylTable M o Φ) St.c L (cfcmpTop β (S → S) y' L) v' := by
      rw [cfOrb_cfcmpOrb_eq c M o St.Fr Φ D₁ L v', hy', hSt]
    have e2 := cfOrbT_table_eq hW hP St o Φ hM0 hc hv₀ hcmin hN hwN hwh v' (hmark v') hsucc'
      hTW''
    have hApow : St.Fr.A0 (Nat.succ_pos _) ^ W' = St.Fr.A0 (Nat.succ_pos _) ^ W := by
      rw [hW'eq, hord, cfprU_A0_pow_add]
    have e3 := cfprU_table_pow_congr St (cylTable M o Φ) (cTermImage St.Fr St.s w W y₀) hApow w
      (cTermPt β St.c St.D0 (cTermR β St.s w) (v' : ℝ))
    rw [← himage] at e3 ⊢
    rw [e1, ← e2, e3]
    rfl

/-- Paper: c:finite-state-primes (proof of `c:terminal-calibration`, "prescribe the high word
`0^{g₀}zy0^{g₁}`"): every table of a successful input at a terminal cut above `cfcmpTop` occurs
on prescribed high words. -/
theorem cfprtReachPHW_holds : CFPrTReachPHW := by
  intro hW β _ hP _hβZ c hc S _ _ M o hM0 St v₀ cmin hSt hspec Φ D₁
  obtain ⟨-, hv₀, -, -, hcmin, h2v, hterm⟩ := hspec
  have hβ1 : 1 < β := hP.2.1
  have hc' : 0 < St.c := hSt ▸ hc
  obtain ⟨w₀, hw₀⟩ := hterm St.h₀
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / v₀) hβ1
  have hgap : 0 < cmin - 2 * v₀ := by linarith
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt ((St.h₀ : ℝ) / (St.c * (cmin - 2 * v₀))) hβ1
  have hD0 : 0 < St.D0 := St.Fr.D0_pos _
  refine ⟨w₀ + w₂ + 60 * (g0 β + N + 1) + 1, fun w hw v W hsucc hTW => ?_⟩
  have hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4 := by
    have := cTermA3_pos β St.s
    unfold cTermL
    have hA : w ≤ cTermA3 β St.s * w := Nat.le_mul_of_pos_left w this
    omega
  have hwh : (St.h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀ := by
    have hβ0 : 0 < β := by linarith
    have hpw : β ^ w₂ ≤ β ^ w := pow_le_pow_right₀ hβ1.le (by omega)
    have hcp : (0 : ℝ) < St.c * β ^ w := mul_pos hc' (pow_pos hβ0 _)
    rw [div_lt_iff₀ hcp]
    rw [div_lt_iff₀ (mul_pos hc' hgap)] at hw₂
    calc (St.h₀ : ℝ) < β ^ w₂ * (St.c * (cmin - 2 * v₀)) := hw₂
      _ ≤ β ^ w * (St.c * (cmin - 2 * v₀)) :=
          mul_le_mul_of_nonneg_right hpw (mul_pos hc' hgap).le
      _ = (cmin - 2 * v₀) * (St.c * β ^ w) := by ring
  have hmark := fun v : ℕ => (hw₀ St.s w (by omega) St.D0 hD0 v).1
  rw [← hSt] at hmark
  exact cfprU_reach_core hW hP c St hSt o Φ hM0 hc' hv₀ hcmin h2v hN hwN hwh hmark D₁ v W
    hsucc hTW

end GelfondSarnak.PisotNumeration
