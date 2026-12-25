import GelfondSarnak.Pisot.FiniteTail
import GelfondSarnak.Pisot.LowDigits

/-!
# The orbit table between two resets (Appendix E, "We detail the approximation of `V(n)`")

If the low-first upper word of `u` at the cut `L` contains the frame word `z` at the places
`s, …, s + |z| − 1` (the lower reset, forced by the marker box) and again at `R, …, R + |z| − 1`
(the upper reset), then by Lemma `c:finite-tail` the orbit table `V_L(u)` is the orbit value at
the image `V₀·w₂` of the word `w₂` above the upper reset, of the class
`A₀^{|w|} Ξ(val_β w)` of the word `w` above the lower reset, at the state reached by the low
part followed by `z` (`orbitTable_two_resets`): "`U·z = V₀`" removes everything between the
resets from the image.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-- The digits of `x` at the places `m, m + 1, …, m + n − 1`, low first. -/
def digitsLF (β x : ℝ) (m n : ℕ) : List ℕ := (List.range n).map fun i => digitAt β x (m + i)

@[simp] theorem length_digitsLF (x : ℝ) (m n : ℕ) : (digitsLF β x m n).length = n := by
  simp [digitsLF]

theorem digitsLF_add (x : ℝ) (m n₁ n₂ : ℕ) :
    digitsLF β x m (n₁ + n₂) = digitsLF β x m n₁ ++ digitsLF β x (m + n₁) n₂ := by
  unfold digitsLF
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  congr 1
  omega

theorem reverse_digitsFromTo (x : ℝ) {K L : ℕ} (hL : L ≤ K + 1) :
    (digitsFromTo β x K L).reverse = digitsLF β x L (K + 1 - L) := by
  unfold digitsFromTo digitsLF
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_reverse]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  congr 1
  simp only [List.length_reverse, List.length_map, List.length_range] at h1
  omega

theorem toLetters_append (l₁ l₂ : List ℕ) :
    toLetters β (l₁ ++ l₂) = toLetters β l₁ ++ toLetters β l₂ := List.map_append

@[simp] theorem length_toLetters (l : List ℕ) : (toLetters β l).length = l.length := by
  simp [toLetters]

variable {S : Type} [Fintype S] [DecidableEq S]

theorem upperWord_reverse (u L : ℕ) :
    (upperWord β S u L).reverse =
      toLetters β (digitsLF β (u : ℝ) L (termHeight β S u L + 1 - L)) := by
  unfold upperWord toLetters
  rw [← List.map_reverse, reverse_digitsFromTo _ (Nat.le_succ_of_le (le_termHeight u L))]

/-- The word above any place below the padding is padded: its top `g₀` digits lie above the
leading place. -/
theorem padded_top (hβ : 1 < β) (u L m : ℕ)
    (hm : m ≤ max L (topPlace β (u : ℝ)) + Fintype.card (S → S) + 1) :
    Padded β (toLetters β (digitsLF β (u : ℝ) m (termHeight β S u L + 1 - m))) := by
  set n := termHeight β S u L + 1 - m with hn
  have hg : g0 β ≤ n := by
    rw [hn]; unfold termHeight; omega
  refine ⟨by simpa using hg, fun d hd => ?_⟩
  have hsplit : n = (n - g0 β) + g0 β := by omega
  rw [length_toLetters, length_digitsLF] at hd
  rw [hsplit, digitsLF_add, toLetters_append] at hd
  rw [List.drop_left' (by simp)] at hd
  unfold toLetters digitsLF at hd
  rw [List.map_map, List.mem_map] at hd
  obtain ⟨i, hi, rfl⟩ := hd
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  rw [digitAt_eq_zero hβ]
  · simp [digitLetter]
  · rw [hn]; unfold termHeight; omega

theorem legalFrom_mono (hβ : 0 ≤ β) : ∀ (w : List ℕ) {c c' : ℝ}, c ≤ c' →
    LegalFrom β c w → LegalFrom β c' w
  | [], _, _, _, _ => trivial
  | j :: w, c, c', hcc, h => by
    refine ⟨lt_of_lt_of_le h.1 (mul_le_mul_of_nonneg_left hcc hβ), ?_⟩
    refine legalFrom_mono hβ w ?_ h.2
    unfold capStep
    exact min_le_min_left _ (by nlinarith)

/-- A factor of a legal low-first word is legal. -/
theorem LegalLF.infix (hβ : 1 < β) {q : ℕ} {a b c : List (Fin q)} (h : LegalLF β (a ++ b ++ c)) :
    LegalLF β b := by
  unfold LegalLF Legal at h ⊢
  rw [List.map_append, List.map_append, List.reverse_append, List.reverse_append,
    legalFrom_append, legalFrom_append] at h
  have hc := capAfter_mem _ 1 one_pos le_rfl h.1
  exact legalFrom_mono (by linarith) _ hc.2 h.2.1

/-- Paper, Appendix C, Lemma `c:finite-tail` with two resets (Appendix E, "We detail the
approximation of `V(n)`"): if the digits of `u` at the places `s, …, s + |z| − 1` and
`R, …, R + |z| − 1` form the frame word `z` (low first), then `V_L(u)` is the orbit value at
`V₀·w₂`, `w₂` the word above the upper reset, of the class `A₀^{|w|} Ξ(val_β w)` of the word
`w` above the lower reset, at the state `δ_{pz}(id)` of the low part `p`. -/
theorem orbitTable_two_resets (hP : IsPisot β) {M : Automaton (⌊β⌋₊ + 1) S}
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ) (L u : ℕ)
    {s R : ℕ} (hLs : L ≤ s) (hsR : s + Fr.z.length ≤ R)
    (hRtop : R + Fr.z.length ≤ max L (topPlace β (u : ℝ)) + Fintype.card (S → S) + 1)
    (hz₁ : toLetters β (digitsLF β (u : ℝ) s Fr.z.length) = Fr.z)
    (hz₂ : toLetters β (digitsLF β (u : ℝ) R Fr.z.length) = Fr.z) :
    orbitTable Fr tab I L u =
      Fr.orbitVal ((lowFirst M).image Fr.V0 (toLetters β (digitsLF β (u : ℝ) (R + Fr.z.length)
          (termHeight β S u L + 1 - (R + Fr.z.length)))))
        (tab fun j => lowerWord β (u + I j) L)
        (Fr.A0 (Nat.succ_pos _) ^ (termHeight β S u L + 1 - (s + Fr.z.length)) *
          Fr.xi (Nat.succ_pos _) (valLF β (toLetters β (digitsLF β (u : ℝ) (s + Fr.z.length)
            (termHeight β S u L + 1 - (s + Fr.z.length))))))
        ⟨(lowFirst M).run (toLetters β (digitsLF β (u : ℝ) L (s - L)) ++ Fr.z) id, by
          rw [(lowFirst M).run_append]; exact Fr.run_z_mem _⟩ := by
  have hβ : 1 < β := hP.2.1
  set T := termHeight β S u L with hT
  set zl := Fr.z.length with hzl
  have hTge : R + zl ≤ T + 1 := by rw [hT]; unfold termHeight; omega
  set p := toLetters β (digitsLF β (u : ℝ) L (s - L)) with hp
  set ω₁ := toLetters β (digitsLF β (u : ℝ) (s + zl) (R - (s + zl))) with hω₁
  set ω₂ := toLetters β (digitsLF β (u : ℝ) (R + zl) (T + 1 - (R + zl))) with hω₂
  set ω := toLetters β (digitsLF β (u : ℝ) (s + zl) (T + 1 - (s + zl))) with hω
  have hωsplit : ω = ω₁ ++ Fr.z ++ ω₂ := by
    have e : T + 1 - (s + zl) = (R - (s + zl)) + zl + (T + 1 - (R + zl)) := by omega
    rw [hω, e, digitsLF_add, digitsLF_add, toLetters_append, toLetters_append,
      show s + zl + (R - (s + zl)) = R by omega, hz₂,
      show s + zl + (R - (s + zl) + zl) = R + zl by omega]
  have hsplit : (upperWord β S u L).reverse = p ++ Fr.z ++ ω := by
    have e : T + 1 - L = (s - L) + zl + (T + 1 - (s + zl)) := by omega
    rw [upperWord_reverse, ← hT, e, digitsLF_add, digitsLF_add, toLetters_append,
      toLetters_append, show L + (s - L) = s by omega, hz₁,
      show L + (s - L + zl) = s + zl by omega]
  have hpad : Padded β ω := padded_top hβ u L (s + zl) (by omega)
  rw [orbitTable_reset hP Fr tab I L u hsplit hpad]
  have hlen : ω.length = T + 1 - (s + zl) := by simp [hω]
  rw [hlen]
  congr 1
  -- the image: `V₀·(ω₁ z ω₂) = V₀·ω₂`
  have hl := legalLF_upperWord (S := S) hβ u L
  rw [hsplit, hωsplit] at hl
  have hl' : LegalLF β ((p ++ []) ++ (Fr.z ++ ω₁ ++ Fr.z) ++ ω₂) := by
    simpa only [List.append_nil, List.append_assoc] using hl
  have hinf := LegalLF.infix hβ hl'
  have himg : (lowFirst M).image Fr.V0 (ω₁ ++ Fr.z) = Fr.V0 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, -, rfl⟩ := (lowFirst M).mem_image_iff.1 hy
      rw [(lowFirst M).run_append]
      exact Fr.run_z_mem _
    · have e : (lowFirst M).image Fr.V0 (ω₁ ++ Fr.z) =
          (lowFirst M).image Finset.univ (Fr.z ++ ω₁ ++ Fr.z) := by
        rw [List.append_assoc, (lowFirst M).image_append, (lowFirst M).image_append,
          (lowFirst M).image_append]; rfl
      rw [e]
      exact Fr.minimal.2 _ hinf
  rw [hωsplit, (lowFirst M).image_append, himg]

/-! ### Values of digit words -/

theorem digitAt_le (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : digitAt β x i ≤ ⌊β⌋₊ := by
  rw [digitAt_eq_dg hβ hx (Nat.lt_succ_self i)]
  exact dg_le (by linarith) (rh_mem hβ hx _).1 (rh_mem hβ hx _).2 _

theorem toLetters_map_val (w : List (Dig β)) : toLetters β (w.map Fin.val) = w := by
  unfold toLetters
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w]
  refine List.map_congr_left fun d _ => ?_
  apply Fin.ext
  simp [digitLetter, Nat.le_of_lt_succ d.isLt]

theorem map_val_toLetters_digitsLF (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) :
    (toLetters β (digitsLF β x m n)).map Fin.val = digitsLF β x m n := by
  refine toLetters_val fun d hd => ?_
  unfold digitsLF at hd
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
  exact digitAt_le hβ hx _

theorem valLF_toLetters_digitsLF (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) :
    valLF β (toLetters β (digitsLF β x m n)) =
      ∑ i ∈ Finset.range n, (digitAt β x (m + i) : ℝ) * β ^ i := by
  unfold valLF
  set w := toLetters β (digitsLF β x m n) with hw
  have hlen : w.length = n := by simp [hw]
  have hval := map_val_toLetters_digitsLF hβ hx m n
  rw [← hw] at hval
  have key : ∀ i : Fin w.length, ((w.get i : ℕ) : ℝ) * β ^ (i : ℕ) =
      (digitAt β x (m + i) : ℝ) * β ^ (i : ℕ) := by
    intro i
    congr 2
    have h1 : (w.map Fin.val)[(i : ℕ)]'(by simp) = (w.get i : ℕ) := by simp
    rw [← h1]
    simp only [hval, digitsLF, List.getElem_map, List.getElem_range]
  rw [Finset.sum_congr rfl fun i _ => key i]
  rw [Fin.sum_univ_eq_sum_range (fun i => (digitAt β x (m + i) : ℝ) * β ^ i), hlen]

theorem Yh_eq_sum (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Yh β x m = ∑ i ∈ Finset.range (topIdx β x m + 1 - m), (digitAt β x (m + i) : ℝ) * β ^ i := by
  have e := reverse_digitsFromTo (β := β) (K := topIdx β x m) (L := m) x
    (by have := le_max_left m (topPlace β x); unfold topIdx; omega)
  rw [← valLF_toLetters_digitsLF hβ hx, valLF_eq_hornerR, map_val_toLetters_digitsLF hβ hx,
    ← e, List.reverse_reverse]
  rfl

theorem sum_digits_eq_Yh (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m n : ℕ)
    (hn : topIdx β x m + 1 - m ≤ n) :
    ∑ i ∈ Finset.range n, (digitAt β x (m + i) : ℝ) * β ^ i = Yh β x m := by
  rw [Yh_eq_sum hβ hx, show n = (topIdx β x m + 1 - m) + (n - (topIdx β x m + 1 - m)) by omega,
    Finset.sum_range_add]
  have : ∀ i ∈ Finset.range (n - (topIdx β x m + 1 - m)),
      (digitAt β x (m + (topIdx β x m + 1 - m + i)) : ℝ) * β ^ (topIdx β x m + 1 - m + i) = 0 := by
    intro i _
    rw [digitAt_eq_zero hβ]
    · simp
    · have := le_max_right m (topPlace β x)
      unfold topIdx; omega
  rw [Finset.sum_eq_zero this, add_zero]

/-- The value of the word above a block of `K` zeros below the place `m` is `β^K Y_m`. -/
theorem valLF_zeros_Yh (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {m K n : ℕ} (hKm : K ≤ m)
    (hzero : ∀ i < K, digitAt β x (m - K + i) = 0) (hn : K + (topIdx β x m + 1 - m) ≤ n) :
    valLF β (toLetters β (digitsLF β x (m - K) n)) = β ^ K * Yh β x m := by
  rw [valLF_toLetters_digitsLF hβ hx, show n = K + (n - K) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun i hi => by rw [hzero i (Finset.mem_range.1 hi)]; simp), zero_add,
    ← sum_digits_eq_Yh hβ hx m (n - K) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show m - K + (K + i) = m + i by omega, pow_add]
  ring

/-- Paper, Appendix E ("We detail the approximation of `V(n)`"), the local formula: when the
digits just below the marker level `m` are `0^K` followed by the reversed frame word (the reset
forced by the box), and the frame word occurs again at the upper reset `R ≥ m`, then `V_L(u)` is
the orbit value at `V₀·w₂` of `A₀^{|w|} Ξ(β^K Y_m(u))` at the state of the low part, and all
words below `m` are greedy digits of the remainder `r = r_m(u)` and of its shifts
`r + I_j β^{−m}`. -/
theorem orbitTable_local (hP : IsPisot β) {M : Automaton (⌊β⌋₊ + 1) S}
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ) (L u : ℕ)
    {K m R : ℕ} (hLm : L + K + Fr.z.length ≤ m) (hmR : m ≤ R)
    (hRtop : R + Fr.z.length ≤ max L (topPlace β (u : ℝ)) + Fintype.card (S → S))
    (hdig : ∀ j (hj : j < (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).length),
      dg β (rh β u m) j = (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).get ⟨j, hj⟩)
    (hz₂ : toLetters β (digitsLF β (u : ℝ) R Fr.z.length) = Fr.z)
    (hinc : ∀ j, rh β ((u + I j : ℕ) : ℝ) m = rh β u m + I j / β ^ m) :
    orbitTable Fr tab I L u =
      Fr.orbitVal ((lowFirst M).image Fr.V0 (toLetters β (digitsLF β (u : ℝ) (R + Fr.z.length)
          (termHeight β S u L + 1 - (R + Fr.z.length)))))
        (tab fun j => toLetters β ((List.range L).map fun i =>
          dg β (rh β u m + I j / β ^ m) (m - L + i)))
        (Fr.A0 (Nat.succ_pos _) ^ (termHeight β S u L + 1 - (m - K)) *
          Fr.xi (Nat.succ_pos _) (β ^ K * Yh β u m))
        ⟨(lowFirst M).run (toLetters β ((List.range (m - K - Fr.z.length - L)).map fun i =>
            dg β (rh β u m) (m - 1 - (L + i))) ++ Fr.z) id, by
          rw [(lowFirst M).run_append]; exact Fr.run_z_mem _⟩ := by
  have hβ : 1 < β := hP.2.1
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  set zl := Fr.z.length with hzl
  set s := m - K - zl with hs
  set ω := (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse) with hω
  have hωlen : ω.length = K + zl := by simp [hω, hzl]
  -- digits below `m` through the remainder
  have hdA : ∀ i, i < m → digitAt β (u : ℝ) i = dg β (rh β u m) (m - 1 - i) := fun i hi =>
    digitAt_eq_dg hβ hu hi
  -- the lower reset
  have hz₁ : toLetters β (digitsLF β (u : ℝ) s zl) = Fr.z := by
    conv_rhs => rw [← toLetters_map_val Fr.z]
    congr 1
    refine List.ext_getElem (by simp [hzl]) fun i h1 h2 => ?_
    simp only [length_digitsLF] at h1
    simp only [digitsLF, List.getElem_map, List.getElem_range]
    rw [hdA _ (by omega)]
    have hj : m - 1 - (s + i) < ω.length := by rw [hωlen]; omega
    rw [hdig _ hj]
    simp only [List.get_eq_getElem, hω]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, List.getElem_reverse, List.length_map, List.getElem_map]
    congr 2
    omega
  have hzero : ∀ i < K, digitAt β (u : ℝ) (m - K + i) = 0 := by
    intro i hi
    rw [hdA _ (by omega)]
    have hj : m - 1 - (m - K + i) < ω.length := by rw [hωlen]; omega
    rw [hdig _ hj]
    simp only [List.get_eq_getElem, hω]
    rw [List.getElem_append_left (by simp; omega)]
    simp
  have hsz : s + zl = m - K := by omega
  rw [orbitTable_two_resets hP Fr tab I L u (s := s) (R := R) (by omega) (by omega) (by omega) hz₁ hz₂]
  have hT : K + (topIdx β (u : ℝ) m + 1 - m) ≤ termHeight β S u L + 1 - (m - K) := by
    have h1 := le_termHeight (β := β) (S := S) u L
    have h2 := topPlace_le_termHeight (β := β) (S := S) u L
    unfold topIdx
    have : m ≤ termHeight β S u L := by unfold termHeight at *; omega
    omega
  have hval : valLF β (toLetters β (digitsLF β (u : ℝ) (s + zl)
      (termHeight β S u L + 1 - (s + zl)))) = β ^ K * Yh β u m := by
    rw [hsz]
    exact valLF_zeros_Yh hβ hu (by omega) hzero hT
  have hlw : (fun j => lowerWord β (u + I j) L) = fun j => toLetters β ((List.range L).map
      fun i => dg β (rh β u m + I j / β ^ m) (m - L + i)) := by
    funext j
    unfold lowerWord
    rw [lowerDigits_eq_dg hβ (Nat.cast_nonneg _) (show L ≤ m by omega)]
    simp only [hinc j]
  have hp : digitsLF β (u : ℝ) L (s - L) = (List.range (m - K - zl - L)).map fun i =>
      dg β (rh β u m) (m - 1 - (L + i)) := by
    unfold digitsLF
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact hdA _ (by omega)
  rw [hval, hlw, hsz]
  congr 2
  · rw [hp]

end

end GelfondSarnak.Pisot
