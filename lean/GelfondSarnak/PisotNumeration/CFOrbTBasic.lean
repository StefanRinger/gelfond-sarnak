import GelfondSarnak.Pisot.Represent
import GelfondSarnak.PisotNumeration.CTermTerminal

/-!
# Frame and digit lemmas for Lemma `c:finite-tail`

Paper, Lemma `c:finite-tail` ("Finite tail information"), Lemma `c:frame-quotient` and Lemma
`c:quotient-lift` (`c:high-lift`).

## Invariance of orbit values under high zeros

The orbit expectation is determined by the terminal minimal image, the class of the padded word
above the reset, the state at the reset and the terminal cut `W₁` "with sufficiently many high
zeros". Appending high zeros to the padded word above the reset does not change the orbit
value, provided the table ignores the zero map (the cylinder machine ignores leading zeros).
For a minimal image `U` and the word `0^m`, put `τ = g(U, 0^m) ∈ G`. Then
`g(V₀, w0^m) = τ g(V₀, w)` (cocycle rule), and on `V₀` the frame map of the image `U' = U·0^m` is
`f_{U'} = δ_{0^m} f_U τ⁻¹` (`cfOrbT_frameMap_image_zeros`). Since `K` is normal in `G`,
`k ↦ τ⁻¹kτ` permutes `K`, which gives the invariance (`cfOrbT_orbitVal_append_zeros`).
`cfOrbT_cylTable_run_zeros`: the cylinder table ignores the zero map of the low-first machine.

## Digit words

* `cfOrbT_Yh_split`: `Y_{j₀} = ∑_{j₀ ≤ i < ℓ} e_i β^{i−j₀} + β^{ℓ−j₀} Y_ℓ` (the argument of `Ξ` in
  (c:finite-tail-formula));
* `cfOrbT_valLF_digitsLF_eq_Yh`: the value of the word above the reset up to a terminal cut
  above the leading place is `Y_{j₀}`;
* `cfOrbT_legalLF_digitsLF`, `cfOrbT_padded_digitsLF`, `cfOrbT_toLetters_digitsLF_zero`:
  greedy digit words are legal, padded below a terminal cut with `g₀` high zeros, and zero
  above the leading place;
* `cfOrbT_le_topPlace`: a marker at `ℓ` (remainder `r_ℓ > v₀/2`) forces the leading place to be
  at least `ℓ − N` when `β^N > 2/v₀` (so the reset end lies well below the terminal cut);
* `cfOrbT_digitAt_add`: below a marker, the digits of `(v + j)/c` are read from the shifted
  remainder `r_ℓ + jβ^{−ℓ}/c` when it stays below every cap.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

section Frame

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

/-- On `V₀` the frame map of `U·0^m` is `δ_{0^m} f_U τ⁻¹` for `τ = g(U, 0^m)`. -/
theorem cfOrbT_frameMap_image_zeros (hβ : 0 < β) (hq : 0 < q) (F : PisotFrame N β)
    {U : Finset Q} (hU : MinImage N β U) (m : ℕ) (x : F.V0) :
    F.frameMap (N.image U (zeros hq m)) x =
      N.run (zeros hq m) (F.frameMap U ((F.toPerm (F.gAct U (zeros hq m)))⁻¹ x : F.V0)) := by
  have hz := fullLegal_zeros hβ hq m
  obtain ⟨hU', -⟩ := minImage_image hU hz
  set τ := F.toPerm (F.gAct U (zeros hq m)) with hτ
  set x' : F.V0 := τ⁻¹ x with hx'
  obtain ⟨h1, -⟩ := F.frameMap_spec hU x'.2
  have hτx : ((τ x' : F.V0) : Q) = x := by simp [hx']
  rw [hτ, F.toPerm_gAct_apply hU hz] at hτx
  unfold PisotFrame.gAct at hτx
  rw [← hτx]
  exact F.frameMap_run hU' (N.run_mem_image _ h1)

/-- Conjugation by an element of `G` permutes `K`. -/
def cfOrbT_conjEquiv (F : PisotFrame N β) {τ : Equiv.Perm F.V0}
    (hτ : τ ∈ F.frameGroup) : F.frameK ≃ F.frameK where
  toFun k := ⟨τ⁻¹ * (k : Equiv.Perm F.V0) * τ, by
    have := F.conj_mem_frameK (F.frameGroup.inv_mem hτ) k.2
    rwa [inv_inv] at this⟩
  invFun k := ⟨τ * (k : Equiv.Perm F.V0) * τ⁻¹, F.conj_mem_frameK hτ k.2⟩
  left_inv k := by
    apply Subtype.ext
    simp only
    group
  right_inv k := by
    apply Subtype.ext
    simp only
    group

/-- Paper: c:finite-tail (independence of the common terminal cut). If the table ignores the
zero map `δ_{0^m}`, appending `m` high zeros to the full-type word `w` above the reset changes
neither the orbit value at the terminal image nor its class argument. -/
theorem cfOrbT_orbitVal_append_zeros (hP : IsPisot β) (hq : 0 < q) (F : PisotFrame N β)
    {w : List (Fin q)} (hw : FullLegal β w) (m : ℕ) (T : Q → ℂ)
    (hT : ∀ x, T (N.run (zeros hq m) x) = T x) (y : F.V0) :
    F.orbitVal (N.image F.V0 (w ++ zeros hq m)) T (F.cls F.V0 (w ++ zeros hq m)) y =
      F.orbitVal (N.image F.V0 w) T (F.cls F.V0 w) y := by
  classical
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have hz := fullLegal_zeros hβ0 hq m
  obtain ⟨hU, -⟩ := minImage_image F.V0_minImage hw
  have hσ := F.toPerm_gAct_mem F.V0_minImage hw
  have hτ := F.toPerm_gAct_mem hU hz
  have hσ' := F.toPerm_gAct_mem F.V0_minImage (hw.append hz)
  have happ := F.toPerm_gAct_append F.V0_minImage hw hz
  unfold PisotFrame.cls
  rw [F.orbitVal_qcls _ _ hσ', F.orbitVal_qcls _ _ hσ]
  congr 1
  rw [N.image_append, happ]
  set U := N.image F.V0 w with hUdef
  set τ := F.toPerm (F.gAct U (zeros hq m)) with hτdef
  set σ := F.toPerm (F.gAct F.V0 w) with hσdef
  refine Fintype.sum_equiv (cfOrbT_conjEquiv F hτ) _ _ fun k => ?_
  rw [cfOrbT_frameMap_image_zeros hβ0 hq F hU m, hT]
  congr 2

end Frame

section Cylinder

variable {β : ℝ} {S : Type}

/-- A machine whose zero fixes the initial state ignores any number of zeros. -/
theorem cfOrbT_run_replicate_zero {q : ℕ} (hq : 0 < q) (M : Automaton q S)
    (h0 : M.step ⟨0, hq⟩ M.initial = M.initial) (m : ℕ) :
    M.run (zeros hq m) M.initial = M.initial := by
  induction m with
  | zero => rfl
  | succ m ih => rw [zeros_succ, Automaton.run_cons, h0, ih]

/-- The cylinder table ignores the zero map of the low-first machine (leading zeros of the
high-first machine `M`). -/
theorem cfOrbT_cylTable_run_zeros (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) {h₀ : ℕ}
    (Φ : (Fin h₀ → ℂ) → ℂ) (h0 : M.step 0 M.initial = M.initial) (lw : Fin h₀ → List (Dig β))
    (m : ℕ) (X : S → S) :
    cylTable M o Φ lw ((lowFirst M).run (zeros (Nat.succ_pos _) m) X) = cylTable M o Φ lw X := by
  unfold cylTable
  rw [lowFirst_run]
  have h0' : M.step ⟨0, Nat.succ_pos _⟩ M.initial = M.initial := h0
  have hrev : (zeros (Nat.succ_pos ⌊β⌋₊) m).reverse = zeros (Nat.succ_pos _) m := by
    unfold zeros; exact List.reverse_replicate
  rw [hrev, cfOrbT_run_replicate_zero _ M h0' m]

end Cylinder

section Digits

variable {β : ℝ}

/-- `Y_j = ∑_{j ≤ i < ℓ} e_i β^{i−j} + β^{ℓ−j} Y_ℓ` for `j ≤ ℓ`. -/
theorem cfOrbT_Yh_split (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {j l : ℕ} (hjl : j ≤ l) :
    Yh β x j = ∑ i ∈ Finset.range (l - j), (digitAt β x (j + i) : ℝ) * β ^ i +
      β ^ (l - j) * Yh β x l := by
  have h1 := le_max_left l (topPlace β x)
  have h2 := le_max_right l (topPlace β x)
  have h3 := le_max_left j (topPlace β x)
  have h4 := max_le (hjl.trans h1) h2
  rw [← sum_digits_eq_Yh hβ hx l (topIdx β x l + 1 - l) le_rfl,
    ← sum_digits_eq_Yh hβ hx j ((l - j) + (topIdx β x l + 1 - l))
      (by unfold topIdx at *; omega), Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show j + (l - j + i) = l + i by omega, pow_add]
  ring

/-- The value of the word above `j` up to a terminal cut `W` above the leading place is `Y_j`. -/
theorem cfOrbT_valLF_digitsLF_eq_Yh (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {j W : ℕ} (hjW : j < W)
    (htp : topPlace β x < W) :
    valLF β (toLetters β (digitsLF β x j (W - j))) = Yh β x j := by
  rw [valLF_toLetters_digitsLF hβ hx]
  exact sum_digits_eq_Yh hβ hx j (W - j) (by unfold topIdx; omega)

/-- Greedy digit words below a cut above the leading place are legal (low first). -/
theorem cfOrbT_legalLF_digitsLF (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m n : ℕ)
    (htp : topPlace β x ≤ m + n) : LegalLF β (toLetters β (digitsLF β x m n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold LegalLF Legal
    simp [digitsLF, toLetters, LegalFrom]
  · unfold LegalLF
    rw [map_val_toLetters_digitsLF hβ hx,
      show digitsLF β x m n = digitsLF β x m (m + n - 1 + 1 - m) by congr 1; omega,
      ← reverse_digitsFromTo x (by omega), List.reverse_reverse]
    exact legal_digitsFromTo hβ hx (by omega)
      ((lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (by omega)))

/-- A digit word whose top `g₀` places lie above the leading place is padded. -/
theorem cfOrbT_padded_digitsLF (hβ : 1 < β) (x : ℝ) {m n : ℕ} (hg : g0 β ≤ n)
    (htp : topPlace β x + g0 β ≤ m + n) : Padded β (toLetters β (digitsLF β x m n)) := by
  refine ⟨by simpa using hg, fun d hd => ?_⟩
  rw [length_toLetters, length_digitsLF] at hd
  have hsplit : n = (n - g0 β) + g0 β := by omega
  rw [hsplit, digitsLF_add, toLetters_append, List.drop_left' (by simp)] at hd
  unfold toLetters digitsLF at hd
  rw [List.map_map, List.mem_map] at hd
  obtain ⟨i, hi, rfl⟩ := hd
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  rw [digitAt_eq_zero hβ (by omega)]
  simp [digitLetter]

/-- Above the leading place the digit word is the zero word. -/
theorem cfOrbT_toLetters_digitsLF_zero (hβ : 1 < β) (x : ℝ) {m : ℕ} (htp : topPlace β x ≤ m)
    (n : ℕ) : toLetters β (digitsLF β x m n) = zeros (Nat.succ_pos ⌊β⌋₊) n := by
  unfold toLetters digitsLF zeros
  rw [List.map_map, List.eq_replicate_iff]
  refine ⟨by simp, fun d hd => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
  simp only [Function.comp_apply]
  rw [digitAt_eq_zero hβ (show topPlace β x ≤ m + i by omega)]
  apply Fin.ext
  simp [digitLetter]

/-- A remainder `r_ℓ(x) > v₀/2` forces `ℓ ≤ topPlace(x) + N` when `β^N > 2/v₀`. -/
theorem cfOrbT_le_topPlace (hβ : 1 < β) {x : ℝ} {l N : ℕ} {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hN : 2 / v₀ < β ^ N) (hr : v₀ / 2 < rh β x l) : l ≤ topPlace β x + N := by
  by_contra h
  push Not at h
  have hβ0 : 0 < β := by linarith
  have hY : 0 ≤ Yh β x l := hornerR_nonneg hβ0.le _
  have hpl : 0 < β ^ l := pow_pos hβ0 _
  have hxl : v₀ / 2 * β ^ l < x := by
    have h1 : v₀ / 2 < x / β ^ l := by unfold rh at hr; linarith
    rwa [lt_div_iff₀ hpl] at h1
  have hxt : x < β ^ topPlace β x := lt_pow_topPlace hβ x
  have hle : β ^ (topPlace β x + N) ≤ β ^ l := pow_le_pow_right₀ hβ.le h.le
  have hpt : 0 < β ^ topPlace β x := pow_pos hβ0 _
  rw [pow_add] at hle
  have h2 : v₀ / 2 * (β ^ topPlace β x * β ^ N) < β ^ topPlace β x := by
    calc v₀ / 2 * (β ^ topPlace β x * β ^ N) ≤ v₀ / 2 * β ^ l :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ < x := hxl
      _ < β ^ topPlace β x := hxt
  have h3 : v₀ / 2 * β ^ N < 1 := by
    have : v₀ / 2 * β ^ N * β ^ topPlace β x < 1 * β ^ topPlace β x := by linarith
    exact lt_of_mul_lt_mul_right this hpt.le
  rw [div_lt_iff₀ hv₀] at hN
  linarith

/-- Below a marker the digits of `(v + j)/c` are those of the shifted remainder
`r_ℓ + jβ^{−ℓ}/c`, when the latter stays below every cap. -/
theorem cfOrbT_digitAt_add (hβ : 1 < β) {c : ℝ} (hc : 0 < c) {cmin : ℝ}
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {v j l : ℕ}
    (h : rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l) < cmin) {i : ℕ} (hi : i < l) :
    digitAt β (((v + j : ℕ) : ℝ) / c) i =
      dg β (rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l)) (l - 1 - i) := by
  have hx : 0 ≤ (v : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
  have hδ : (0 : ℝ) ≤ (j : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
  have e1 : (j : ℝ) / c / β ^ l = (j : ℝ) / (c * β ^ l) := by rw [div_div]
  have e2 : (v : ℝ) / c + (j : ℝ) / c = (((v + j : ℕ) : ℝ) / c) := by push_cast; ring
  obtain ⟨-, hr⟩ := cterm_digits_add hβ hx hδ hcmin (l := l) (by rw [e1]; exact h)
  rw [e2, e1] at hr
  rw [digitAt_eq_dg hβ (div_nonneg (Nat.cast_nonneg _) hc.le) hi, hr]

end Digits

end GelfondSarnak.PisotNumeration
