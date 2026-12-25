import GelfondSarnak.Automata.TwoSlopes
import GelfondSarnak.Morphic.CenteredMain

/-!
# `d:integral-centering` from `b:two-slopes`

Paper, proof of Lemma `d:integral-pair` (Appendix E), equation `d:integral-centering`:
"Let `Q = K^W` be the least power greater than `(C'+D+1)L`. Expand the two readouts into the
finite matrix entries of the fixed low-first graph. At minimal exits the complement of the orbit
projection gives the centered entry; at nonminimal exits use the terminal difference row.
Normality makes this true with all prescribed zero padding. Apply Lemma `b:two-slopes` in cube
dimension two with one factor of slope `q`, centered, and one of slope `p`. Translation of the
circle puts the sole centered offset at zero; the other offset is unrestricted. … Every Fourier
coefficient of `B` is `O(Q^{-ζ/2})`. … Apply the completion argument in the proof of
Corollary `b:aut-progressions` … It bounds the sum by `O(Q^{1-ζ/2}(1 + log Q))`."

We carry this out on the finite grid `Z/QZ` (where the translation is by `q⁻¹ r`, `q` being a
unit modulo `Q`): `IntegralCentering` follows from `TwoSlopesGrid` (the grid form of
`b:two-slopes`, `Automata/TwoSlopes.lean`). Ingredients: the one-window centred expansion of
`LambertDigits` (`naturalDifference_eq_fullCenteredWindow`), the ordinary expansion of a readout by
transition indicators, translation invariance of Fourier moduli, the Fourier–correlation
inequality `normalizedGridFourier_norm_sq_le` and the completion bound
`norm_grid_progression_sum_le`. Here `Q` is the least power `≥ C'L`, which suffices.
-/

set_option autoImplicit false

open MeasureTheory ComplexConjugate

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-- Translating the argument multiplies the discrete Fourier transform by a character. -/
theorem dft_translate {Q : ℕ} [NeZero Q] (g : ZMod Q → ℂ) (t k : ZMod Q) :
    ZMod.dft (fun j => g (j + t)) k = (ZMod.stdAddChar (t * k) : ℂ) * ZMod.dft g k := by
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun j => ?_)
  simp only [Equiv.coe_addRight, smul_eq_mul]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- Translation does not change the moduli of the normalized grid Fourier coefficients. -/
theorem norm_normalizedGridFourier_of_translate {Q : ℕ} [NeZero Q] (f g : ZMod Q → ℂ)
    (t : ZMod Q) (h : ∀ x, f x = g (x + t)) (ξ : ZMod Q) :
    ‖normalizedGridFourier f ξ‖ = ‖normalizedGridFourier g ξ‖ := by
  have hf : f = fun x => g (x + t) := funext h
  subst hf
  simp only [normalizedGridFourier, dft_translate, norm_mul]
  rw [show ‖(ZMod.stdAddChar (t * ξ) : ℂ)‖ = 1 by
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]]
  ring

section Pairs

variable {K : ℕ} (hK : 2 ≤ K) {S : Type} [Fintype S] [DecidableEq S] (M : Automaton K S)

/-- The grid table of a pair: centred entry at slope `c` and offset `r` times the conjugated
ordinary entry at slope `d` and offset `r'`, both entering at the initial tracked pair. -/
def pairTable (W c d r r' : ℕ) (o o' : Automaton.ImageState (S := S)) (x : ZMod (K ^ W)) : ℂ :=
  (M.resetFrame (by omega)).windowEntryTable hK true 0 M.tracked.initial o W
      ((c : ZMod (K ^ W)) * x + r).val *
    (M.resetFrame (by omega)).windowEntryTable hK false 1 M.tracked.initial o' W
      ((d : ZMod (K ^ W)) * x + r').val

/-- Paper, proof of `d:integral-pair`: from `b:two-slopes` (translated to offset zero) every
Fourier coefficient of a pair table is `O(Q^{-ζ/2})`. -/
theorem pair_fourier (c d : ℕ) (ζ C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hb : TwoSlopesBound hK M c d ζ C₀)
    (hcop : Nat.Coprime c K) (W : ℕ) [NeZero (K ^ W)] (o o' : Automaton.ImageState (S := S))
    (r r' : ℕ) (ξ : ZMod (K ^ W)) :
    ‖normalizedGridFourier (pairTable hK M W c d r r' o o') ξ‖ ≤
      Real.sqrt C₀ * ((K : ℝ) ^ W) ^ (-(ζ / 2)) := by
  have hcW : Nat.Coprime c (K ^ W) := Nat.Coprime.pow_right W hcop
  obtain ⟨t, hct⟩ : ∃ t : ZMod (K ^ W), (c : ZMod (K ^ W)) * t = r := by
    refine ⟨(((ZMod.unitOfCoprime c hcW)⁻¹ : (ZMod (K ^ W))ˣ) : ZMod (K ^ W)) * r, ?_⟩
    rw [← mul_assoc]
    have hu : (c : ZMod (K ^ W)) = ((ZMod.unitOfCoprime c hcW : (ZMod (K ^ W))ˣ) : ZMod (K ^ W)) :=
      (ZMod.coe_unitOfCoprime c hcW).symm
    rw [hu, Units.mul_inv, one_mul]
  have hinit : M.HasImageHistory M.tracked.initial := ⟨[], M.image_nil Finset.univ⟩
  have htr := norm_normalizedGridFourier_of_translate (pairTable hK M W c d r r' o o')
    (fun y : ZMod (K ^ W) =>
      (M.resetFrame (by omega)).windowEntryTable hK true 0 M.tracked.initial o W
          ((c : ZMod (K ^ W)) * y).val *
        (M.resetFrame (by omega)).windowEntryTable hK false 1 M.tracked.initial o' W
          ((d : ZMod (K ^ W)) * y + ((r' : ZMod (K ^ W)) - (d : ZMod (K ^ W)) * t)).val) t
    (fun x => by
      have h1 : (c : ZMod (K ^ W)) * (x + t) = c * x + r := by rw [mul_add, hct]
      have h2 : (d : ZMod (K ^ W)) * (x + t) + ((r' : ZMod (K ^ W)) - (d : ZMod (K ^ W)) * t) =
          d * x + r' := by ring
      simp only [pairTable]
      rw [h1, h2]) ξ
  rw [htr]
  have hgb : ∀ y : ZMod (K ^ W), ‖(M.resetFrame (by omega)).windowEntryTable hK true 0
      M.tracked.initial o W ((c : ZMod (K ^ W)) * y).val *
        (M.resetFrame (by omega)).windowEntryTable hK false 1 M.tracked.initial o' W
          ((d : ZMod (K ^ W)) * y + ((r' : ZMod (K ^ W)) - (d : ZMod (K ^ W)) * t)).val‖ ≤ 1 := by
    intro y
    rw [norm_mul]
    exact mul_le_one₀ ((M.resetFrame (by omega)).norm_windowEntryTable_le_one hK _ _ _ _ _ _)
      (norm_nonneg _) ((M.resetFrame (by omega)).norm_windowEntryTable_le_one hK _ _ _ _ _ _)
  have hsq := (normalizedGridFourier_norm_sq_le _ hgb ξ).trans
    (hb W false 1 M.tracked.initial o M.tracked.initial o' hinit hinit
      ((r' : ZMod (K ^ W)) - (d : ZMod (K ^ W)) * t))
  have hroot := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hC₀, Real.sqrt_eq_rpow (((K : ℝ) ^ W) ^ (-ζ)),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ W)] at hroot
  rw [show -ζ * (1 / (2 : ℝ)) = -(ζ / 2) by ring] at hroot
  exact hroot

/-- Paper, proof of `d:integral-pair`: the readout minus its orbit average expands into
centred entries of the full window ("at minimal exits the complement of the orbit projection
gives the centered entry; at nonminimal exits use the terminal difference row"). -/
theorem centered_expansion (Φ : S → ℂ) (hΦ : ∀ s, Φ (M.step ⟨0, by omega⟩ s) = Φ s)
    (W n : ℕ) (hn : n < K ^ W) :
    M.lsdOutput hK Φ n - rowMean hK M Φ n =
      2 * ∑ o : Automaton.ImageState (S := S),
        (M.resetFrame (by omega)).windowEntryTable hK true 0 M.tracked.initial o W n *
          (M.resetFrame (by omega)).selectedComparisonBoundaryRow hK ⟨0, by omega⟩
            (rowOut Φ) Subtype.val [] o := by
  have h := (M.resetFrame (by omega)).naturalDifference_eq_fullCenteredWindow hK (rowOut Φ)
    Subtype.val (rowOut_zero hK M Φ hΦ) W n hn
  rw [rowMean_eq_expectation hK M Φ n]
  exact h

/-- Paper, proof of `d:integral-pair`: the conjugated readout expands into conjugated
ordinary entries (transition indicators) of the full window. -/
theorem ordinary_expansion (Φ : S → ℂ) (hΦ : ∀ s, Φ (M.step ⟨0, by omega⟩ s) = Φ s)
    (W n : ℕ) (hn : n < K ^ W) :
    conj (M.lsdOutput hK Φ n) =
      ∑ o : Automaton.ImageState (S := S),
        (M.resetFrame (by omega)).windowEntryTable hK false 1 M.tracked.initial o W n *
          conj (Φ o.val.2) := by
  have h := M.output_fixedLSDWord_eq_lsdOutput hK (rowOut Φ) (rowOut_zero hK M Φ hΦ) W n hn
  have h1 : M.lsdOutput hK Φ n = Φ (M.run (fixedLSDWord (q := K) (by omega) W n) M.initial) :=
    (congrArg Subtype.val h).symm
  rw [h1, Finset.sum_eq_single (M.tracked.run (fixedLSDWord (q := K) (by omega) W n)
    M.tracked.initial)]
  · simp only [ResetFrame.windowEntryTable, conjugatePow, Bool.false_eq_true, ite_false,
      Automaton.ordinaryWindowEntry_eq_indicator, if_true, map_one, one_mul, M.tracked_run]
    rfl
  · intro b _ hb
    simp only [ResetFrame.windowEntryTable, conjugatePow, Bool.false_eq_true, ite_false,
      Automaton.ordinaryWindowEntry_eq_indicator, if_neg (Ne.symm hb), map_zero,
      zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Product of the two expansions. -/
theorem term_expansion (Φ Φ' : S → ℂ) (hΦ : ∀ s, Φ (M.step ⟨0, by omega⟩ s) = Φ s)
    (hΦ' : ∀ s, Φ' (M.step ⟨0, by omega⟩ s) = Φ' s) (W n n' : ℕ) (hn : n < K ^ W)
    (hn' : n' < K ^ W) :
    (M.lsdOutput hK Φ n - rowMean hK M Φ n) * conj (M.lsdOutput hK Φ' n') =
      2 * ∑ o : Automaton.ImageState (S := S), ∑ o' : Automaton.ImageState (S := S),
        ((M.resetFrame (by omega)).selectedComparisonBoundaryRow hK ⟨0, by omega⟩
            (rowOut Φ) Subtype.val [] o * conj (Φ' o'.val.2)) *
          ((M.resetFrame (by omega)).windowEntryTable hK true 0 M.tracked.initial o W n *
            (M.resetFrame (by omega)).windowEntryTable hK false 1 M.tracked.initial o' W n') := by
  rw [centered_expansion hK M Φ hΦ W n hn, ordinary_expansion hK M Φ' hΦ' W n' hn', mul_assoc,
    Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun o _ => Finset.sum_congr rfl (fun o' _ => by ring))

end Pairs

/-- Real-variable bookkeeping: `Q^{1-ζ'} ≤ (K C') L^{1-γ}` for `Q ≤ K C' L`, `γ ≤ ζ'`. -/
theorem rpow_budget (Q K C' L γ ζ' : ℝ) (hQ1 : 1 ≤ Q) (hQ : Q ≤ K * (C' * L))
    (hKC : 1 ≤ K * C') (hL : 1 ≤ L) (hγ0 : 0 ≤ γ) (hγ : γ ≤ ζ') (hγ1 : γ ≤ 1 / 2) :
    Q ^ (1 - ζ') ≤ (K * C') * L ^ (1 - γ) := by
  have h1 : Q ^ (1 - ζ') ≤ Q ^ (1 - γ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have h2 : Q ^ (1 - γ) ≤ (K * (C' * L)) ^ (1 - γ) :=
    Real.rpow_le_rpow (by linarith) hQ (by linarith)
  have h3 : (K * (C' * L)) ^ (1 - γ) = (K * C') ^ (1 - γ) * L ^ (1 - γ) := by
    rw [← mul_assoc, Real.mul_rpow (by linarith) (by linarith)]
  have h4 : (K * C') ^ (1 - γ) ≤ K * C' := by
    calc (K * C') ^ (1 - γ) ≤ (K * C') ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hKC (by linarith)
      _ = K * C' := Real.rpow_one _
  have h5 : 0 ≤ L ^ (1 - γ) := Real.rpow_nonneg (by linarith) _
  calc Q ^ (1 - ζ') ≤ (K * C') ^ (1 - γ) * L ^ (1 - γ) := h3 ▸ h1.trans h2
    _ ≤ (K * C') * L ^ (1 - γ) := mul_le_mul_of_nonneg_right h4 h5

/-- Elementary facts about the primes `p₀ < p < q` used in `integralCentering_of`. -/
theorem slope_facts (K p₀ p q : ℕ) (hK : 2 ≤ K) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : max p₀ K < p) (hpq : p < q) :
    Nat.Coprime q K ∧ Nat.Coprime p K ∧ Nat.Coprime q p ∧
      (∀ l : ℕ, l.Prime → l ∣ q → p₀ < l) := by
  have hpK : K < p := lt_of_le_of_lt (le_max_right _ _) hp₀
  have hp₀' : p₀ < p := lt_of_le_of_lt (le_max_left _ _) hp₀
  refine ⟨(Nat.Prime.coprime_iff_not_dvd hq).mpr (fun h => ?_),
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => ?_),
    (Nat.coprime_primes hq hp).mpr (by omega), fun l hl hlq => ?_⟩
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · rcases (Nat.Prime.eq_one_or_self_of_dvd hq l hlq) with h | h
    · exact absurd h hl.one_lt.ne'
    · omega

/-- Two-fold sum of products with unit coefficients. -/
theorem double_sum_bound {ι : Type} [Fintype ι] (a s : ι → ι → ℂ) (B : ℝ)
    (ha : ∀ i j, ‖a i j‖ ≤ 1) (hs : ∀ i j, ‖s i j‖ ≤ B) :
    ‖2 * ∑ i, ∑ j, a i j * s i j‖ ≤ 2 * (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * B := by
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h1 : ‖∑ i, ∑ j, a i j * s i j‖ ≤ ∑ _i : ι, ∑ _j : ι, B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [norm_mul]
    calc ‖a i j‖ * ‖s i j‖ ≤ 1 * B :=
          mul_le_mul (ha i j) (hs i j) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  nlinarith

/-- `a m + r < H` from `a L + r ≤ H` and `m < L`, `1 ≤ a`. -/
theorem prog_lt (a m L r H : ℕ) (ha : 1 ≤ a) (hm : m < L) (h : a * L + r ≤ H) :
    a * m + r < H := by
  have : a * m < a * L := Nat.mul_lt_mul_of_pos_left hm (by omega)
  omega

/-- Paper, proof of Lemma `d:integral-pair`, equation `d:integral-centering`, proved from
`b:two-slopes` (`TwoSlopesGrid`) as in the paper: expansion of the two readouts into the
entries of the low-first graph, `b:two-slopes` in cube dimension two for the slopes `q > p`
(translated to centred offset zero), the Fourier–correlation inequality and the completion
argument of `b:aut-progressions`. The threshold is `max p₀ K` (primes above the base are prime
to it). -/
theorem integralCentering_of (hT : TwoSlopesGrid) : IntegralCentering := by
  intro K hK S _ _ M
  obtain ⟨p₀, hp₀⟩ := hT K hK S M
  refine ⟨max p₀ K, fun D hD p q hp hq hp₀p hpq C' => ?_⟩
  obtain ⟨hqK, hpK, hqp, hfac⟩ := slope_facts K p₀ p q hK hp hq hp₀p hpq
  obtain ⟨ζ, C₀, hζ, hC₀, hb⟩ := hp₀ q p hpq hp.one_lt.le hqK hpK hqp hfac
  refine ⟨min (ζ / 2 / 2) (1 / 2),
    2 * (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
      (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
      (72 * Real.sqrt C₀ * (1 + (ζ / 2 / 2)⁻¹)) * ((K : ℝ) * C'),
    lt_min (by positivity) (by norm_num), by positivity, ?_⟩
  intro L r r' Φ Φ' hΦb hΦ'b hΦ hΦ' hL1 hL2
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · subst hL0
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  have hqpos : 0 < q := hq.pos
  have hLq : L ≤ D * q * L := Nat.le_mul_of_pos_left L (Nat.mul_pos (by omega) hqpos)
  have hH : 1 ≤ C' * L := by omega
  have hDL : D * L + 0 ≤ C' * L := by
    have : D ≤ D * q := Nat.le_mul_of_pos_right D hqpos
    have := Nat.mul_le_mul_right L this
    omega
  obtain ⟨hHQ, hQH⟩ := clog_facts K (C' * L) hK hH
  set W := Nat.clog K (C' * L) with hW
  letI : NeZero (K ^ W) := ⟨pow_ne_zero _ (by omega)⟩
  have hnq : ∀ m < L, D * q * m + r < K ^ W := fun m hm =>
    lt_of_lt_of_le (prog_lt (D * q) m L r (C' * L) (Nat.mul_pos (by omega) hqpos) hm hL1) hHQ
  have hnp : ∀ m < L, D * p * m + r' < K ^ W := fun m hm =>
    lt_of_lt_of_le (prog_lt (D * p) m L r' (C' * L)
      (Nat.mul_pos (by omega) hp.pos) hm hL2) hHQ
  have hn0 : ∀ m < L, 0 + D * m < K ^ W := fun m hm => by
    have := lt_of_lt_of_le (prog_lt D m L 0 (C' * L) hD hm hDL) hHQ
    omega
  -- the bound for one pair of entries
  have hpair : ∀ o o' : Automaton.ImageState (S := S),
      ‖∑ m ∈ Finset.range L,
        (M.resetFrame (by omega)).windowEntryTable hK true 0 M.tracked.initial o W
            (D * q * m + r) *
          (M.resetFrame (by omega)).windowEntryTable hK false 1 M.tracked.initial o' W
            (D * p * m + r')‖ ≤
        (72 * Real.sqrt C₀ * (1 + (ζ / 2 / 2)⁻¹)) * ((K ^ W : ℕ) : ℝ) ^ (1 - ζ / 2 / 2) := by
    intro o o'
    have h := norm_grid_progression_sum_le (pairTable hK M W q p r r' o o') (ζ / 2)
      (Real.sqrt C₀) (by positivity) (Real.sqrt_nonneg _)
      (fun ξ => by
        simpa only [Nat.cast_pow] using pair_fourier hK M q p ζ C₀ hC₀ hb hqK W o o' r r' ξ)
      0 D L (by omega) hn0
    refine le_of_eq_of_le ?_ h
    congr 1
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' := Finset.mem_range.mp hm
    have e1 : ((q : ZMod (K ^ W)) * ((0 + D * m : ℕ) : ZMod (K ^ W)) + (r : ZMod (K ^ W))).val =
        D * q * m + r := by
      rw [show (q : ZMod (K ^ W)) * ((0 + D * m : ℕ) : ZMod (K ^ W)) + (r : ZMod (K ^ W)) =
          ((D * q * m + r : ℕ) : ZMod (K ^ W)) by push_cast; ring]
      exact ZMod.val_natCast_of_lt (hnq m hm')
    have e2 : ((p : ZMod (K ^ W)) * ((0 + D * m : ℕ) : ZMod (K ^ W)) + (r' : ZMod (K ^ W))).val =
        D * p * m + r' := by
      rw [show (p : ZMod (K ^ W)) * ((0 + D * m : ℕ) : ZMod (K ^ W)) + (r' : ZMod (K ^ W)) =
          ((D * p * m + r' : ℕ) : ZMod (K ^ W)) by push_cast; ring]
      exact ZMod.val_natCast_of_lt (hnp m hm')
    rw [pairTable, e1, e2]
  -- expansion of the whole sum
  have hexp : ∑ m ∈ Finset.range L,
      (M.lsdOutput hK Φ (D * q * m + r) - rowMean hK M Φ (D * q * m + r)) *
        conj (M.lsdOutput hK Φ' (D * p * m + r')) =
      2 * ∑ o : Automaton.ImageState (S := S), ∑ o' : Automaton.ImageState (S := S),
        ((M.resetFrame (by omega)).selectedComparisonBoundaryRow hK ⟨0, by omega⟩
            (rowOut Φ) Subtype.val [] o * conj (Φ' o'.val.2)) *
          ∑ m ∈ Finset.range L,
            (M.resetFrame (by omega)).windowEntryTable hK true 0 M.tracked.initial o W
                (D * q * m + r) *
              (M.resetFrame (by omega)).windowEntryTable hK false 1 M.tracked.initial o' W
                (D * p * m + r') := by
    refine (Finset.sum_congr rfl (fun m hm => term_expansion hK M Φ Φ' hΦ hΦ' W _ _
      (hnq m (Finset.mem_range.mp hm)) (hnp m (Finset.mem_range.mp hm)))).trans ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o' _ => ?_)
    rw [Finset.mul_sum]
  rw [hexp]
  have hcoef : ∀ o o' : Automaton.ImageState (S := S),
      ‖(M.resetFrame (by omega)).selectedComparisonBoundaryRow hK ⟨0, by omega⟩
          (rowOut Φ) Subtype.val [] o * conj (Φ' o'.val.2)‖ ≤ 1 := by
    intro o o'
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ ((M.resetFrame (by omega)).norm_selectedComparisonBoundaryRow_le_one hK
      ⟨0, by omega⟩ (rowOut Φ) Subtype.val (fun a => by
        obtain ⟨v, hv⟩ := a
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
        exact hΦb x) [] o) (norm_nonneg _) (hΦ'b _)
  refine (double_sum_bound _ _ _ hcoef hpair).trans ?_
  have hC'1 : 1 ≤ C' := by
    rcases Nat.eq_zero_or_pos C' with h | h
    · subst h; omega
    · exact h
  have hbudget := rpow_budget ((K ^ W : ℕ) : ℝ) K C' L (min (ζ / 2 / 2) (1 / 2)) (ζ / 2 / 2)
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
    (by exact_mod_cast hQH)
    (by
      have : (1 : ℝ) ≤ (C' : ℝ) := by exact_mod_cast hC'1
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      nlinarith)
    (by exact_mod_cast hL0)
    (le_min (by positivity) (by norm_num)) (min_le_left _ _) (min_le_right _ _)
  have hA : 0 ≤ 2 * (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
      (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
      (72 * Real.sqrt C₀ * (1 + (ζ / 2 / 2)⁻¹)) := by positivity
  calc _ = 2 * (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
        (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
        (72 * Real.sqrt C₀ * (1 + (ζ / 2 / 2)⁻¹)) * ((K ^ W : ℕ) : ℝ) ^ (1 - ζ / 2 / 2) := by
        ring
    _ ≤ 2 * (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
        (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
        (72 * Real.sqrt C₀ * (1 + (ζ / 2 / 2)⁻¹)) *
          (((K : ℝ) * C') * (L : ℝ) ^ (1 - min (ζ / 2 / 2) (1 / 2))) :=
        mul_le_mul_of_nonneg_left hbudget hA
    _ = _ := by ring

end
end GelfondSarnak.Morphic
