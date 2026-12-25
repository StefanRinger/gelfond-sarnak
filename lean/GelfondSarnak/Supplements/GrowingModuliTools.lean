import GelfondSarnak.Supplements.UniformModuli
import GelfondSarnak.Supplements.IntegerValuedPolynomial
import GelfondSarnak.Arithmetic.PrimeBounds
import GelfondSarnak.Targets.MainFromGlobal
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Paper: `b:cor-growing-moduli`, auxiliary estimates

Elementary inequalities for Corollary `b:cor-growing-moduli`: the range
`m ≤ c_A √(log N / log log N)` turns the factor `exp(-c (d/m)² log N)` into `(log N)^{-λ}`; a
scale `N ≤ exp(K m² log 2m)` with this range exists; and the input counts are compared with `N`,
`π(N)` and with the density `1/(D d)` of an arithmetic progression.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Filter

namespace GelfondSarnak.Supplements

open Targets

/-- Paper: `b:cor-growing-moduli`. The word count is the position count for the positions
`0, …, ℓ-1`. -/
theorem growingWordCount_eq (input : AdmissibleInput) (q m ℓ : ℕ) (word : Fin ℓ → ZMod m)
    (N : ℕ) (primeStarts : Bool) :
    growingWordCount input q m ℓ word N primeStarts =
      positionDigitCount input q m ℓ (fun j => j.val) word N primeStarts := by
  classical
  unfold growingWordCount positionDigitCount
  congr 1
  ext n
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [IsGrowingWordStart, Finset.mem_Icc]
  tauto

/-- A start counted by `growingWordCount` exists once the count is positive. -/
theorem exists_start_of_count_pos (input : AdmissibleInput) (q m ℓ : ℕ) (word : Fin ℓ → ZMod m)
    (N : ℕ) (primeStarts : Bool) (hpos : (0 : ℝ) < growingWordCount input q m ℓ word N primeStarts) :
    ∃ n : ℕ, n ≤ N ∧ (primeStarts = true → Nat.Prime n) ∧ IsGrowingWordStart input q m ℓ word n := by
  classical
  have h : 0 < growingWordCount input q m ℓ word N primeStarts := by exact_mod_cast hpos
  unfold growingWordCount at h
  obtain ⟨n, hn⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨n, hn.1.2, hn.2.1, hn.2.2⟩

/-- `exp 1 ≤ 4`. -/
theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have := Real.exp_one_lt_d9
  linarith

/-- `log 2 ≤ 1`. -/
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  linarith

/-- The modulus range of Corollary `b:cor-growing-moduli` turns the Fourier saving into a
power of `log N`. -/
theorem moduli_range_saving (c lam cA L m d : ℝ) (hcA : 0 < cA) (hcA1 : cA ≤ 1)
    (hlam : cA ^ 2 * lam ≤ c) (hlam0 : 0 ≤ lam) (hL : Real.exp 1 ≤ L) (hm : 1 ≤ m)
    (hd : 1 ≤ d) (hmL : m ≤ cA * Real.sqrt (L / Real.log L)) :
    Real.exp (-c * ((d / m) ^ 2 * L)) ≤ L ^ (-lam) ∧ m ≤ L := by
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hL
  have hm0 : 0 < m := by linarith
  have hratio : 0 ≤ L / Real.log L := div_nonneg hL0.le (by linarith)
  have hsq : m ^ 2 ≤ cA ^ 2 * (L / Real.log L) := by
    have h := pow_le_pow_left₀ hm0.le hmL 2
    rwa [mul_pow, Real.sq_sqrt hratio] at h
  have hsq' : m ^ 2 * Real.log L ≤ cA ^ 2 * L := by
    have h := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ Real.log L)
    rwa [mul_assoc, div_mul_cancel₀ _ (by linarith : Real.log L ≠ 0)] at h
  have hcA2 : cA ^ 2 ≤ 1 := pow_le_one₀ hcA.le hcA1
  constructor
  · rw [Real.rpow_def_of_pos hL0]
    apply Real.exp_le_exp.mpr
    -- `lam log L ≤ c L / m² ≤ c (d/m)² L`
    have hm2 : 0 < m ^ 2 := by positivity
    have h1 : lam * Real.log L * m ^ 2 ≤ c * L := by
      have := mul_le_mul_of_nonneg_left hsq' hlam0
      nlinarith
    have h2 : lam * Real.log L ≤ c * L / m ^ 2 := by
      rw [le_div_iff₀ hm2]; exact h1
    have h3 : c * L / m ^ 2 ≤ c * ((d / m) ^ 2 * L) := by
      rw [div_pow, div_mul_eq_mul_div, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hm2.le
      have hc : 0 ≤ c := le_trans (mul_nonneg (sq_nonneg _) hlam0) hlam
      have : 1 ≤ d ^ 2 := one_le_pow₀ hd
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hL0.le) hc
      rw [one_mul] at h
      exact h
    linarith
  · have h1 : m ≤ m ^ 2 := by nlinarith
    have h2 : m ^ 2 ≤ L := by
      have := mul_le_mul_of_nonneg_right hcA2 hL0.le
      nlinarith
    linarith

/-- `a / log a` is monotone on `[e, ∞)`. -/
theorem div_log_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hla : 0 < Real.log a := by
    have : 1 ≤ Real.log a := by rw [Real.le_log_iff_exp_le ha0]; exact ha
    linarith
  have hlb : 0 < Real.log b := by
    have : 1 ≤ Real.log b := by rw [Real.le_log_iff_exp_le hb0]; exact ha.trans hab
    linarith
  have h := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab
  simp only at h
  rw [div_le_div_iff₀ hla hlb]
  rw [div_le_div_iff₀ hb0 ha0] at h
  linarith

/-- Paper: `b:cor-growing-moduli`, proof of the least-start bound. For every `c_A > 0` and
every threshold `M` there is `K` such that for every `m ≥ 2` some `N ≤ exp(K m² log 2m)` has
`log N ≥ M` and `m ≤ c_A √(log N / log log N)`. -/
theorem exists_start_scale (cA M : ℝ) (hcA : 0 < cA) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 2 ≤ m → ∃ N : ℕ,
      (N : ℝ) ≤ Real.exp (K * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ))) ∧
      M ≤ Real.log (N : ℝ) ∧
      (m : ℝ) ≤ cA * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
  set t : ℝ := max (max (5 / cA ^ 2) 1) (max M (Real.exp 1)) with ht
  have ht5 : 5 / cA ^ 2 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have htM : M ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hte : Real.exp 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * t ^ 2, by positivity, ?_⟩
  intro m hm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set g : ℝ := Real.log (2 * (m : ℝ)) with hg
  have hg1 : 1 ≤ g := by
    rw [hg, Real.le_log_iff_exp_le (by linarith)]
    linarith [exp_one_le_four]
  set L₀ : ℝ := t ^ 2 * (m : ℝ) ^ 2 * g with hL₀
  set X : ℝ := 2 * t ^ 2 * (m : ℝ) ^ 2 * g with hX
  have hXL : X = 2 * L₀ := by rw [hX, hL₀]; ring
  have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have htL₀ : t ≤ L₀ := by
    have h1 : t ≤ t ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * g := by nlinarith
    calc t ≤ t ^ 2 := h1
      _ = t ^ 2 * 1 := (mul_one _).symm
      _ ≤ t ^ 2 * ((m : ℝ) ^ 2 * g) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L₀ := by rw [hL₀]; ring
  have hX2 : 2 ≤ X := by rw [hXL]; linarith
  refine ⟨⌊Real.exp X⌋₊, Nat.floor_le (Real.exp_pos X).le, ?_⟩
  have hexpX : 3 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hfloor : Real.exp X / 2 ≤ (⌊Real.exp X⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp X)
    linarith
  have hNpos : (0 : ℝ) < (⌊Real.exp X⌋₊ : ℝ) := by linarith
  have hlogN : L₀ ≤ Real.log (⌊Real.exp X⌋₊ : ℝ) := by
    have h1 : Real.log (Real.exp X / 2) ≤ Real.log (⌊Real.exp X⌋₊ : ℝ) :=
      Real.log_le_log (by positivity) hfloor
    rw [Real.log_div (Real.exp_pos X).ne' two_ne_zero, Real.log_exp] at h1
    linarith [log_two_le_one]
  refine ⟨htM.trans (htL₀.trans hlogN), ?_⟩
  -- the ratio bound at `L₀`
  have hL₀e : Real.exp 1 ≤ L₀ := hte.trans htL₀
  have hL₀pos : 0 < L₀ := lt_of_lt_of_le (Real.exp_pos 1) hL₀e
  have hlogL₀ : 1 ≤ Real.log L₀ := by rw [Real.le_log_iff_exp_le hL₀pos]; exact hL₀e
  have ht0 : 0 < t := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hg0 : 0 < g := by linarith
  have hsplit : Real.log L₀ = 2 * Real.log t + 2 * Real.log (m : ℝ) + Real.log g := by
    rw [hL₀, Real.log_mul (by positivity) hg0.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlogt : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
  have hlogm : Real.log (m : ℝ) ≤ g := Real.log_le_log hm0 (by linarith)
  have hlogg : Real.log g ≤ g := by linarith [Real.log_le_sub_one_of_pos hg0]
  have hlogL₀le : Real.log L₀ ≤ 5 * t * g := by
    rw [hsplit]
    nlinarith
  have hcA2 : 0 < cA ^ 2 := by positivity
  have hct : 5 ≤ cA ^ 2 * t := by
    rw [div_le_iff₀ hcA2] at ht5; linarith
  have hratio : (m : ℝ) ^ 2 / cA ^ 2 ≤ L₀ / Real.log L₀ := by
    rw [div_le_div_iff₀ hcA2 (by linarith)]
    have h1 : (m : ℝ) ^ 2 * Real.log L₀ ≤ (m : ℝ) ^ 2 * (5 * t * g) :=
      mul_le_mul_of_nonneg_left hlogL₀le (by positivity)
    have h2 : (m : ℝ) ^ 2 * (5 * t * g) ≤ L₀ * cA ^ 2 := by
      rw [hL₀]
      have : 0 ≤ (m : ℝ) ^ 2 * t * g := by positivity
      nlinarith
    linarith
  have hmono := div_log_mono hL₀e hlogN
  have hfinal : (m : ℝ) / cA ≤ Real.sqrt (Real.log (⌊Real.exp X⌋₊ : ℝ) /
      Real.log (Real.log (⌊Real.exp X⌋₊ : ℝ))) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    linarith
  calc (m : ℝ) = cA * ((m : ℝ) / cA) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal hcA.le

/-- For coprime moduli the reduced residue condition is empty, so the input count equals `N`
or `π(N)` up to the finite nonnegativity cutoff. -/
theorem coprime_input_bounds (input : AdmissibleInput) (q m ℓ : ℕ)
    (hcop : Nat.Coprime m (q - 1)) (n₀ : ℕ)
    (hn₀ : ∀ n : ℕ, n₀ ≤ n → nonnegativeArgument input.eval n) (word : Fin ℓ → ZMod m)
    (N : ℕ) (primeStarts : Bool) (B : Finset ℕ)
    (hB : ∀ n : ℕ, n ∈ B ↔ n ∈ Finset.Icc 1 N ∧ (primeStarts = true → Nat.Prime n)) :
    (positionInputCount input q m ℓ (fun j => j.val) word N primeStarts : ℝ) ≤ B.card ∧
      (B.card : ℝ) ≤ positionInputCount input q m ℓ (fun j => j.val) word N primeStarts + n₀ := by
  classical
  have hgcd : m.gcd (q - 1) = 1 := hcop
  have htriv : ∀ x y : ZMod (m.gcd (q - 1)), x = y := by
    rw [hgcd]; intro x y; exact Subsingleton.elim x y
  unfold positionInputCount
  constructor
  · have hsub : ((Finset.Icc 1 N).filter fun n =>
        (primeStarts = true → Nat.Prime n) ∧
        (∀ t : Fin ℓ, nonnegativeArgument input.eval (n + t.val)) ∧
        ∀ t : Fin ℓ, ((Int.floor (input.eval ((n + t.val : ℕ) : ℝ)) : ℤ) :
            ZMod (m.gcd (q - 1))) =
          ZMod.castHom (Nat.gcd_dvd_left m (q - 1)) (ZMod (m.gcd (q - 1))) (word t)) ⊆ B := by
      intro n hn
      rw [Finset.mem_filter] at hn
      exact (hB n).mpr ⟨hn.1, hn.2.1⟩
    exact_mod_cast Finset.card_le_card hsub
  · have hsub : B ⊆ ((Finset.Icc 1 N).filter fun n =>
        (primeStarts = true → Nat.Prime n) ∧
        (∀ t : Fin ℓ, nonnegativeArgument input.eval (n + t.val)) ∧
        ∀ t : Fin ℓ, ((Int.floor (input.eval ((n + t.val : ℕ) : ℝ)) : ℤ) :
            ZMod (m.gcd (q - 1))) =
          ZMod.castHom (Nat.gcd_dvd_left m (q - 1)) (ZMod (m.gcd (q - 1))) (word t)) ∪
        Finset.range n₀ := by
      intro n hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases h : n < n₀
      · exact Or.inr h
      · left
        obtain ⟨h1, h2⟩ := (hB n).mp hn
        exact ⟨h1, h2, fun t => hn₀ _ (by omega), fun t => htriv _ _⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    exact_mod_cast this

/-- Paper: `b:cor-growing-moduli`, integer-valued polynomials. If the residue congruences
modulo `d = gcd(m, q-1)` have an integer solution, then a whole progression of difference
`D d` of large starts satisfies them, so the input count is at least `N / (D d) - n₀ - 2`. -/
theorem integerValued_input_lower (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (q m ℓ : ℕ) (n₀ : ℕ)
    (hn₀ : ∀ n : ℕ, n₀ ≤ n →
      nonnegativeArgument (AdmissibleInput.polynomial P hdeg hlead).eval n)
    (D : ℕ) (hD : 0 < D) (hm : 1 ≤ m)
    (hper : ∀ (d : ℕ) (a b : ℤ), a ≡ b [ZMOD ((D * d : ℕ) : ℤ)] →
      (⌊P.eval (a : ℝ)⌋ : ℤ) ≡ ⌊P.eval (b : ℝ)⌋ [ZMOD (d : ℤ)])
    (word : Fin ℓ → ZMod m)
    (hsol : ∃ n : ℤ, ∀ j : Fin ℓ,
      ((Int.floor (P.eval (((n + (j.val : ℤ) : ℤ) : ℝ))) : ℤ) : ZMod (m.gcd (q - 1))) =
        ZMod.castHom (Nat.gcd_dvd_left m (q - 1)) (ZMod (m.gcd (q - 1))) (word j))
    (N : ℕ) :
    (N : ℝ) / ((D * m.gcd (q - 1) : ℕ) : ℝ) - ((n₀ : ℝ) + 2) ≤
      positionInputCount (AdmissibleInput.polynomial P hdeg hlead) q m ℓ (fun j => j.val)
        word N false := by
  classical
  obtain ⟨ns, hns⟩ := hsol
  set d := m.gcd (q - 1) with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  set T : ℕ := D * d with hT
  have hT0 : 0 < T := Nat.mul_pos hD hd0
  set r : ℤ := ((n₀ : ℤ) + 1) + (ns - ((n₀ : ℤ) + 1)) % (T : ℤ) with hr
  have hmod0 : 0 ≤ (ns - ((n₀ : ℤ) + 1)) % (T : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hT0.ne')
  have hmodT : (ns - ((n₀ : ℤ) + 1)) % (T : ℤ) < T := Int.emod_lt_of_pos _ (by exact_mod_cast hT0)
  have hr0 : 0 ≤ r := by rw [hr]; omega
  set rn : ℕ := r.toNat with hrn
  have hrncast : (rn : ℤ) = r := Int.toNat_of_nonneg hr0
  have hrn1 : n₀ + 1 ≤ rn := by omega
  have hrnT : rn ≤ n₀ + T := by omega
  have hrcong : (rn : ℤ) ≡ ns [ZMOD (T : ℤ)] := by
    rw [hrncast, hr]
    apply Int.ModEq.symm
    apply (Int.modEq_iff_dvd).mpr
    have := Int.emod_def (ns - ((n₀ : ℤ) + 1)) (T : ℤ)
    exact ⟨-((ns - ((n₀ : ℤ) + 1)) / (T : ℤ)), by rw [this]; ring⟩
  set R : ℕ := (N - rn) / T with hR
  let f : ℕ → ℕ := fun k => rn + k * T
  have hfinj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    exact Nat.eq_of_mul_eq_mul_right hT0 (by omega)
  have hsub : (Finset.range R).image f ⊆ ((Finset.Icc 1 N).filter fun n =>
      (false = true → Nat.Prime n) ∧
      (∀ t : Fin ℓ, nonnegativeArgument (AdmissibleInput.polynomial P hdeg hlead).eval
        (n + t.val)) ∧
      ∀ t : Fin ℓ, ((Int.floor ((AdmissibleInput.polynomial P hdeg hlead).eval
          ((n + t.val : ℕ) : ℝ)) : ℤ) : ZMod (m.gcd (q - 1))) =
        ZMod.castHom (Nat.gcd_dvd_left m (q - 1)) (ZMod (m.gcd (q - 1))) (word t)) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [Finset.mem_range] at hk
    have hkR : (k + 1) * T ≤ N - rn :=
      (Nat.mul_le_mul_right T (Nat.succ_le_of_lt hk)).trans (Nat.div_mul_le_self _ _)
    have hkR' : k * T + T ≤ N - rn := by rw [add_mul, one_mul] at hkR; exact hkR
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by simp only [f]; omega, by simp only [f]; omega⟩, fun h => absurd h (by simp),
      fun t => hn₀ _ (by simp only [f]; omega), fun t => ?_⟩
    have hcong : ((f k + t.val : ℕ) : ℤ) ≡ ns + (t.val : ℤ) [ZMOD ((D * d : ℕ) : ℤ)] := by
      have h1 : ((f k + t.val : ℕ) : ℤ) = (rn : ℤ) + (k : ℤ) * (T : ℤ) + (t.val : ℤ) := by
        simp only [f]; push_cast; ring
      rw [h1]
      have h2 : (rn : ℤ) + (k : ℤ) * (T : ℤ) ≡ ns [ZMOD (T : ℤ)] := by
        have : (k : ℤ) * (T : ℤ) ≡ 0 [ZMOD (T : ℤ)] :=
          (Int.modEq_zero_iff_dvd).mpr (dvd_mul_left _ _)
        simpa using hrcong.add this
      exact h2.add_right _
    have hfloor := hper d _ _ hcong
    have hcast : (((f k + t.val : ℕ) : ℤ) : ℝ) = ((f k + t.val : ℕ) : ℝ) := Int.cast_natCast _
    rw [hcast] at hfloor
    rw [← hns t]
    change ((⌊P.eval ((f k + t.val : ℕ) : ℝ)⌋ : ℤ) : ZMod d) = _
    exact (ZMod.intCast_eq_intCast_iff _ _ d).mpr hfloor
  have hcard : (R : ℝ) ≤ positionInputCount (AdmissibleInput.polynomial P hdeg hlead) q m ℓ
      (fun j => j.val) word N false := by
    unfold positionInputCount
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range] at this
    exact_mod_cast this
  refine le_trans ?_ hcard
  -- `R ≥ (N - rn)/T - 1 ≥ N/T - n₀ - 2`
  have hlt : N - rn < R * T + T := by
    have := Nat.lt_div_mul_add (a := N - rn) hT0
    rw [hR]; exact this
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT0
  have hlt' : (N : ℝ) - rn < (R : ℝ) * T + T := by
    have h1 : (N : ℝ) - rn ≤ ((N - rn : ℕ) : ℝ) := by
      rcases le_total rn N with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h
    have h2 : ((N - rn : ℕ) : ℝ) < (R : ℝ) * T + T := by exact_mod_cast hlt
    linarith
  have hrnT' : (rn : ℝ) ≤ n₀ + T := by exact_mod_cast hrnT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT0
  have hdiv : (N : ℝ) / T - ((n₀ : ℝ) + 2) ≤ R := by
    have h1 : (N : ℝ) < (R : ℝ) * T + T + n₀ + T := by linarith
    have h2 : (N : ℝ) / T < R + 2 + n₀ / T := by
      rw [div_lt_iff₀ hTR]
      have : (n₀ : ℝ) / T * T = n₀ := div_mul_cancel₀ _ hTR.ne'
      nlinarith
    have h3 : (n₀ : ℝ) / T ≤ n₀ := div_le_self (Nat.cast_nonneg _) hT1
    linarith
  have hTcast : ((D * m.gcd (q - 1) : ℕ) : ℝ) = (T : ℝ) := rfl
  rw [hTcast]
  exact hdiv

end GelfondSarnak.Supplements
