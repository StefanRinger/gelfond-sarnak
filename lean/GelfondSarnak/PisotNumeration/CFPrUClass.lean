import GelfondSarnak.PisotNumeration.CFPrUReach
import GelfondSarnak.GRH.MangoldtProgressions

/-!
# The class modes of one table on one interval

Paper, Theorem `c:finite-state-primes`, proof: "Lemma `a:grh-progression` evaluates a class
mode by `|J'| 1_{(u,T_R)=1}/φ(T_R) + o_R(X)`. Averaging (c:terminal-calibration) over reduced
classes …". Two tools:

* `cfprU_interval_eval`: on an interval `J = [lo, hi]`, a periodic table `g` of the torus point
  `x_{P(n)+b} = (P(n)+b)x₁` against `Λ` is `|J| φ(T')⁻¹ ∑_{(u,T')=1} ∫ g dν_{P(u)+b}`, up to the
  smoothing error of Lemma `c:table-modes` (as a hypothesis: the class-mode replacement on `J`)
  and `T'` times the error of Lemma `a:grh-progression` (as a hypothesis on `J`); the Haar
  averages are the class laws (`cfprt_torus_haar`);
* `cfprU_class_avg`: the reduced-class average modulo `qT'` of a function of `u mod T'` is the
  reduced-class average modulo `T'`, if every prime of `q` divides `T'`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

/-! ### Reduced classes -/

/-- The fibres of the reduction `range (qT') → range T'` have `q` elements. -/
theorem cfprU_fiber_card {T' : ℕ} (hT' : 0 < T') (q : ℕ) {u' : ℕ} (hu' : u' < T') :
    ((range (q * T')).filter (fun u => u % T' = u')).card = q := by
  have hinj : Function.Injective (fun i : ℕ => u' + T' * i) := fun i j h => by
    simp only [add_right_inj] at h
    exact Nat.eq_of_mul_eq_mul_left hT' h
  have e : (range (q * T')).filter (fun u => u % T' = u') = (range q).map ⟨_, hinj⟩ := by
    ext u
    simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hu, hmod⟩
      refine ⟨u / T', Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu), ?_⟩
      rw [← hmod]; exact Nat.mod_add_div u T'
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, ?_⟩
      · have : T' * i + T' ≤ q * T' := by nlinarith
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu']
  rw [e, card_map, card_range]

/-- A sum over `range (qT')` of a function of `u mod T'` on a set defined modulo `T'`. -/
theorem cfprU_sum_reduce {T' : ℕ} (hT' : 0 < T') (q : ℕ) (F : ℕ → ℂ)
    (hF : ∀ u, F u = F (u % T')) (Pr : ℕ → Prop) [DecidablePred Pr]
    (hPr : ∀ u, Pr u ↔ Pr (u % T')) :
    ∑ u ∈ (range (q * T')).filter Pr, F u = (q : ℂ) * ∑ u ∈ (range T').filter Pr, F u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u % T') (t := range T')
    (fun u _ => mem_range.2 (Nat.mod_lt _ hT')), Finset.sum_filter (s := range T'),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  have hu'T : u' < T' := mem_range.1 hu'
  rw [filter_filter]
  have hc : ∀ u ∈ (range (q * T')).filter (fun u => Pr u ∧ u % T' = u'), F u = F u' := by
    intro u hu
    rw [hF u, (mem_filter.1 hu).2.2]
  rw [Finset.sum_congr rfl hc, sum_const, nsmul_eq_mul]
  by_cases hp : Pr u'
  · rw [ite_eq_left_iff.2 (fun h => absurd hp h)]
    have hcard : ((range (q * T')).filter (fun u => Pr u ∧ u % T' = u')).card = q := by
      refine (congrArg Finset.card ?_).trans (cfprU_fiber_card hT' q hu'T)
      refine Finset.filter_congr fun u _ => ?_
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [hPr, h]; exact hp
    rw [hcard]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hp)]
    have : (range (q * T')).filter (fun u => Pr u ∧ u % T' = u') = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun u _ h => hp ?_
      rw [← h.2, ← hPr]; exact h.1
    rw [this, card_empty, Nat.cast_zero, zero_mul, mul_zero]

theorem cfprU_coprime_mod {T' : ℕ} (u : ℕ) : Nat.Coprime u T' ↔ Nat.Coprime (u % T') T' := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm u T', Nat.gcd_rec T' u]

theorem cfprU_coprime_mul {T' q : ℕ} (hprime : ∀ p, p.Prime → p ∣ q → p ∣ T') (u : ℕ) :
    Nat.Coprime u (q * T') ↔ Nat.Coprime u T' := by
  rw [Nat.coprime_mul_iff_right]
  refine ⟨fun h => h.2, fun h => ⟨Nat.coprime_of_dvd fun p hp hpu hpq => ?_, h⟩⟩
  have h1 : p ∣ Nat.gcd u T' := Nat.dvd_gcd hpu (hprime p hp hpq)
  rw [h] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

/-- Paper: c:finite-state-primes (proof): the reduced-class average modulo `qT'` of a function
of `u mod T'` is the reduced-class average modulo `T'`, when every prime of `q` divides `T'`. -/
theorem cfprU_class_avg {T' q : ℕ} (hT' : 0 < T') (hq : 0 < q)
    (hprime : ∀ p, p.Prime → p ∣ q → p ∣ T') (F : ℕ → ℂ) (hF : ∀ u, F u = F (u % T')) :
    ((Nat.totient (q * T') : ℕ) : ℂ)⁻¹ *
        ∑ u ∈ (range (q * T')).filter (fun u => Nat.Coprime u (q * T')), F u =
      ((Nat.totient T' : ℕ) : ℂ)⁻¹ * ∑ u ∈ (range T').filter (fun u => Nat.Coprime u T'), F u := by
  have hfil : (range (q * T')).filter (fun u => Nat.Coprime u (q * T')) =
      (range (q * T')).filter (fun u => Nat.Coprime u T') :=
    Finset.filter_congr fun u _ => cfprU_coprime_mul hprime u
  have htot : ∀ n : ℕ, ((Nat.totient n : ℕ) : ℂ) =
      ∑ u ∈ (range n).filter (fun u => Nat.Coprime u n), (1 : ℂ) := by
    intro n
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.totient_eq_card_coprime]
    congr 2
    exact Finset.filter_congr fun u _ => Nat.coprime_comm
  have h1 := cfprU_sum_reduce hT' q F hF _ cfprU_coprime_mod
  have h2 := cfprU_sum_reduce hT' q (fun _ => (1 : ℂ)) (fun _ => rfl) _ cfprU_coprime_mod
  rw [htot (q * T'), htot T', hfil, h1, h2]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  by_cases h0 : ∑ u ∈ (range T').filter (fun u => Nat.Coprime u T'), (1 : ℂ) = 0
  · rw [h0]; simp
  · field_simp

/-! ### The progression sums of Lemma `a:grh-progression` -/

theorem cfprU_progSum_eq (lo hi : ℕ) {T u : ℕ} (hu : u < T) :
    GRH.progressionSum .vonMangoldt lo hi T (u : ZMod T) =
      ∑ n ∈ (Icc lo hi).filter (fun n => n % T = u),
        ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) := by
  classical
  unfold GRH.progressionSum
  congr 1
  ext n
  simp only [mem_filter]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]

theorem cfprU_progMain_eq (lo hi : ℕ) (T u : ℕ) :
    GRH.progressionMainTerm .vonMangoldt lo hi T (u : ZMod T) =
      if Nat.Coprime u T then ((Icc lo hi).card : ℂ) / (Nat.totient T : ℂ) else 0 := by
  classical
  unfold GRH.progressionMainTerm
  simp only [true_and, ZMod.isUnit_iff_coprime]

/-! ### One table on one interval -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:finite-state-primes (proof; Lemmas `c:table-modes`, `a:grh-progression`,
`c:ray-tori`): on an interval `[lo, hi]`, `∑ Λ(n) g(x_{P(n)+b})` is
`|J| φ(T')⁻¹ ∑_{(u,T')=1} ∫ g dν_{P(u)+b}`, `T' = s!M'`, up to the class-mode replacement error
`E₁` and `T'` times the progression error `E₂`. -/
theorem cfprU_interval_eval (x₁ : Fin (dimP β) → ℝ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M' : ℕ} (hM' : 0 < M')
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    {g : (Fin (dimP β) → ℝ) → ℂ} (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hgper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y)
    (hgpw : CFPrTAffPW g) (P : Polynomial ℚ) {s : ℕ} (A : Fin s → ℤ) (l₀ : Fin s)
    (hA : A l₀ ≠ 0) (b : ℤ)
    (hct : ∀ u n : ℕ, n ≡ u [MOD s.factorial * M'] → ∃ z : Fin (dimP β) → ℤ, ∀ k,
      ((intEval P n + b : ℤ) : ℝ) * x₁ k =
        cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A
          (cTermParam β s (s.factorial * M') n) k + z k)
    (lo hi : ℕ) {E₁ E₂ : ℝ}
    (hTM : ∑ u ∈ range (s.factorial * M'),
      ‖∑ n ∈ (Icc lo hi).filter (fun n => n % (s.factorial * M') = u),
          ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) *
            g (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A
              (cTermParam β s (s.factorial * M') n)) -
        cTermHaar (fun θ => g (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ)) *
          ∑ n ∈ (Icc lo hi).filter (fun n => n % (s.factorial * M') = u),
            ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ)‖ ≤ E₁)
    (hG : ∀ residue : ZMod (s.factorial * M'),
      ‖GRH.progressionSum .vonMangoldt lo hi (s.factorial * M') residue -
        GRH.progressionMainTerm .vonMangoldt lo hi (s.factorial * M') residue‖ ≤ E₂) :
    ‖∑ n ∈ Icc lo hi, (ArithmeticFunction.vonMangoldt n : ℂ) *
        g (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) -
      ((Icc lo hi).card : ℂ) * (((Nat.totient (s.factorial * M') : ℕ) : ℂ)⁻¹ *
        ∑ u ∈ (range (s.factorial * M')).filter (fun u => Nat.Coprime u (s.factorial * M')),
          cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k))‖ ≤
      E₁ + (s.factorial * M' : ℕ) * E₂ := by
  classical
  set T := s.factorial * M' with hTdef
  have hT : 0 < T := Nat.mul_pos (Nat.factorial_pos s) hM'
  set f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ := fun u θ =>
    g (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ) with hf
  have hHaar : ∀ u, cTermHaar (f u) =
      cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k) :=
    fun u => cfprt_torus_haar U a hM' hrep hg1 hgper hgpw A l₀ hA _ _
  have hH1 : ∀ u, ‖cTermHaar (f u)‖ ≤ 1 := fun u => by
    rw [hHaar]; exact cfprt_law_norm_le U hg1 _
  set lam : ℕ → ℂ := fun n => ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ)
    with hlam
  set Su : ℕ → ℂ := fun u => ∑ n ∈ (Icc lo hi).filter (fun n => n % T = u), lam n with hSu
  set Du : ℕ → ℂ := fun u => ∑ n ∈ (Icc lo hi).filter (fun n => n % T = u),
    lam n * f u (cTermParam β s T n) - cTermHaar (f u) * Su u with hDu
  -- the classes modulo `T`
  have hfib : ∑ n ∈ Icc lo hi, (ArithmeticFunction.vonMangoldt n : ℂ) *
      g (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) =
      ∑ u ∈ range T, ∑ n ∈ (Icc lo hi).filter (fun n => n % T = u),
        lam n * f u (cTermParam β s T n) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Icc lo hi) (t := range T)
      (g := fun n => n % T) (fun n _ => mem_range.2 (Nat.mod_lt _ hT))]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n hn => ?_
    have hnu : n % T = u := (mem_filter.1 hn).2
    obtain ⟨z, hz⟩ := hct u n (by rw [← hnu]; exact (Nat.mod_modEq n T).symm)
    have : (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) =
        cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A (cTermParam β s T n) +
          fun k => (z k : ℝ) := funext fun k => hz k
    rw [this, hgper]
    rfl
  -- the main terms of Lemma `a:grh-progression`
  set mt : ℕ → ℂ := fun u => if Nat.Coprime u T then ((Icc lo hi).card : ℂ) /
    (Nat.totient T : ℂ) else 0 with hmt
  have hSu' : ∀ u ∈ range T, ‖Su u - mt u‖ ≤ E₂ := by
    intro u hu
    have hu' : u < T := mem_range.1 hu
    have := hG (u : ZMod T)
    rwa [cfprU_progSum_eq lo hi hu', cfprU_progMain_eq] at this
  have hmain : ∑ u ∈ range T, cTermHaar (f u) * mt u =
      ((Icc lo hi).card : ℂ) * (((Nat.totient T : ℕ) : ℂ)⁻¹ *
        ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T),
          cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k)) := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hmt, hHaar]
    split_ifs
    · ring
    · ring
  have hsplit : ∑ u ∈ range T, ∑ n ∈ (Icc lo hi).filter (fun n => n % T = u),
      lam n * f u (cTermParam β s T n) - ((Icc lo hi).card : ℂ) * (((Nat.totient T : ℕ) : ℂ)⁻¹ *
        ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T),
          cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k)) =
      ∑ u ∈ range T, Du u + ∑ u ∈ range T, cTermHaar (f u) * (Su u - mt u) := by
    rw [← hmain, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hDu]
    ring
  rw [hfib, hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans hTM) ?_)
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ u ∈ range T, ‖cTermHaar (f u) * (Su u - mt u)‖ ≤ E₂ := by
    intro u hu
    rw [norm_mul]
    exact (mul_le_mul (hH1 u) (hSu' u hu) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  refine (Finset.sum_le_sum hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end GelfondSarnak.PisotNumeration
