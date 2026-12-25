import GelfondSarnak.MorphicInputs.OAIGraph
import GelfondSarnak.MorphicInputs.MertensBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# OAI Lemma 11.2 (`OAIDivisorIntervalMass`) proved

OAI Lemma 11.2 ("A divisor interval carrying positive mass") in the normalization (10.1)–(10.6)
is proved here.

Proof. Give every squarefree `S`-product `d = ∏_{p∈T} p` the product weight
`∏_{p∈T} w_p = A^{ω_C(d)}/d` (`w_p = A/p` on `C`, `1/p` on `Z`); the total weight is
`∏_{p∈S} (1 + w_p) = L₀`. By the first-moment bound `∑_T M(T) ∑_{p∈T} a_p ≤ L₀ ∑_p a_p w_p`
(`sum_powerset_mul_sum_le`) and Markov's inequality, the sets with
`∑_{p∈T} δ_p > 1/2` (`δ_p = 1 − |f₁(p)||f₂(p)|`), with `|T| > C₀ log B`, or with
`log d > C₀ B` carry at most `L₀/8` each once `C₀ = 100 A` and `B` is large; this uses the
convergent defect sums (11.1) and the elementary Mertens bounds of `MertensBounds.lean`.
The empty set carries weight `1 ≤ L₀/8`, since `v_C ≥ 1/4` for large `B`. The remaining
weight `≥ L₀/2` lies on `d` with `|f₁(d) f₂(d)| ≥ 1/2`, `1 < d ≤ exp(C₀B)`, `ω(d) ≤ C₀ log B`;
splitting `(1, exp(C₀B)]` into `⌈C₀B/log τ⌉ ≤ 2C₀B/log τ` intervals `(τ^k, τ^{k+1}]`, one of
them carries weight `≥ (log τ/(4C₀)) L₀/B`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open Filter Finset
open scoped BigOperators Topology

/-! ### Product weights over subsets -/

/-- First moment of an additive statistic under product weights:
`∑_{T ⊆ S} (∏_{q∈T} w_q) ∑_{p∈T} a_p ≤ ∏_{q∈S} (1 + w_q) · ∑_{p∈S} a_p w_p`. -/
theorem sum_powerset_mul_sum_le (S : Finset ℕ) (w a : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ha : ∀ p, 0 ≤ a p) :
    ∑ T ∈ S.powerset, (∏ q ∈ T, w q) * (∑ p ∈ T, a p) ≤
      (∏ q ∈ S, (1 + w q)) * ∑ p ∈ S, a p * w p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_powerset_insert hx]
    have e1 : ∀ T ∈ S.powerset, (∏ q ∈ insert x T, w q) * (∑ p ∈ insert x T, a p) =
        w x * a x * (∏ q ∈ T, w q) + w x * ((∏ q ∈ T, w q) * (∑ p ∈ T, a p)) := by
      intro T hT
      have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.1 hT h)
      rw [Finset.prod_insert hxT, Finset.sum_insert hxT]; ring
    have e2 : ∑ T ∈ S.powerset, (∏ q ∈ insert x T, w q) * (∑ p ∈ insert x T, a p) =
        w x * a x * (∏ q ∈ S, (1 + w q)) +
          w x * ∑ T ∈ S.powerset, (∏ q ∈ T, w q) * (∑ p ∈ T, a p) := by
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.prod_one_add]
    rw [e2, Finset.prod_insert hx, Finset.sum_insert hx]
    set P := ∏ q ∈ S, (1 + w q)
    set S1 := ∑ T ∈ S.powerset, (∏ q ∈ T, w q) * (∑ p ∈ T, a p)
    set M := ∑ p ∈ S, a p * w p
    have hP : 0 ≤ P := Finset.prod_nonneg fun q _ => by linarith [hw q]
    have hwx := hw x
    have hax := ha x
    have h1 : w x * S1 ≤ w x * (P * M) := mul_le_mul_of_nonneg_left ih hwx
    have h2 : 0 ≤ w x * (a x * w x * P) := by positivity
    have e3 : (1 + w x) * P * (a x * w x + M) =
        P * M + w x * (P * M) + w x * a x * P + w x * (a x * w x * P) := by ring
    rw [e3]; linarith

/-- Markov's inequality for the product weights. -/
lemma sum_powerset_filter_le (S : Finset ℕ) (w a : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ha : ∀ p, 0 ≤ a p) {θ : ℝ} (hθ : 0 < θ) :
    ∑ T ∈ S.powerset with θ < ∑ p ∈ T, a p, ∏ q ∈ T, w q ≤
      (∏ q ∈ S, (1 + w q)) * (∑ p ∈ S, a p * w p) / θ := by
  rw [le_div_iff₀ hθ, Finset.sum_mul]
  refine le_trans ?_ (sum_powerset_mul_sum_le S w a hw ha)
  calc ∑ T ∈ S.powerset with θ < ∑ p ∈ T, a p, (∏ q ∈ T, w q) * θ
      ≤ ∑ T ∈ S.powerset with θ < ∑ p ∈ T, a p, (∏ q ∈ T, w q) * (∑ p ∈ T, a p) :=
        Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left
          (Finset.mem_filter.1 hT).2.le (Finset.prod_nonneg fun q _ => hw q)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ =>
        mul_nonneg (Finset.prod_nonneg fun q _ => hw q) (Finset.sum_nonneg fun p _ => ha p)

lemma one_add_sum_le_prod (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p, 0 ≤ x p) :
    1 + ∑ p ∈ s, x p ≤ ∏ p ∈ s, (1 + x p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ p ∈ s, x p := Finset.sum_nonneg fun p _ => hx p
    have h1 := mul_le_mul_of_nonneg_left ih (by linarith [hx a] : 0 ≤ 1 + x a)
    nlinarith [mul_nonneg (hx a) h0]

lemma one_sub_sum_le_prod (s : Finset ℕ) (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p)
    (hx1 : ∀ p, x p ≤ 1) :
    1 - ∑ p ∈ s, x p ≤ ∏ p ∈ s, (1 - x p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ p ∈ s, x p := Finset.sum_nonneg fun p _ => hx0 p
    have h1 := mul_le_mul_of_nonneg_left ih (by linarith [hx1 a] : 0 ≤ 1 - x a)
    nlinarith [mul_nonneg (hx0 a) h0]

/-! ### Products of distinct primes -/

lemma coprime_prod_of_notMem {a : ℕ} {s : Finset ℕ} (ha : a.Prime) (hs : ∀ p ∈ s, p.Prime)
    (has : a ∉ s) : a.Coprime (∏ p ∈ s, p) :=
  Nat.coprime_prod_right_iff.2 fun q hq =>
    (Nat.coprime_primes ha (hs q hq)).2 fun h => has (h ▸ hq)

lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have haP := hs a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Nat.squarefree_mul (coprime_prod_of_notMem haP hs' ha)]
    exact ⟨haP.squarefree, ih hs'⟩

lemma coprimeMultiplicative_prod_primes {f : ℕ → ℂ} (hf : Morphic.CoprimeMultiplicative f)
    (hf1 : f 1 = 1) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    f (∏ p ∈ s, p) = ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simpa using hf1
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have haP := hs a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      hf a _ haP.pos (Finset.prod_pos fun p hp => (hs' p hp).pos)
        (coprime_prod_of_notMem haP hs' ha), ih hs']

lemma cast_prod_eq_exp_sum (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    ((∏ p ∈ T, p : ℕ) : ℝ) = Real.exp (∑ p ∈ T, Real.log p) := by
  rw [Real.exp_sum, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Real.exp_log (by exact_mod_cast hT p hp)]

/-! ### The bands and the weights -/

lemma oai_params : oaiEta < oaiEps ∧ 0 < oaiEta ∧ oaiEps < 1 := by
  unfold oaiEta oaiEps; norm_num

lemma oaiA_ge : 28 ≤ oaiA := by
  unfold oaiA oaiKappa oaiEta oaiEps
  have := Real.add_one_le_exp (2 * (400 / (1 / 10000 / 100)))
  norm_num at this ⊢
  linarith

lemma log_le_of_le_floor_exp {B : ℝ} {p : ℕ} (hp : 0 < p) (h : p ≤ ⌊Real.exp B⌋₊) :
    Real.log p ≤ B := by
  have h1 : (p : ℝ) ≤ Real.exp B :=
    le_trans (by exact_mod_cast h) (Nat.floor_le (Real.exp_pos B).le)
  have := Real.log_le_log (by exact_mod_cast hp) h1
  rwa [Real.log_exp] at this

lemma bandSet_props {B : ℝ} (hB : 1 ≤ B) {p : ℕ} (hp : p ∈ bandSet B) :
    p.Prime ∧ B ^ (1 - oaiEps) < Real.log p ∧ Real.log p ≤ B := by
  have hη := oai_params
  have hmono : B ^ (1 - oaiEps) ≤ B ^ (1 - oaiEta) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  have hmono2 : B ^ (1 - oaiEta) ≤ B := by
    calc B ^ (1 - oaiEta) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
      _ = B := Real.rpow_one B
  rcases Finset.mem_union.1 hp with h | h
  · simp only [coreBand, Finset.mem_filter] at h
    exact ⟨h.2.1, by linarith [h.2.2.1], h.2.2.2⟩
  · simp only [centerBand, Finset.mem_filter] at h
    exact ⟨h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩

lemma disjoint_coreBand_centerBand (B : ℝ) : Disjoint (coreBand B) (centerBand B) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [coreBand, centerBand, Finset.mem_filter] at h1 h2
  linarith [h1.2.2.1, h2.2.2.2]

/-- The product weights `w_p = A/p` on `C` and `1/p` off `C`. -/
def massWeight (B : ℝ) (p : ℕ) : ℝ := if p ∈ coreBand B then oaiA / p else 1 / p

lemma bandWeight_nonneg (B : ℝ) (p : ℕ) : 0 ≤ massWeight B p := by
  have := oaiA_ge
  unfold massWeight; split_ifs <;> positivity

lemma bandWeight_le (B : ℝ) (p : ℕ) : massWeight B p ≤ oaiA / p := by
  have := oaiA_ge
  unfold massWeight; split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)

lemma prod_one_add_bandWeight (B : ℝ) : ∏ p ∈ bandSet B, (1 + massWeight B p) = oaiL0 B := by
  rw [bandSet, Finset.prod_union (disjoint_coreBand_centerBand B), oaiL0]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    simp [massWeight, hp]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have : p ∉ coreBand B := Finset.disjoint_right.1 (disjoint_coreBand_centerBand B) hp
    simp [massWeight, this]

lemma prod_bandWeight_eq (B : ℝ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∏ p ∈ T, massWeight B p =
      oaiA ^ omegaCore B (∏ p ∈ T, p) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
  rw [omegaCore, Nat.primeFactors_prod hT, Nat.cast_prod]
  have e : ∀ p ∈ T, massWeight B p =
      (if p ∈ coreBand B then oaiA else 1) * (1 / (p : ℝ)) := by
    intro p _; unfold massWeight; split_ifs <;> ring
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.prod_div_distrib,
    Finset.prod_const_one, mul_one_div]

/-! ### Asymptotic inputs -/

/-- The defect sums over `S = C ∪ Z` tend to zero (tails of the convergent series (11.1)). -/
theorem defect_tail {f₁ f₂ : ℕ → ℂ}
    (hs₁ : Summable (fun p : Nat.Primes => (1 - ‖f₁ p‖) / (p : ℝ)))
    (hs₂ : Summable (fun p : Nat.Primes => (1 - ‖f₂ p‖) / (p : ℝ)))
    (h₁ : ∀ n, ‖f₁ n‖ ≤ 1) (h₂ : ∀ n, ‖f₂ n‖ ≤ 1) {e : ℝ} (he : 0 < e) :
    ∀ᶠ B : ℝ in atTop, ∑ p ∈ bandSet B, (1 - ‖f₁ p‖ * ‖f₂ p‖) / (p : ℝ) ≤ e := by
  obtain ⟨F, hF⟩ := (hs₁.add hs₂).vanishing (Iio_mem_nhds he)
  set N : ℕ := F.sup (fun p => (p : ℕ)) with hN
  have hη := oai_params
  filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - oaiEps)).eventually_ge_atTop
    (N : ℝ), eventually_ge_atTop (1 : ℝ)] with B hBN hB1
  have hsub : ∀ p ∈ bandSet B, p.Prime ∧ N < p := by
    intro p hp
    obtain ⟨hpp, hlo, _⟩ := bandSet_props hB1 hp
    refine ⟨hpp, ?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have : (N : ℝ) < p := by
      have := Real.log_le_sub_one_of_pos hp0
      linarith
    exact_mod_cast this
  set t : Finset Nat.Primes := (bandSet B).subtype Nat.Prime with ht
  have hdisj : Disjoint t F := by
    rw [Finset.disjoint_left]
    intro x hxt hxF
    have hx := Finset.mem_subtype.1 hxt
    have h1 := (hsub _ hx).2
    have h2 : (x : ℕ) ≤ N := Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hxF
    omega
  have hlt := hF t hdisj
  simp only [Set.mem_Iio, Pi.add_apply] at hlt
  have heq : ∑ k ∈ t, ((1 - ‖f₁ k‖) / (k : ℝ) + (1 - ‖f₂ k‖) / (k : ℝ)) =
      ∑ p ∈ bandSet B, ((1 - ‖f₁ p‖) / (p : ℝ) + (1 - ‖f₂ p‖) / (p : ℝ)) :=
    Finset.sum_subtype_of_mem
      (f := fun p : ℕ => (1 - ‖f₁ p‖) / (p : ℝ) + (1 - ‖f₂ p‖) / (p : ℝ))
      (fun p hp => (hsub p hp).1)
  rw [heq] at hlt
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) hlt.le
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
  nlinarith [h₁ p, h₂ p, norm_nonneg (f₁ p), norm_nonneg (f₂ p)]

/-- `v_C ≥ 1/4` for large `B` (elementary Mertens bounds). -/
theorem coreMass_ge : ∀ᶠ B : ℝ in atTop, 1 / 4 ≤ coreMass B := by
  have hη := oai_params
  filter_upwards [(tendsto_rpow_atTop hη.2.1).eventually_ge_atTop 8,
    eventually_ge_atTop (24 : ℝ)] with B hBη hB
  have hB0 : 0 < B := by linarith
  have hsmall : B ^ (1 - oaiEta) ≤ B / 8 := by
    rw [Real.rpow_sub hB0, Real.rpow_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hBη hB0.le]
  set n := ⌊Real.exp B⌋₊ with hn
  have hexp2 : 2 ≤ Real.exp B := by have := Real.add_one_le_exp B; linarith
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 (by linarith)
  have hnlog : B - 1 ≤ Real.log n := by
    have h1 : Real.exp B / 2 ≤ (n : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp B); linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos B).ne' (by norm_num), Real.log_exp] at h2
    have := Real.log_two_lt_d9; linarith
  have hlow := log_sub_one_le_sum hn1
  set hiS := (primesUpTo' n).filter (fun p : ℕ => B ^ (1 - oaiEta) < Real.log p) with hhiS
  set loS := (primesUpTo' n).filter (fun p : ℕ => ¬ B ^ (1 - oaiEta) < Real.log p) with hloS
  have hsplit : ∑ p ∈ primesUpTo' n, Real.log p / ((p : ℝ) - 1) =
      ∑ p ∈ hiS, Real.log p / ((p : ℝ) - 1) + ∑ p ∈ loS, Real.log p / ((p : ℝ) - 1) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit] at hlow
  have e1 : ∀ p ∈ primesUpTo' n,
      Real.log p / ((p : ℝ) - 1) ≤ 2 * (Real.log p / p) := by
    intro p hp
    have hpp := (mem_primesUpTo'.1 hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hc : ∑ p ∈ hiS, Real.log p / ((p : ℝ) - 1) ≤ 2 * B * coreMass B := by
    rw [coreMass, Finset.mul_sum]
    have hsub : hiS ⊆ coreBand B := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, hpn⟩ := mem_primesUpTo'.1 hp1
      simp only [coreBand, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpp, hp2, log_le_of_le_floor_exp hpp.pos hpn⟩
    calc ∑ p ∈ hiS, Real.log p / ((p : ℝ) - 1)
        ≤ ∑ p ∈ hiS, 2 * B * (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp1, _⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpp, hpn⟩ := mem_primesUpTo'.1 hp1
          have hlogB := log_le_of_le_floor_exp hpp.pos hpn
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          have h2 : 2 * (Real.log p / p) ≤ 2 * B * (1 / (p : ℝ)) := by
            rw [mul_assoc, mul_one_div]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogB hp0.le)
              (by norm_num)
          linarith [e1 p hp1]
      _ ≤ ∑ p ∈ coreBand B, 2 * B * (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  have hl : ∑ p ∈ loS, Real.log p / ((p : ℝ) - 1) ≤ 2 * (B ^ (1 - oaiEta) + Real.log 4) := by
    have hx1 : (1 : ℝ) ≤ Real.exp (B ^ (1 - oaiEta)) := Real.one_le_exp (by positivity)
    have hm := sum_log_div_le_of_le hx1 loS (by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        have hpp := (mem_primesUpTo'.1 hp1).1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        refine ⟨hpp, ?_⟩
        calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
          _ ≤ Real.exp (B ^ (1 - oaiEta)) := Real.exp_le_exp.2 (not_lt.1 hp2))
    rw [Real.log_exp] at hm
    calc ∑ p ∈ loS, Real.log p / ((p : ℝ) - 1)
        ≤ ∑ p ∈ loS, 2 * (Real.log p / p) :=
          Finset.sum_le_sum fun p hp => e1 p (Finset.mem_filter.1 hp).1
      _ = 2 * ∑ p ∈ loS, (Real.log p / p) := by rw [Finset.mul_sum]
      _ ≤ 2 * (B ^ (1 - oaiEta) + Real.log 4) := by linarith
  have h4 := log_four_lt
  have : B / 2 ≤ 2 * B * coreMass B := by linarith
  by_contra hcon
  push_neg at hcon
  nlinarith

/-- The count of the intervals `(τ^k, τ^{k+1}]` covering `(1, exp(C₀B)]`. -/
lemma interval_count_bound {C₀ B lτ L : ℝ} {K' : ℕ} (hK' : K' = ⌈C₀ * B / lτ⌉₊)
    (hlτ : 0 < lτ) (hlτ1 : lτ < 1) (hC₀1 : 1 ≤ C₀) (hB1 : 1 ≤ B) (hL0 : 0 ≤ L)
    (hK'pos : 0 < K') :
    lτ / (4 * C₀) * L / B ≤ L / (2 * K') := by
  have hC₀B : C₀ ≤ C₀ * B := le_mul_of_one_le_right (by linarith) hB1
  have hq0 : 0 ≤ C₀ * B / lτ := by positivity
  have hK'le : (K' : ℝ) ≤ 2 * (C₀ * B / lτ) := by
    have hq1 : 1 ≤ C₀ * B / lτ := by
      rw [le_div_iff₀ hlτ, one_mul]; linarith
    have := Nat.ceil_lt_add_one hq0
    rw [hK']; linarith
  have hK'0 : (0 : ℝ) < K' := by exact_mod_cast hK'pos
  have hK'le2 : 2 * (K' : ℝ) ≤ 4 * C₀ * B / lτ := by
    have e : 4 * C₀ * B / lτ = 2 * (2 * (C₀ * B / lτ)) := by ring
    rw [e]; linarith
  have e : lτ / (4 * C₀) * L / B = L / (4 * C₀ * B / lτ) := by
    rw [div_div_eq_mul_div]; field_simp
  rw [e]
  exact div_le_div_of_nonneg_left hL0 (by positivity) hK'le2

/-! ### The proof -/

/-- OAI Lemma 11.2 (A divisor interval carrying positive mass), (11.5)–(11.6), in the
normalization (10.1)–(10.6): proved. -/
theorem oaiDivisorIntervalMass_holds : OAIDivisorIntervalMass := by
  intro f₁ f₂ h₁ h₂ hm₁ hm₂ h₁1 h₂1 hs₁ hs₂ τ hτ1 hτ2
  have hA := oaiA_ge
  have hA0 : 0 < oaiA := by linarith
  set C₀ : ℝ := 100 * oaiA with hC₀
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; linarith
  have hlτ : 0 < Real.log τ := Real.log_pos hτ1
  have hlτ1 : Real.log τ < 1 := by
    have : Real.log τ < Real.log 2 := Real.log_lt_log (by linarith) hτ2
    linarith [Real.log_two_lt_d9]
  refine ⟨C₀, Real.log τ / (4 * C₀), hC₀1, by positivity, ?_⟩
  filter_upwards [defect_tail hs₁ hs₂ h₁ h₂ (e := 1 / (16 * oaiA)) (by positivity),
    coreMass_ge, eventually_ge_atTop (3 : ℝ)] with B hdef hcore hB3
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hlogB : 1 ≤ Real.log B := by
    rw [Real.le_log_iff_exp_le hB0]
    have := Real.exp_one_lt_d9; linarith
  set S := bandSet B with hS
  set w : ℕ → ℝ := massWeight B with hw
  set L := oaiL0 B with hL
  set δ : ℕ → ℝ := fun p => 1 - ‖f₁ p‖ * ‖f₂ p‖ with hδ
  set M : Finset ℕ → ℝ := fun T => ∏ q ∈ T, w q with hM
  have hw0 : ∀ p, 0 ≤ w p := bandWeight_nonneg B
  have hM0 : ∀ T, 0 ≤ M T := fun T => Finset.prod_nonneg fun q _ => hw0 q
  have hδ0 : ∀ p, 0 ≤ δ p := fun p => by
    have := mul_le_one₀ (h₁ p) (norm_nonneg _) (h₂ p)
    simp only [hδ]; linarith
  have hδ1 : ∀ p, δ p ≤ 1 := fun p => by
    have := mul_nonneg (norm_nonneg (f₁ p)) (norm_nonneg (f₂ p))
    simp only [hδ]; linarith
  have hSprops : ∀ p ∈ S, p.Prime ∧ B ^ (1 - oaiEps) < Real.log p ∧ Real.log p ≤ B :=
    fun p hp => bandSet_props hB1 hp
  have hrpow1 : 1 ≤ B ^ (1 - oaiEps) := Real.one_le_rpow hB1 (by linarith [oai_params.2.2])
  have hprodL : ∏ q ∈ S, (1 + w q) = L := prod_one_add_bandWeight B
  have hLtot : ∑ T ∈ S.powerset, M T = L := by
    rw [← hprodL, Finset.prod_one_add]
  -- `L₀ ≥ 8`
  have hL8 : 8 ≤ L := by
    have hC : 1 + oaiA * coreMass B ≤ ∏ p ∈ coreBand B, (1 + oaiA / p) := by
      have := one_add_sum_le_prod (coreBand B) (fun p => oaiA / p) (fun p => by positivity)
      rw [coreMass, Finset.mul_sum]
      simpa only [mul_one_div] using this
    have hZ : 1 ≤ ∏ p ∈ centerBand B, (1 + 1 / (p : ℝ)) := by
      have := one_add_sum_le_prod (centerBand B) (fun p => 1 / (p : ℝ))
        (fun p => by positivity)
      have h0 : 0 ≤ ∑ p ∈ centerBand B, 1 / (p : ℝ) := Finset.sum_nonneg fun p _ => by positivity
      linarith
    have hC8 : 8 ≤ ∏ p ∈ coreBand B, (1 + oaiA / p) := by nlinarith
    rw [hL, oaiL0]
    nlinarith
  have hL0 : 0 < L := by linarith
  -- prime sums over `S`
  have hSinv : ∑ p ∈ S, (1 : ℝ) / p ≤ 4 * (Real.log B / Real.log 2 + 1) :=
    sum_inv_le_of_log_le hB1 S fun p hp =>
      ⟨(hSprops p hp).1, by linarith [(hSprops p hp).2.1], (hSprops p hp).2.2⟩
  have hSlog : ∑ p ∈ S, Real.log p / p ≤ B + Real.log 4 := by
    have := sum_log_div_le_of_le (Real.one_le_exp hB0.le) S fun p hp => by
      refine ⟨(hSprops p hp).1, ?_⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hSprops p hp).1.pos
      calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
        _ ≤ Real.exp B := Real.exp_le_exp.2 (hSprops p hp).2.2
    rwa [Real.log_exp] at this
  have hlog2 : Real.log B / Real.log 2 ≤ 2 * Real.log B := by
    have h2 := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]; nlinarith
  -- the three Markov bounds
  have hbad1 : ∑ T ∈ S.powerset with (1 / 2 : ℝ) < ∑ p ∈ T, δ p, M T ≤ L / 8 := by
    have h := sum_powerset_filter_le S w δ hw0 hδ0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [hprodL] at h
    have hsum : ∑ p ∈ S, δ p * w p ≤ 1 / 16 := by
      calc ∑ p ∈ S, δ p * w p ≤ ∑ p ∈ S, oaiA * (δ p / p) := by
            refine Finset.sum_le_sum fun p _ => ?_
            calc δ p * w p ≤ δ p * (oaiA / p) :=
                  mul_le_mul_of_nonneg_left (bandWeight_le B p) (hδ0 p)
              _ = oaiA * (δ p / p) := by ring
        _ = oaiA * ∑ p ∈ S, δ p / p := by rw [Finset.mul_sum]
        _ ≤ oaiA * (1 / (16 * oaiA)) := mul_le_mul_of_nonneg_left hdef hA0.le
        _ = 1 / 16 := by field_simp
    calc _ ≤ L * (∑ p ∈ S, δ p * w p) / (1 / 2) := h
      _ ≤ L * (1 / 16) / (1 / 2) := by gcongr
      _ = L / 8 := by ring
  have hbad2 : ∑ T ∈ S.powerset with C₀ * Real.log B < ∑ p ∈ T, (1 : ℝ), M T ≤ L / 8 := by
    have h := sum_powerset_filter_le S w (fun _ => (1 : ℝ)) hw0 (fun _ => zero_le_one)
      (by positivity : (0 : ℝ) < C₀ * Real.log B)
    rw [hprodL] at h
    have hsum : ∑ p ∈ S, 1 * w p ≤ oaiA * (4 * (2 * Real.log B + 1)) := by
      calc ∑ p ∈ S, 1 * w p ≤ ∑ p ∈ S, oaiA * (1 / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [one_mul, mul_one_div]; exact bandWeight_le B p
        _ = oaiA * ∑ p ∈ S, 1 / (p : ℝ) := by rw [Finset.mul_sum]
        _ ≤ oaiA * (4 * (2 * Real.log B + 1)) := by
            gcongr; linarith
    calc _ ≤ L * (∑ p ∈ S, 1 * w p) / (C₀ * Real.log B) := h
      _ ≤ L * (oaiA * (4 * (2 * Real.log B + 1))) / (C₀ * Real.log B) := by gcongr
      _ ≤ L / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), hC₀]
          have : oaiA * (4 * (2 * Real.log B + 1)) * 8 ≤ 100 * oaiA * Real.log B := by
            nlinarith
          nlinarith
  have hbad3 : ∑ T ∈ S.powerset with C₀ * B < ∑ p ∈ T, Real.log (p : ℕ), M T ≤ L / 8 := by
    have h := sum_powerset_filter_le S w (fun p => Real.log p) hw0
      (fun p => Real.log_natCast_nonneg p) (by positivity : (0 : ℝ) < C₀ * B)
    rw [hprodL] at h
    have hsum : ∑ p ∈ S, Real.log p * w p ≤ oaiA * (2 * B) := by
      calc ∑ p ∈ S, Real.log p * w p ≤ ∑ p ∈ S, oaiA * (Real.log p / p) := by
            refine Finset.sum_le_sum fun p _ => ?_
            calc Real.log p * w p ≤ Real.log p * (oaiA / p) :=
                  mul_le_mul_of_nonneg_left (bandWeight_le B p) (Real.log_natCast_nonneg p)
              _ = oaiA * (Real.log p / p) := by ring
        _ = oaiA * ∑ p ∈ S, Real.log p / p := by rw [Finset.mul_sum]
        _ ≤ oaiA * (2 * B) := by
            gcongr; linarith [log_four_lt]
    calc _ ≤ L * (∑ p ∈ S, Real.log p * w p) / (C₀ * B) := h
      _ ≤ L * (oaiA * (2 * B)) / (C₀ * B) := by gcongr
      _ ≤ L / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), hC₀]
          have : oaiA * (2 * B) * 8 ≤ 100 * oaiA * B := by nlinarith
          nlinarith
  have hempty : ∑ T ∈ S.powerset with ¬ T.Nonempty, M T = 1 := by
    have : S.powerset.filter (fun T => ¬ T.Nonempty) = {∅} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    rw [this, Finset.sum_singleton]
    simp [hM]
  -- the good sets
  set G := S.powerset.filter (fun T => T.Nonempty ∧ ∑ p ∈ T, δ p ≤ 1 / 2 ∧
    ∑ p ∈ T, (1 : ℝ) ≤ C₀ * Real.log B ∧ ∑ p ∈ T, Real.log p ≤ C₀ * B) with hG
  have hGmass : L / 2 ≤ ∑ T ∈ G, M T := by
    have hsplit : ∑ T ∈ S.powerset, M T ≤ ∑ T ∈ G, M T +
        ∑ T ∈ S.powerset with ¬ T.Nonempty, M T +
        ∑ T ∈ S.powerset with (1 / 2 : ℝ) < ∑ p ∈ T, δ p, M T +
        ∑ T ∈ S.powerset with C₀ * Real.log B < ∑ p ∈ T, (1 : ℝ), M T +
        ∑ T ∈ S.powerset with C₀ * B < ∑ p ∈ T, Real.log (p : ℕ), M T := by
      rw [hG]
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ => ?_
      have hi : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then M T else 0) := fun P _ => by
        split_ifs
        · exact hM0 T
        · exact le_rfl
      have i1 := hi (¬ T.Nonempty)
      have i2 := hi ((1 / 2 : ℝ) < ∑ p ∈ T, δ p)
      have i3 := hi (C₀ * Real.log B < ∑ p ∈ T, (1 : ℝ))
      have i4 := hi (C₀ * B < ∑ p ∈ T, Real.log p)
      by_cases hg : T.Nonempty ∧ ∑ p ∈ T, δ p ≤ 1 / 2 ∧
          ∑ p ∈ T, (1 : ℝ) ≤ C₀ * Real.log B ∧ ∑ p ∈ T, Real.log p ≤ C₀ * B
      · rw [if_pos hg]; linarith
      · rw [if_neg hg]
        have hor : ¬ T.Nonempty ∨ (1 / 2 : ℝ) < ∑ p ∈ T, δ p ∨
            C₀ * Real.log B < ∑ p ∈ T, (1 : ℝ) ∨ C₀ * B < ∑ p ∈ T, Real.log p := by
          by_contra hc
          push_neg at hc
          exact hg ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
        rcases hor with h | h | h | h
        · rw [if_pos h]; linarith
        · rw [if_pos h]; linarith
        · rw [if_pos h]; linarith
        · rw [if_pos h]; linarith
    rw [hLtot, hempty] at hsplit
    linarith
  -- the intervals `(τ^k, τ^{k+1}]`
  set ℓ : Finset ℕ → ℝ := fun T => ∑ p ∈ T, Real.log p with hℓ
  set K' : ℕ := ⌈C₀ * B / Real.log τ⌉₊ with hK'
  set k : Finset ℕ → ℕ := fun T => ⌈ℓ T / Real.log τ⌉₊ - 1 with hk
  have hGprops : ∀ T ∈ G, (∀ p ∈ T, p ∈ S) ∧ T.Nonempty ∧ ∑ p ∈ T, δ p ≤ 1 / 2 ∧
      ∑ p ∈ T, (1 : ℝ) ≤ C₀ * Real.log B ∧ ℓ T ≤ C₀ * B := by
    intro T hT
    rw [hG, Finset.mem_filter, Finset.mem_powerset] at hT
    exact ⟨fun p hp => hT.1 hp, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2⟩
  have hkprops : ∀ T ∈ G, k T < K' ∧ (k T : ℝ) * Real.log τ < ℓ T ∧
      ℓ T ≤ ((k T : ℝ) + 1) * Real.log τ := by
    intro T hT
    obtain ⟨hTS, hne, _, _, hℓB⟩ := hGprops T hT
    have hℓ0 : 0 < ℓ T := Finset.sum_pos (fun p hp => Real.log_pos (by
      exact_mod_cast (hSprops p (hTS p hp)).1.one_lt)) hne
    set x := ℓ T / Real.log τ with hx
    have hx0 : 0 < x := div_pos hℓ0 hlτ
    have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx0).ne'
    have hk1 : k T + 1 = ⌈x⌉₊ := by
      have : k T = ⌈x⌉₊ - 1 := rfl
      omega
    have hlt : (k T : ℝ) < x := Nat.lt_ceil.1 (by omega)
    have hle : x ≤ (k T : ℝ) + 1 := by
      have := Nat.le_ceil x
      rw [← hk1] at this; push_cast at this; exact this
    refine ⟨?_, ?_, ?_⟩
    · have h1 : x ≤ C₀ * B / Real.log τ := div_le_div_of_nonneg_right hℓB hlτ.le
      have h2 : C₀ * B / Real.log τ ≤ (K' : ℝ) := Nat.le_ceil _
      have : (k T : ℝ) < K' := by linarith
      exact_mod_cast this
    · rw [hx, lt_div_iff₀ hlτ] at hlt; exact hlt
    · rw [hx, div_le_iff₀ hlτ] at hle; exact hle
  have hmaps : ∀ T ∈ G, k T ∈ Finset.range K' := fun T hT =>
    Finset.mem_range.2 (hkprops T hT).1
  have hK'pos : 0 < K' := Nat.ceil_pos.2 (by positivity)
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps M
  have hle_sum : ∑ _j ∈ Finset.range K', L / (2 * K') ≤
      ∑ j ∈ Finset.range K', ∑ T ∈ G with k T = j, M T := by
    rw [hfib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (K' : ℝ) * (L / (2 * K')) = L / 2 := by
      field_simp
    rw [this]; exact hGmass
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.2 hK'pos.ne') hle_sum
  set Fib := G.filter (fun T => k T = j) with hFib
  have hFibpos : 0 < ∑ T ∈ Fib, M T := lt_of_lt_of_le (by positivity) hj
  have hFibne : Fib.Nonempty := Finset.nonempty_of_sum_ne_zero hFibpos.ne'
  have hFibprops : ∀ T ∈ Fib, T ∈ G ∧ k T = j := fun T hT => Finset.mem_filter.1 hT
  have hTprime : ∀ T ∈ Fib, ∀ p ∈ T, p.Prime := fun T hT p hp =>
    (hSprops p ((hGprops T (hFibprops T hT).1).1 p hp)).1
  have hτj : ∀ i : ℕ, Real.exp ((i : ℝ) * Real.log τ) = τ ^ i := fun i => by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hdexp : ∀ T ∈ Fib, ((∏ p ∈ T, p : ℕ) : ℝ) = Real.exp (ℓ T) := fun T hT =>
    cast_prod_eq_exp_sum T fun p hp => (hTprime T hT p hp).pos
  have hwin : ∀ T ∈ Fib, τ ^ j < ((∏ p ∈ T, p : ℕ) : ℝ) ∧
      ((∏ p ∈ T, p : ℕ) : ℝ) ≤ τ * τ ^ j := by
    intro T hT
    obtain ⟨hTG, hkT⟩ := hFibprops T hT
    obtain ⟨_, h1, h2⟩ := hkprops T hTG
    rw [hkT] at h1 h2
    rw [hdexp T hT, ← hτj j]
    refine ⟨Real.exp_lt_exp.2 h1, ?_⟩
    rw [hτj j, mul_comm, ← pow_succ, ← hτj (j + 1)]
    push_cast
    exact Real.exp_le_exp.2 h2
  set D := Fib.image (fun T => ∏ p ∈ T, p) with hD
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) Fib := by
    intro T₁ h₁' T₂ h₂' heq
    have e1 := Nat.primeFactors_prod (hTprime T₁ h₁')
    have e2 := Nat.primeFactors_prod (hTprime T₂ h₂')
    simp only at heq
    rw [← e1, ← e2, heq]
  have hτj1 : 1 ≤ τ ^ j := one_le_pow₀ hτ1.le
  refine ⟨τ ^ j, D, ⟨hτj1, ?_, ?_⟩, ?_, ?_⟩
  · -- `H ≤ exp(C₀ B)`
    obtain ⟨T₀, hT₀⟩ := hFibne
    have h1 := (hwin T₀ hT₀).1
    rw [hdexp T₀ hT₀] at h1
    have h2 := (hGprops T₀ (hFibprops T₀ hT₀).1).2.2.2.2
    exact le_trans h1.le (Real.exp_le_exp.2 h2)
  · intro d hd
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨hTS, _, _, hcard, _⟩ := hGprops T (hFibprops T hT).1
    obtain ⟨hw1, hw2⟩ := hwin T hT
    refine ⟨squarefree_prod_primes T (hTprime T hT), ?_, ?_, hw1, hw2, ?_⟩
    · rw [Nat.primeFactors_prod (hTprime T hT)]; exact hTS
    · have : (1 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ) := lt_of_le_of_lt hτj1 hw1
      exact_mod_cast this
    · rw [Nat.primeFactors_prod (hTprime T hT)]
      have hc : (T.card : ℝ) = ∑ p ∈ T, (1 : ℝ) := by simp
      have : ((T.card : ℤ) : ℝ) ≤ ((⌈C₀ * Real.log B⌉ : ℤ) : ℝ) := by
        push_cast
        linarith [Int.le_ceil (C₀ * Real.log B)]
      exact_mod_cast this
  · -- (11.5)
    intro d hd
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨_, _, hδT, _, _⟩ := hGprops T (hFibprops T hT).1
    rw [coprimeMultiplicative_prod_primes hm₁ h₁1 T (hTprime T hT),
      coprimeMultiplicative_prod_primes hm₂ h₂1 T (hTprime T hT), norm_mul, norm_prod,
      norm_prod, ← Finset.prod_mul_distrib]
    have e : ∀ p ∈ T, ‖f₁ p‖ * ‖f₂ p‖ = 1 - δ p := fun p _ => by simp only [hδ]; ring
    rw [Finset.prod_congr rfl e]
    have := one_sub_sum_le_prod T δ hδ0 hδ1
    linarith
  · -- (11.6)
    rw [hD, Finset.sum_image hinj]
    have e : ∀ T ∈ Fib, oaiA ^ omegaCore B (∏ p ∈ T, p) / ((∏ p ∈ T, p : ℕ) : ℝ) = M T :=
      fun T hT => (prod_bandWeight_eq B T (hTprime T hT)).symm
    rw [Finset.sum_congr rfl e]
    refine le_trans ?_ hj
    exact interval_count_bound hK' hlτ hlτ1 hC₀1 hB1 hL0.le hK'pos

end

end GelfondSarnak.MorphicInputs
