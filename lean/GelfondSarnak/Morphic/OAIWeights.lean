import GelfondSarnak.Morphic.OAITraceAvg
import GelfondSarnak.MorphicInputs.OAIMassProof

/-!
# Vertex weights, periodicity and the degree bound: OAI (10.7) and (17.4)

* `resAvg_prod_one_add`: `E ∏_{p∈S} (1 + c_p 1_{p∣n}) = ∏_{p∈S} (1 + c_p/p)` ("Both identities
  follow by independence of the prime coordinates"); here proved by expanding the product and
  counting multiples of `∏_{p∈T} p` in a full period;
* `resAvg_oaiW`: `E W = L₀`; `resAvg_oaiW_sq_le`: `E W² ≤ exp(((1 + A)² + 2) ∑_{p∈S} 1/p)`
  (10.7);
* periodicity modulo `Q_B` of `W`, the edge weights with permitted cutoffs, `K_d` and the
  integrand `Ψ_d` of (13.4);
* `abs_edgeWeight_le_gammaW`, `sum_gammaW_le`: the degree bound (17.4),
  `∑_{d∈D} |g_d(x, x ± hd)| ≤ W(x) e^{θ v_Z}` ("Dropping cutoffs and extending the sum to every
  squarefree product of primes in `S`").
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators

/-! ### `Q_B` -/

theorem bandSet_prime {B : ℝ} {p : ℕ} (hp : p ∈ bandSet B) : p.Prime := by
  rcases Finset.mem_union.1 hp with h | h
  · simp only [coreBand, Finset.mem_filter] at h; exact h.2.1
  · simp only [centerBand, Finset.mem_filter] at h; exact h.2.1

theorem oaiQ_pos (B : ℝ) : 0 < oaiQ B :=
  Finset.prod_pos fun p hp => (bandSet_prime hp).pos

theorem dvd_oaiQ {B : ℝ} {p : ℕ} (hp : p ∈ bandSet B) : p ∣ oaiQ B :=
  Finset.dvd_prod_of_mem _ hp

theorem dvd_oaiQ_int {B : ℝ} {p : ℕ} (hp : p ∈ bandSet B) : (p : ℤ) ∣ (oaiQ B : ℤ) :=
  Int.natCast_dvd_natCast.2 (dvd_oaiQ hp)

theorem coreBand_sub (B : ℝ) : coreBand B ⊆ bandSet B := Finset.subset_union_left

theorem centerBand_sub (B : ℝ) : centerBand B ⊆ bandSet B := Finset.subset_union_right

/-! ### Averages of products over the primes of `S` -/

/-- Multiples of `m ∣ Q` in a full period. -/
theorem card_filter_dvd_range {m Q : ℕ} (hm : 0 < m) (hmQ : m ∣ Q) :
    ((Finset.range Q).filter (fun n => m ∣ n)).card = Q / m := by
  obtain ⟨q, rfl⟩ := hmQ
  rw [Nat.mul_div_cancel_left q hm]
  have e : (Finset.range (m * q)).filter (fun n => m ∣ n) =
      (Finset.range q).image (fun j => m * j) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hn, j, rfl⟩
      exact ⟨j, by nlinarith [Nat.lt_of_mul_lt_mul_left hn], rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hj hm, dvd_mul_right _ _⟩
  rw [e, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hm hab),
    Finset.card_range]

/-- `∏_{p∈T} 1_{p∣n} = 1_{∏T ∣ n}` for a set of primes. -/
theorem prod_ind_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (n : ℕ) :
    ∏ p ∈ T, (if (p : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) =
      if (∏ p ∈ T, p) ∣ n then 1 else 0 := by
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact Finset.prod_primes_dvd n (fun p hp => (hT p hp).prime)
      (fun p hp => Int.natCast_dvd_natCast.1 (h p hp))
  · intro h p hp
    exact Int.natCast_dvd_natCast.2 ((Finset.dvd_prod_of_mem _ hp).trans h)

/-- `E ∏_{p∈S} (1 + c_p 1_{p∣n}) = ∏_{p∈S} (1 + c_p/p)`. -/
theorem resAvg_prod_one_add (B : ℝ) (c : ℕ → ℝ) :
    resAvg B (fun n => ∏ p ∈ bandSet B, (1 + c p * if (p : ℤ) ∣ n then 1 else 0)) =
      ∏ p ∈ bandSet B, (1 + c p / p) := by
  have hQ := oaiQ_pos B
  have hQr : (0 : ℝ) < oaiQ B := by exact_mod_cast hQ
  have hprime : ∀ p ∈ bandSet B, p.Prime := fun p hp => bandSet_prime hp
  unfold resAvg
  simp_rw [Finset.prod_one_add]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ bandSet B := Finset.mem_powerset.1 hT
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hprime p (hTS hp)
  have hprodpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hTp p hp).pos
  have hdvdQ : (∏ p ∈ T, p) ∣ oaiQ B := Finset.prod_dvd_prod_of_subset _ _ _ hTS
  simp_rw [Finset.prod_mul_distrib, prod_ind_dvd hTp, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_dvd_range hprodpos hdvdQ,
    nsmul_eq_mul, Nat.cast_div hdvdQ (by exact_mod_cast hprodpos.ne'), Finset.prod_div_distrib]
  push_cast
  field_simp

/-! ### `E W = L₀` and `E W²` -/

/-- The weight as a product over `S`. -/
theorem oaiW_eq_prod (B : ℝ) (x : ℤ) :
    oaiW B x = ∏ p ∈ bandSet B,
      (1 + (if p ∈ coreBand B then oaiA else 1) * if (p : ℤ) ∣ x then 1 else 0) := by
  unfold oaiW bandSet
  rw [Finset.prod_union (disjoint_coreBand_centerBand B)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    simp only [hp, if_true]; split_ifs <;> ring
  · refine Finset.prod_congr rfl fun p hp => ?_
    have : p ∉ coreBand B := Finset.disjoint_right.1 (disjoint_coreBand_centerBand B) hp
    simp only [this, if_false]; split_ifs <;> ring

theorem oaiW_sq_eq_prod (B : ℝ) (x : ℤ) :
    oaiW B x ^ 2 = ∏ p ∈ bandSet B,
      (1 + (if p ∈ coreBand B then (1 + oaiA) ^ 2 - 1 else 3) *
        if (p : ℤ) ∣ x then 1 else 0) := by
  rw [oaiW_eq_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- (10.6)–(10.7): `E W = L₀`. -/
theorem resAvg_oaiW (B : ℝ) : resAvg B (oaiW B) = oaiL0 B := by
  have : oaiW B = fun n => ∏ p ∈ bandSet B,
      (1 + (if p ∈ coreBand B then oaiA else 1) * if (p : ℤ) ∣ n then 1 else 0) :=
    funext (oaiW_eq_prod B)
  rw [this, resAvg_prod_one_add, oaiL0, bandSet,
    Finset.prod_union (disjoint_coreBand_centerBand B)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => by simp [hp]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have : p ∉ coreBand B := Finset.disjoint_right.1 (disjoint_coreBand_centerBand B) hp
    simp [this]

/-- `∑_{p∈S} 1/p`. -/
def bandMass (B : ℝ) : ℝ := ∑ p ∈ bandSet B, (1 : ℝ) / p

theorem bandMass_nonneg (B : ℝ) : 0 ≤ bandMass B :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- (10.7): `E W² ≤ exp(((1 + A)² + 2) ∑_{p∈S} 1/p)`. -/
theorem resAvg_oaiW_sq_le (B : ℝ) :
    resAvg B (fun n => oaiW B n ^ 2) ≤ Real.exp (((1 + oaiA) ^ 2 + 2) * bandMass B) := by
  have : (fun n => oaiW B n ^ 2) = fun n => ∏ p ∈ bandSet B,
      (1 + (if p ∈ coreBand B then (1 + oaiA) ^ 2 - 1 else 3) *
        if (p : ℤ) ∣ n then 1 else 0) := funext (oaiW_sq_eq_prod B)
  rw [this, resAvg_prod_one_add]
  have hA : 0 < oaiA := Real.exp_pos _
  have hc : ∀ p : ℕ, 0 ≤ (if p ∈ coreBand B then (1 + oaiA) ^ 2 - 1 else 3) / (p : ℝ) ∧
      (if p ∈ coreBand B then (1 + oaiA) ^ 2 - 1 else 3) / (p : ℝ) ≤
        ((1 + oaiA) ^ 2 + 2) * (1 / p) := by
    intro p
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    split_ifs
    · constructor
      · exact div_nonneg (by nlinarith) hp
      · rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hp
    · constructor
      · positivity
      · rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) hp
  calc ∏ p ∈ bandSet B, (1 + (if p ∈ coreBand B then (1 + oaiA) ^ 2 - 1 else 3) / (p : ℝ))
      ≤ Real.exp (∑ p ∈ bandSet B, (if p ∈ coreBand B then (1 + oaiA) ^ 2 - 1 else 3) /
          (p : ℝ)) := Real.prod_one_add_le_exp_sum _ fun p => (hc p).1
    _ ≤ Real.exp (((1 + oaiA) ^ 2 + 2) * bandMass B) := by
        rw [bandMass, Finset.mul_sum]
        exact Real.exp_le_exp.2 (Finset.sum_le_sum fun p _ => (hc p).2)

theorem oaiL0_ge_one (B : ℝ) : 1 ≤ oaiL0 B := by
  unfold oaiL0
  have hA : 0 < oaiA := Real.exp_pos _
  have h1 : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ, (∀ p, 0 ≤ f p) → 1 ≤ ∏ p ∈ s, (1 + f p) := by
    intro s f hf
    calc (1 : ℝ) = ∏ _p ∈ s, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ s, (1 + f p) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => by linarith [hf p]
  exact one_le_mul_of_one_le_of_one_le (h1 _ (fun p => oaiA / p) fun p => by positivity)
    (h1 _ (fun p => 1 / (p : ℝ)) fun p => by positivity)

/-! ### Periodicity modulo `Q_B` -/

theorem ind_dvd_add_period {B : ℝ} {p : ℕ} (hp : p ∈ bandSet B) (x : ℤ) :
    ((p : ℤ) ∣ x + oaiQ B ↔ (p : ℤ) ∣ x) := by
  have := dvd_oaiQ_int hp
  constructor
  · intro h; have := dvd_sub h this; simpa using this
  · intro h; exact dvd_add h this

theorem oaiW_periodic (B : ℝ) (x : ℤ) : oaiW B (x + oaiQ B) = oaiW B x := by
  unfold oaiW
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [if_congr (ind_dvd_add_period (coreBand_sub B hp) x) rfl rfl]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [if_congr (ind_dvd_add_period (centerBand_sub B hp) x) rfl rfl]

theorem coreDivisor_dvd_oaiQ (B : ℝ) (d : ℕ) : coreDivisor B d ∣ oaiQ B :=
  Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.inter_subset_right.trans (coreBand_sub B))

/-- A permitted cutoff is periodic modulo `Q_B`. -/
theorem cutoff_periodic {B T : ℝ} {d : ℕ} {w : ℤ → ℝ} (hw : IsPermittedCutoff B T d w)
    (x : ℤ) : w (x + oaiQ B) = w x := by
  refine hw.2.1 _ _ fun p hp => ?_
  have h0 : ((oaiQ B : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).2 (dvd_oaiQ (coreBand_sub B hp))
  push_cast
  rw [h0, add_zero]

theorem edgeWeight_periodic (B : ℝ) (d : ℕ) {w : ℤ → ℝ} (hw : ∀ x, w (x + oaiQ B) = w x)
    (x y : ℤ) : edgeWeight B d w (x + oaiQ B) (y + oaiQ B) = edgeWeight B d w x y := by
  unfold edgeWeight
  have hC : ((coreDivisor B d : ℤ) ∣ x + oaiQ B ↔ (coreDivisor B d : ℤ) ∣ x) := by
    have := Int.natCast_dvd_natCast.2 (coreDivisor_dvd_oaiQ B d)
    constructor
    · intro h; have := dvd_sub h this; simpa using this
    · intro h; exact dvd_add h this
  rw [hw, hw, if_congr hC rfl rfl]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [if_congr (ind_dvd_add_period (centerBand_sub B (Finset.mem_inter.1 hp).2) x) rfl rfl]

theorem lineKernel_periodic (B : ℝ) (h : ℕ) {n : ℕ} {D : Finset ℕ} {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, ∀ x, w d (x + oaiQ B) = w d x) (σ : Fin n → Bool) (e : Fin n → D) (x : ℤ) :
    lineKernel B h w σ e (x + oaiQ B) = lineKernel B h w σ e x := by
  unfold lineKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  have hw' := hw (e i) (e i).2
  rw [show x + oaiQ B + lineOffset h σ e i = x + lineOffset h σ e i + oaiQ B by ring,
    show x + oaiQ B + lineOffset h σ e ((i : ℕ) + 1) =
      x + lineOffset h σ e ((i : ℕ) + 1) + oaiQ B by ring,
    edgeWeight_periodic B _ hw', oaiW_periodic]

theorem linePsi_periodic (B : ℝ) (h : ℕ) {n : ℕ} {D : Finset ℕ} {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, ∀ x, w d (x + oaiQ B) = w d x) {Y : Set ℤ}
    (hY : ∀ x : ℤ, x + (oaiQ B : ℤ) ∈ Y ↔ x ∈ Y) (σ : Fin n → Bool) (e : Fin n → D) (x : ℤ) :
    linePsi B h w Y σ e (x + oaiQ B) = linePsi B h w Y σ e x := by
  unfold linePsi
  rw [lineKernel_periodic B h hw]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show x + oaiQ B + lineOffset h σ e j = x + lineOffset h σ e j + oaiQ B by ring]
  unfold yInd Set.indicator
  by_cases h1 : x + lineOffset h σ e j ∈ Y
  · rw [if_pos ((hY _).2 h1), if_pos h1]
  · rw [if_neg (fun h2 => h1 ((hY _).1 h2)), if_neg h1]

/-! ### The degree bound (17.4) -/

theorem oaiTheta_div_le' {p : ℕ} : 0 ≤ oaiTheta / p ∧ oaiTheta / p ≤ 1 / 4 := by
  unfold oaiTheta
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact div_le_self (by norm_num) (by exact_mod_cast hp)

/-- `|1_{p∣x} − θ/p| ≤ 1`, with the sharper bounds used in (17.4). -/
theorem abs_center_factor (p : ℕ) (hp : 2 ≤ p) (P : Prop) [Decidable P] :
    |(if P then (1 : ℝ) else 0) - oaiTheta / p| ≤ (if P then 2 else 1) * Real.exp (oaiTheta / p)
      - 1 := by
  have hθ : 0 ≤ oaiTheta / p ∧ oaiTheta / p ≤ 1 / 4 := oaiTheta_div_le'
  have he := Real.add_one_le_exp (oaiTheta / p)
  split_ifs
  · rw [abs_of_nonneg (by linarith)]; nlinarith
  · rw [zero_sub, abs_neg, abs_of_nonneg hθ.1]; linarith

/-- `γ_d(x) = A^{ω_C(d)} 1_{d_C ∣ x} ∏_{p∣d, p∈Z} |1_{p∣x} − θ/p|`, an upper bound for
`|g_d(x, y)|` depending only on `x`. -/
def gammaW (B : ℝ) (d : ℕ) (x : ℤ) : ℝ :=
  oaiA ^ omegaCore B d * (if (coreDivisor B d : ℤ) ∣ x then 1 else 0) *
    ∏ p ∈ d.primeFactors ∩ centerBand B, |(if (p : ℤ) ∣ x then (1 : ℝ) else 0) - oaiTheta / p|

theorem abs_edgeWeight_le_gammaW (B : ℝ) (d : ℕ) {w : ℤ → ℝ} (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (x y : ℤ) : |edgeWeight B d w x y| ≤ gammaW B d x := by
  unfold edgeWeight gammaW
  have hA : 0 ≤ oaiA ^ omegaCore B d := pow_nonneg (Real.exp_pos _).le _
  have hI : 0 ≤ (if (coreDivisor B d : ℤ) ∣ x then (1 : ℝ) else 0) := by split_ifs <;> simp
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg (hw x).1,
    abs_of_nonneg (hw y).1, abs_of_nonneg hI, Finset.abs_prod]
  have hP : 0 ≤ ∏ p ∈ d.primeFactors ∩ centerBand B,
      |(if (p : ℤ) ∣ x then (1 : ℝ) else 0) - oaiTheta / p| :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hwxy : w x * w y ≤ 1 := by nlinarith [hw x, hw y]
  have hwxy0 : 0 ≤ w x * w y := mul_nonneg (hw x).1 (hw y).1
  calc w x * w y * oaiA ^ omegaCore B d * (if (coreDivisor B d : ℤ) ∣ x then (1 : ℝ) else 0) *
        ∏ p ∈ d.primeFactors ∩ centerBand B,
          |(if (p : ℤ) ∣ x then (1 : ℝ) else 0) - oaiTheta / p|
      = (w x * w y) * (oaiA ^ omegaCore B d *
          (if (coreDivisor B d : ℤ) ∣ x then (1 : ℝ) else 0) *
          ∏ p ∈ d.primeFactors ∩ centerBand B,
            |(if (p : ℤ) ∣ x then (1 : ℝ) else 0) - oaiTheta / p|) := by ring
    _ ≤ 1 * (oaiA ^ omegaCore B d * (if (coreDivisor B d : ℤ) ∣ x then (1 : ℝ) else 0) *
          ∏ p ∈ d.primeFactors ∩ centerBand B,
            |(if (p : ℤ) ∣ x then (1 : ℝ) else 0) - oaiTheta / p|) :=
        mul_le_mul_of_nonneg_right hwxy (by positivity)
    _ = _ := one_mul _

theorem gammaW_congr (B : ℝ) (d : ℕ) {x y : ℤ} (hxy : (d : ℤ) ∣ y - x) :
    gammaW B d x = gammaW B d y := by
  unfold gammaW
  have hC : ((coreDivisor B d : ℤ) ∣ x ↔ (coreDivisor B d : ℤ) ∣ y) := by
    have h1 : (coreDivisor B d : ℤ) ∣ y - x :=
      (Int.natCast_dvd_natCast.2 (coreDivisor_dvd B d)).trans hxy
    constructor
    · intro hx; have := dvd_add hx h1; simpa using this
    · intro hy; have := dvd_sub hy h1; simpa using this
  rw [if_congr hC rfl rfl]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.1 hp).1
  have h1 : (p : ℤ) ∣ y - x := (Int.natCast_dvd_natCast.2 hpd).trans hxy
  have hZ : ((p : ℤ) ∣ x ↔ (p : ℤ) ∣ y) := by
    constructor
    · intro hx; have := dvd_add hx h1; simpa using this
    · intro hy; have := dvd_sub hy h1; simpa using this
  rw [if_congr hZ rfl rfl]

/-- The local factors `λ_p(x)`: `A 1_{p∣x}` on the core band, `|1_{p∣x} − θ/p|` otherwise. -/
def lamW (B : ℝ) (p : ℕ) (x : ℤ) : ℝ :=
  if p ∈ coreBand B then oaiA * (if (p : ℤ) ∣ x then 1 else 0)
  else |(if (p : ℤ) ∣ x then (1 : ℝ) else 0) - oaiTheta / p|

theorem lamW_nonneg (B : ℝ) (p : ℕ) (x : ℤ) : 0 ≤ lamW B p x := by
  unfold lamW
  have hA : 0 < oaiA := Real.exp_pos _
  split_ifs <;> first | positivity | simp [hA.le] | exact abs_nonneg _

theorem prod_ind_dvd_int {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (x : ℤ) :
    ∏ p ∈ T, (if (p : ℤ) ∣ x then (1 : ℝ) else 0) =
      if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ x then 1 else 0 := by
  rw [Finset.prod_boole]
  congr 1
  apply propext
  rw [Int.natCast_dvd]
  constructor
  · intro h
    exact Finset.prod_primes_dvd _ (fun p hp => (hT p hp).prime)
      (fun p hp => Int.natCast_dvd.1 (h p hp))
  · intro h p hp
    exact Int.natCast_dvd.2 ((Finset.dvd_prod_of_mem _ hp).trans h)

theorem gammaW_eq_prod (B : ℝ) {d : ℕ} (hS : ∀ p ∈ d.primeFactors, p ∈ bandSet B) (x : ℤ) :
    gammaW B d x = ∏ p ∈ d.primeFactors, lamW B p x := by
  have hsplit : d.primeFactors = (d.primeFactors ∩ coreBand B) ∪
      (d.primeFactors ∩ centerBand B) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hp
      rcases Finset.mem_union.1 (hS p hp) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint (d.primeFactors ∩ coreBand B) (d.primeFactors ∩ centerBand B) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right
        (disjoint_coreBand_centerBand B))
  have hprime : ∀ p ∈ d.primeFactors ∩ coreBand B, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1
  rw [hsplit, Finset.prod_union hdisj, gammaW]
  congr 1
  · rw [Finset.prod_congr rfl fun p hp => (show lamW B p x = oaiA *
        (if (p : ℤ) ∣ x then 1 else 0) by simp [lamW, (Finset.mem_inter.1 hp).2]),
      Finset.prod_mul_distrib, Finset.prod_const, prod_ind_dvd_int hprime]
    rfl
  · refine Finset.prod_congr rfl fun p hp => ?_
    have : p ∉ coreBand B :=
      Finset.disjoint_right.1 (disjoint_coreBand_centerBand B) (Finset.mem_inter.1 hp).2
    simp [lamW, this]

/-- `v_Z = ∑_{p∈Z} 1/p`. -/
def centerMass (B : ℝ) : ℝ := ∑ p ∈ centerBand B, (1 : ℝ) / p

/-- (17.4): `∑_{d∈D} γ_d(x) ≤ W(x) e^{θ v_Z}` for every admissible family. -/
theorem sum_gammaW_le {B τ C₀ H : ℝ} {D : Finset ℕ} (hD : IsAdmissibleFamily B τ C₀ H D)
    (hB : 1 ≤ B) (x : ℤ) :
    ∑ d ∈ D, gammaW B d x ≤ oaiW B x * Real.exp (oaiTheta * centerMass B) := by
  have hDS : ∀ d ∈ D, d.primeFactors ∈ (bandSet B).powerset := fun d hd =>
    Finset.mem_powerset.2 fun p hp => (hD.2.2 d hd).2.1 p hp
  have hinj : Set.InjOn Nat.primeFactors D := by
    intro d₁ h₁ d₂ h₂ he
    rw [← Nat.prod_primeFactors_of_squarefree (hD.2.2 d₁ h₁).1,
      ← Nat.prod_primeFactors_of_squarefree (hD.2.2 d₂ h₂).1, he]
  calc ∑ d ∈ D, gammaW B d x = ∑ d ∈ D, ∏ p ∈ d.primeFactors, lamW B p x :=
        Finset.sum_congr rfl fun d hd => gammaW_eq_prod B (hD.2.2 d hd).2.1 x
    _ = ∑ T ∈ D.image Nat.primeFactors, ∏ p ∈ T, lamW B p x :=
        (Finset.sum_image (f := fun T => ∏ p ∈ T, lamW B p x) hinj).symm
    _ ≤ ∑ T ∈ (bandSet B).powerset, ∏ p ∈ T, lamW B p x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ =>
          Finset.prod_nonneg fun p _ => lamW_nonneg B p x
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hT
        exact hDS d hd
    _ = ∏ p ∈ bandSet B, (1 + lamW B p x) := (Finset.prod_one_add _).symm
    _ ≤ oaiW B x * Real.exp (oaiTheta * centerMass B) := by
        have hA : 0 < oaiA := Real.exp_pos _
        rw [bandSet, Finset.prod_union (disjoint_coreBand_centerBand B), oaiW, mul_assoc]
        refine mul_le_mul (le_of_eq (Finset.prod_congr rfl fun p hp => ?_)) ?_
          (Finset.prod_nonneg fun p _ => by linarith [lamW_nonneg B p x])
          (Finset.prod_nonneg fun p _ => by split_ifs <;> linarith)
        · simp only [lamW, hp, if_true]; split_ifs <;> ring
        · rw [centerMass, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun p _ => by linarith [lamW_nonneg B p x])
            fun p hp => ?_
          have hnc : p ∉ coreBand B :=
            Finset.disjoint_right.1 (disjoint_coreBand_centerBand B) hp
          have hp2 : 2 ≤ p := by
            simp only [centerBand, Finset.mem_filter] at hp; exact hp.2.1.two_le
          simp only [lamW, hnc, if_false]
          have := abs_center_factor p hp2 ((p : ℤ) ∣ x)
          rw [mul_one_div]
          linarith

end

end GelfondSarnak.Morphic
