import GelfondSarnak.Morphic.OAIPeriodAvg

/-!
# Independence of the prime coordinates of `ℤ/Q_B ℤ`

OAI, Section 10: "We use the uniform probability space `ℤ/Q_Bℤ`"; its residue coordinates at
the primes of `S` are independent by the Chinese remainder theorem. This file proves the
product formula used throughout Sections 13–16 of the preprint:

* `sum_range_mul_crt`: for coprime `a, b`, a full-period sum of `f(n) g(n)` with `f` of period
  `a` and `g` of period `b` splits as `(∑_{r<a} f r)(∑_{s<b} g s)`;
* `resAvg_prod_periodic`: `E ∏_{p∈T} φ_p(n) = ∏_{p∈T} p⁻¹ ∑_{r<p} φ_p(r)` for `T ⊆ S` and
  `φ_p` of period `p`;
* `resAvg_prod_dvd_le`: a product of nonnegative factors `φ_q ≤ 1_{q ∣ n + c_q}` has average at
  most `∏_{q∈T} 1/q` ("fixes one residue at each prime in `Π`; ... its measure is `∏ q⁻¹`",
  Definition 13.1).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators

/-- CRT splitting of a full-period sum. -/
theorem sum_range_mul_crt {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (f g : ℤ → ℝ) (hf : ∀ n, f (n + a) = f n) (hg : ∀ n, g (n + b) = g n) :
    ∑ n ∈ Finset.range (a * b), f n * g n =
      (∑ r ∈ Finset.range a, f r) * ∑ s ∈ Finset.range b, g s := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun n => (n % a, n % b))
    (fun rs => (Nat.chineseRemainder hab rs.1 rs.2 : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro n _
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ ha, Nat.mod_lt _ hb⟩
  · rintro ⟨r, s⟩ _
    simp only [Finset.mem_range]
    exact Nat.chineseRemainder_lt_mul hab r s ha.ne' hb.ne'
  · intro n hn
    have hn' : n < a * b := Finset.mem_range.1 hn
    set k := Nat.chineseRemainder hab (n % a) (n % b) with hk
    have h1 : (k : ℕ) ≡ n [MOD a] := k.2.1.trans (Nat.mod_modEq n a)
    have h2 : (k : ℕ) ≡ n [MOD b] := k.2.2.trans (Nat.mod_modEq n b)
    have h12 : (k : ℕ) ≡ n [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨h1, h2⟩
    have hklt : (k : ℕ) < a * b := Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne'
    unfold Nat.ModEq at h12
    rwa [Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hn'] at h12
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_range] at hrs
    set k := Nat.chineseRemainder hab r s
    have h1 : (k : ℕ) % a = r := by
      have := k.2.1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hrs.1]
    have h2 : (k : ℕ) % b = s := by
      have := k.2.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hrs.2]
    simp only [h1, h2]
  · intro n _
    simp only
    push_cast
    rw [periodic_emod hf, periodic_emod hg]

/-- A product of functions of period `p` over a set of primes is periodic modulo their
product. -/
theorem prod_periodic_of (T : Finset ℕ) (φ : ℕ → ℤ → ℝ)
    (hφ : ∀ p ∈ T, ∀ n, φ p (n + p) = φ p n) (n : ℤ) :
    ∏ p ∈ T, φ p (n + ((∏ q ∈ T, q : ℕ) : ℤ)) = ∏ p ∈ T, φ p n := by
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q => q) hp
  rw [hc]
  push_cast
  exact oai_periodic_add_mul (hφ p hp) n c

/-- `∑_{n < ∏T} ∏_{p∈T} φ_p(n) = ∏_{p∈T} ∑_{r<p} φ_p(r)` for a set of primes `T`. -/
theorem sum_range_prod_periodic (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (φ : ℕ → ℤ → ℝ)
    (hφ : ∀ p ∈ T, ∀ n, φ p (n + p) = φ p n) :
    ∑ n ∈ Finset.range (∏ p ∈ T, p), ∏ p ∈ T, φ p n =
      ∏ p ∈ T, ∑ r ∈ Finset.range p, φ p r := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    have hqp : q.Prime := hT q (Finset.mem_insert_self q T)
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hφT : ∀ p ∈ T, ∀ n, φ p (n + p) = φ p n :=
      fun p hp => hφ p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hqp (hTp p hp)).2 fun h => hq (h ▸ hp)
    have hMpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hTp p hp).pos
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    simp_rw [Finset.prod_insert hq]
    rw [sum_range_mul_crt hcop hqp.pos hMpos (φ q) (fun n => ∏ p ∈ T, φ p n)
      (hφ q (Finset.mem_insert_self q T)) (prod_periodic_of T φ hφT), ih hTp hφT]

/-- `E f ≤ E g` for `f ≤ g`. -/
theorem resAvg_mono (B : ℝ) {f g : ℤ → ℝ} (hfg : ∀ n, f n ≤ g n) : resAvg B f ≤ resAvg B g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hfg n)
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Linearity of `E` over a finite sum. -/
theorem resAvg_sum (B : ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℤ → ℝ) :
    resAvg B (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, resAvg B (f i) := by
  unfold resAvg
  rw [Finset.sum_comm, Finset.mul_sum]

/-- `E (c f) = c E f`. -/
theorem resAvg_const_mul (B : ℝ) (c : ℝ) (f : ℤ → ℝ) :
    resAvg B (fun n => c * f n) = c * resAvg B f := by
  unfold resAvg
  rw [← Finset.mul_sum]
  ring

/-- (Independence of the prime coordinates.) For `T ⊆ S` and `φ_p` of period `p`,
`E ∏_{p∈T} φ_p(n) = ∏_{p∈T} p⁻¹ ∑_{r<p} φ_p(r)`. -/
theorem resAvg_prod_periodic (B : ℝ) {T : Finset ℕ} (hT : T ⊆ bandSet B) (φ : ℕ → ℤ → ℝ)
    (hφ : ∀ p ∈ T, ∀ n, φ p (n + p) = φ p n) :
    resAvg B (fun n => ∏ p ∈ T, φ p n) =
      ∏ p ∈ T, ((p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, φ p r) := by
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => bandSet_prime (hT hp)
  set M := ∏ p ∈ T, p with hM
  have hMpos : 0 < M := Finset.prod_pos fun p hp => (hTp p hp).pos
  have hMQ : M ∣ oaiQ B := Finset.prod_dvd_prod_of_subset _ _ _ hT
  obtain ⟨c, hc⟩ := hMQ
  have hQ : 0 < oaiQ B := oaiQ_pos B
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; omega
    · exact h
  unfold resAvg
  rw [hc, mul_comm M c,
    sum_range_mul_periodic (P := M) (f := fun n => ∏ p ∈ T, φ p n) (prod_periodic_of T φ hφ) c,
    sum_range_prod_periodic T hTp φ hφ, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [show (∏ p ∈ T, (p : ℝ)) = (M : ℝ) by rw [hM]; push_cast; rfl]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hcr : (0 : ℝ) < c := by exact_mod_cast hcpos
  push_cast
  field_simp

/-- Exactly one residue `r < p` satisfies `p ∣ r + c`. -/
theorem sum_range_ind_dvd_add {p : ℕ} (hp : 0 < p) (c : ℤ) :
    ∑ r ∈ Finset.range p, (if (p : ℤ) ∣ (r : ℤ) + c then (1 : ℝ) else 0) = 1 := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  set t : ℕ := ((-c) % (p : ℤ)).toNat with ht
  have ht0 : (0 : ℤ) ≤ (-c) % (p : ℤ) := Int.emod_nonneg _ hpz.ne'
  have htz : (t : ℤ) = (-c) % (p : ℤ) := by rw [ht, Int.toNat_of_nonneg ht0]
  have htlt : t < p := by
    have := Int.emod_lt_of_pos (-c) hpz
    omega
  have key : ∀ r ∈ Finset.range p, ((p : ℤ) ∣ (r : ℤ) + c ↔ r = t) := by
    intro r hr
    have hr' : (r : ℤ) < p := by exact_mod_cast Finset.mem_range.1 hr
    constructor
    · intro hd
      have h1 : (r : ℤ) % p = (-c) % p := by
        have : (r : ℤ) ≡ -c [ZMOD p] := by
          rw [Int.modEq_iff_dvd]
          have : -c - (r : ℤ) = -((r : ℤ) + c) := by ring
          rw [this]; exact dvd_neg.2 hd
        exact this
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg r) hr', ← htz] at h1
      exact_mod_cast h1
    · rintro rfl
      rw [htz]
      have : (p : ℤ) ∣ -c - (-c) % p := (Int.mod_modEq (-c) p).dvd
      have h2 : (-c) % (p : ℤ) + c = -(-c - (-c) % p) := by ring
      rw [h2]; exact dvd_neg.2 this
  rw [Finset.sum_congr rfl fun r hr => if_congr (key r hr) rfl rfl]
  rw [Finset.sum_ite_eq' (Finset.range p) t (fun _ => (1 : ℝ))]
  simp [htlt]

/-- The indicator `1_{p ∣ n + c}` has period `p`. -/
theorem ind_dvd_add_periodic (p : ℕ) (c : ℤ) (n : ℤ) :
    (if (p : ℤ) ∣ (n + p) + c then (1 : ℝ) else 0) = if (p : ℤ) ∣ n + c then 1 else 0 := by
  have : (n + p) + c = (n + c) + p * 1 := by ring
  have h : (p : ℤ) ∣ (n + p) + c ↔ (p : ℤ) ∣ n + c := by
    rw [this]; exact dvd_add_left (dvd_mul_right _ _)
  exact if_congr h rfl rfl

/-- A product of factors `0 ≤ φ_q ≤ 1_{q ∣ n + c_q}` over `T ⊆ S` has average at most
`∏_{q∈T} q⁻¹`. -/
theorem resAvg_prod_dvd_le (B : ℝ) {T : Finset ℕ} (hT : T ⊆ bandSet B) (φ : ℕ → ℤ → ℝ)
    (c : ℕ → ℤ) (hφ0 : ∀ q ∈ T, ∀ n, 0 ≤ φ q n)
    (hφ1 : ∀ q ∈ T, ∀ n, φ q n ≤ if (q : ℤ) ∣ n + c q then 1 else 0) :
    resAvg B (fun n => ∏ q ∈ T, φ q n) ≤ ∏ q ∈ T, (q : ℝ)⁻¹ := by
  calc resAvg B (fun n => ∏ q ∈ T, φ q n)
      ≤ resAvg B (fun n => ∏ q ∈ T, (if (q : ℤ) ∣ n + c q then (1 : ℝ) else 0)) :=
        resAvg_mono B fun n => Finset.prod_le_prod₀ (fun q hq => hφ0 q hq n)
          (fun q hq => hφ1 q hq n)
    _ = ∏ q ∈ T, ((q : ℝ)⁻¹ * ∑ r ∈ Finset.range q,
          (if (q : ℤ) ∣ (r : ℤ) + c q then (1 : ℝ) else 0)) :=
        resAvg_prod_periodic B hT (fun q n => if (q : ℤ) ∣ n + c q then (1 : ℝ) else 0)
          (fun q _ n => ind_dvd_add_periodic q (c q) n)
    _ = ∏ q ∈ T, (q : ℝ)⁻¹ := by
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [sum_range_ind_dvd_add (bandSet_prime (hT hq)).pos, mul_one]

end

end GelfondSarnak.Morphic
