import GelfondSarnak.Morphic.OAIWalk

/-!
# Averaging the singular-value moment over blocks: OAI (17.1)–(17.2)

OAI Section 17.1. For a block `I_k = {kD₀ + 1, …, (k + 1)D₀}` the matrix
`M_k(x, y) = 1_Y(x) 1_Y(y) a_d g_d(x, y)/√(W(x)W(y))` (`y = x + hd`, `d ∈ D`) has the trace
`Tr_k = Re ∑_{x∈I_k} (w_{2m} δ_x)(x)` of `OAIWalk.lean`. "A nonzero term describes the closed
line `y₀, x₁, y₁, …, x_m, y₀` with alternating negative and positive steps of lengths `hd_i`.
Its scalar coefficient [...] of modulus at most one. Symmetry and reality of `g_d` identify its
edge numerator with that of `K_d` [...]. The indicator factors reduce to `∏_{i=0}^{ℓ} 1_Y(v_i)`."
Averaging over `k` modulo `Q_B` gives (17.2):
`Q_B^{−1} ∑_{k mod Q_B} Tr_k ≤ D₀ ∑_d |E K_d(n) ∏_i 1_Y(n + b_i)|` (`trace_avg_le`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

/-! ### Periodic sums -/

theorem oai_periodic_add_mul {Q : ℕ} {f : ℤ → ℝ} (hf : ∀ n, f (n + Q) = f n) (n t : ℤ) :
    f (n + Q * t) = f n := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]
  | pred t ih =>
    have := hf (n + Q * (-(t : ℤ) - 1))
    rw [show n + (Q : ℤ) * (-(t : ℤ) - 1) + Q = n + Q * (-(t : ℤ)) by ring, ih] at this
    exact this.symm

theorem periodic_emod {Q : ℕ} {f : ℤ → ℝ} (hf : ∀ n, f (n + Q) = f n) (n : ℤ) :
    f (n % Q) = f n := by
  conv_rhs => rw [← Int.emod_add_mul_ediv n Q]
  rw [oai_periodic_add_mul hf]

/-- Over a full period, `k ↦ kD₀ + r` is a bijection modulo `Q` when `gcd(D₀, Q) = 1`. -/
theorem sum_mul_add_periodic {Q D₀ : ℕ} (hQ : 0 < Q) (hcop : Nat.Coprime D₀ Q) {f : ℤ → ℝ}
    (hf : ∀ n, f (n + Q) = f n) (r : ℤ) :
    ∑ k ∈ Finset.range Q, f (k * D₀ + r) = ∑ n ∈ Finset.range Q, f n := by
  set φ : ℕ → ℕ := fun k => ((k * D₀ + r) % Q).toNat with hφ
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hφeq : ∀ k : ℕ, ((φ k : ℕ) : ℤ) = (k * D₀ + r) % Q := fun k =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hQz.ne')
  have hφmem : ∀ k, φ k ∈ Finset.range Q := fun k => by
    rw [Finset.mem_range]
    have := Int.emod_lt_of_pos ((k : ℤ) * D₀ + r) hQz
    rw [← hφeq k] at this; exact_mod_cast this
  have hinj : Set.InjOn φ (Finset.range Q) := by
    intro k hk k' hk' hkk
    have e : ((k : ℤ) * D₀ + r) % Q = ((k' : ℤ) * D₀ + r) % Q := by
      rw [← hφeq, ← hφeq]; exact_mod_cast hkk
    have hdvd : (Q : ℤ) ∣ ((k : ℤ) - k') * D₀ := by
      rw [show ((k : ℤ) - k') * D₀ = ((k : ℤ) * D₀ + r) - ((k' : ℤ) * D₀ + r) by ring]
      exact Int.ModEq.dvd e.symm
    have hcop' : IsCoprime (Q : ℤ) (D₀ : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact hcop.symm)
    have h2 : (Q : ℤ) ∣ (k : ℤ) - k' := hcop'.dvd_of_dvd_mul_right hdvd
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    obtain ⟨t, ht⟩ := h2
    have : t = 0 := by
      by_contra ht0
      rcases lt_or_gt_of_ne ht0 with h | h
      · have : (Q : ℤ) * t ≤ -Q := by nlinarith
        omega
      · have : (Q : ℤ) ≤ (Q : ℤ) * t := by nlinarith
        omega
    subst this; omega
  have himg : (Finset.range Q).image φ = Finset.range Q := by
    refine Finset.eq_of_subset_of_card_le (fun n hn => ?_) ?_
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hn; exact hφmem k
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ k ∈ Finset.range Q, f (k * D₀ + r) = ∑ k ∈ Finset.range Q, f (φ k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hφeq, periodic_emod hf]
    _ = ∑ n ∈ (Finset.range Q).image φ, f n :=
        (Finset.sum_image (f := fun n : ℕ => f n) hinj).symm
    _ = ∑ n ∈ Finset.range Q, f n := by rw [himg]

/-! ### Cyclic products along closed lines -/

theorem prod_cyc {n : ℕ} (b : ℕ → ℤ) (hb : b n = b 0) (φ : ℤ → ℝ) :
    ∏ i : Fin n, φ (b ((i : ℕ) + 1)) = ∏ i : Fin n, φ (b i) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => φ (b (i + 1))),
    Fin.prod_univ_eq_prod_range (fun i => φ (b i))]
  rcases n with _ | n
  · simp
  · rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun i => φ (b i)), hb]

/-! ### Matrix entries on a block -/

/-- `1_Y(x)`. -/
def yInd (Y : Set ℤ) (x : ℤ) : ℝ := Y.indicator (fun _ => (1 : ℝ)) x

theorem yInd_mul_self (Y : Set ℤ) (x : ℤ) : yInd Y x * yInd Y x = yInd Y x := by
  unfold yInd Set.indicator; split_ifs <;> simp

theorem yInd_nonneg (Y : Set ℤ) (x : ℤ) : 0 ≤ yInd Y x := by
  unfold yInd Set.indicator; split_ifs <;> simp

theorem yInd_le_one (Y : Set ℤ) (x : ℤ) : yInd Y x ≤ 1 := by
  unfold yInd Set.indicator; split_ifs <;> simp

/-- The real part of an entry: `ρ_d(u, u') = 1_Y(u) 1_Y(u') g_d(u, u')/√(W(u)W(u'))`. -/
def edgeRho (B : ℝ) (w : ℕ → ℤ → ℝ) (Y : Set ℤ) (d : ℕ) (u u' : ℤ) : ℝ :=
  yInd Y u * yInd Y u' * edgeWeight B d (w d) u u' / Real.sqrt (oaiW B u * oaiW B u')

/-- The block `I_k = {kD₀, …, kD₀ + D₀ − 1}` (the preprint uses `{kD₀ + 1, …, (k + 1)D₀}`;
the shift by one is immaterial). -/
def oaiBlock (D₀ k : ℕ) : Finset ℤ := Finset.Ico ((k : ℤ) * D₀) ((k : ℤ) * D₀ + D₀)

/-- The entries `μ_k(x, d) = M_k(x, x + hd)`. -/
def blockCoef (B : ℝ) (h : ℕ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ) (Y : Set ℤ) (D₀ k : ℕ) (x : ℤ)
    (d : ℕ) : ℂ :=
  if x ∈ oaiBlock D₀ k ∧ x + h * d ∈ oaiBlock D₀ k then
    a d * (edgeRho B w Y d x (x + h * d) : ℂ) else 0

theorem blockCoef_supported (B : ℝ) (h : ℕ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ) (Y : Set ℤ)
    (D₀ k : ℕ) : BlockSupported (oaiBlock D₀ k) h (blockCoef B h w a Y D₀ k) := by
  intro x d hne
  unfold blockCoef at hne
  split_ifs at hne with hc
  · exact hc
  · exact absurd rfl hne

/-- `d_C ∣ d`. -/
theorem coreDivisor_dvd (B : ℝ) (d : ℕ) : coreDivisor B d ∣ d :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) Finset.inter_subset_left).trans
    (Nat.prod_primeFactors_dvd d)

/-- Symmetry of the edge weight along an edge: `g_d(x, y) = g_d(y, x)` when `d ∣ y − x`. -/
theorem edgeWeight_symm (B : ℝ) (d : ℕ) (w : ℤ → ℝ) {x y : ℤ} (hxy : (d : ℤ) ∣ y - x) :
    edgeWeight B d w x y = edgeWeight B d w y x := by
  unfold edgeWeight
  have hC : ((coreDivisor B d : ℤ) ∣ x ↔ (coreDivisor B d : ℤ) ∣ y) := by
    have h1 : (coreDivisor B d : ℤ) ∣ y - x :=
      (Int.natCast_dvd_natCast.2 (coreDivisor_dvd B d)).trans hxy
    constructor
    · intro hx; have := dvd_add hx h1; simpa using this
    · intro hy; have := dvd_sub hy h1; simpa using this
  have hZ : ∀ p ∈ d.primeFactors ∩ centerBand B, ((p : ℤ) ∣ x ↔ (p : ℤ) ∣ y) := by
    intro p hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.1 hp).1
    have h1 : (p : ℤ) ∣ y - x := (Int.natCast_dvd_natCast.2 hpd).trans hxy
    constructor
    · intro hx; have := dvd_add hx h1; simpa using this
    · intro hy; have := dvd_sub hy h1; simpa using this
  rw [Finset.prod_congr rfl fun p hp => by rw [if_congr (hZ p hp) rfl rfl]]
  simp only [if_congr hC rfl rfl]
  ring

/-- Coefficient formula for the factors `O_j` of the alternating words. -/
theorem altCoef_blockCoef (B : ℝ) (h : ℕ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ) (Y : Set ℤ)
    (D₀ k j : ℕ) (u : ℤ) (d : ℕ) :
    altCoef h (blockCoef B h w a Y D₀ k) j u d =
      (if Odd j then a d else conj (a d)) *
        (((if u ∈ oaiBlock D₀ k then (1 : ℝ) else 0) *
          (if u + oaiSgn (altSgn j) * h * d ∈ oaiBlock D₀ k then (1 : ℝ) else 0) *
          edgeRho B w Y d u (u + oaiSgn (altSgn j) * h * d) : ℝ) : ℂ) := by
  by_cases hj : Odd j
  · simp only [altCoef, altSgn, hj, ite_true, decide_true, blockCoef, oaiSgn, one_mul]
    by_cases h1 : u ∈ oaiBlock D₀ k <;> by_cases h2 : u + h * d ∈ oaiBlock D₀ k <;>
      simp [h1, h2]
  · simp only [altCoef, altSgn, hj, ite_false, decide_false, adjCoef, blockCoef, oaiSgn,
      Bool.false_eq_true]
    have e1 : u - h * d + h * d = u := by ring
    have e2 : u + -1 * (h : ℤ) * d = u - h * d := by ring
    rw [e1, e2]
    have hsym : edgeRho B w Y d (u - h * d) u = edgeRho B w Y d u (u - h * d) := by
      unfold edgeRho
      rw [edgeWeight_symm B d (w d) (show (d : ℤ) ∣ u - (u - h * d) from ⟨h, by ring⟩)]
      ring_nf
    by_cases h1 : u ∈ oaiBlock D₀ k <;> by_cases h2 : u - h * d ∈ oaiBlock D₀ k <;>
      simp [h1, h2, hsym]

/-! ### Products along closed lines -/

/-- `1_{I_k}(u)` as a real number. -/
def blockInd (D₀ k : ℕ) (u : ℤ) : ℝ := if u ∈ oaiBlock D₀ k then 1 else 0

theorem oaiW_pos (B : ℝ) (x : ℤ) : 0 < oaiW B x := by
  unfold oaiW
  have hA : 0 < oaiA := Real.exp_pos _
  refine mul_pos (Finset.prod_pos fun p _ => ?_) (Finset.prod_pos fun p _ => ?_) <;>
    split_ifs <;> linarith

variable {D : Finset ℕ} {h : ℕ}

/-- The product of the coefficients of an alternating word along a label sequence. -/
theorem prod_altCoef (B : ℝ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ) (Y : Set ℤ) (D₀ k n : ℕ) (x : ℤ)
    (e : Fin n → D) :
    ∏ i : Fin n, altCoef h (blockCoef B h w a Y D₀ k) (n - (i : ℕ))
        (x + lineOffset h (altLine n) e i) (e i) =
      (∏ i : Fin n, (if Odd (n - (i : ℕ)) then a (e i) else conj (a (e i)))) *
        ((∏ i : Fin n,
          blockInd D₀ k (x + lineOffset h (altLine n) e i) *
          blockInd D₀ k (x + lineOffset h (altLine n) e
            ((i : ℕ) + 1)) *
          edgeRho B w Y (e i)
            (x + lineOffset h (altLine n) e i)
            (x + lineOffset h (altLine n) e ((i : ℕ) + 1)) : ℝ) :
          ℂ) := by
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [altCoef_blockCoef, lineOffset_succ _ _ _ i.isLt]
  simp only [blockInd, lineStep, Fin.eta, add_assoc]
  rfl

/-- On a closed line the product of the real entry parts is
`(∏_i 1_{I_k}(u_i)) K_d(x) ∏_{j=0}^{n} 1_Y(u_j)`. -/
theorem prod_rho_closed (B : ℝ) (w : ℕ → ℤ → ℝ) (Y : Set ℤ) (D₀ k n : ℕ) (hn : 1 ≤ n)
    (σ : Fin n → Bool) (e : Fin n → D) (x : ℤ) (hcl : lineOffset h σ e n = 0) :
    ∏ i : Fin n, blockInd D₀ k (x + lineOffset h σ e i) *
        blockInd D₀ k (x + lineOffset h σ e ((i : ℕ) + 1)) *
        edgeRho B w Y (e i) (x + lineOffset h σ e i) (x + lineOffset h σ e ((i : ℕ) + 1)) =
      (∏ i : Fin n, blockInd D₀ k (x + lineOffset h σ e i)) *
        (lineKernel B h w σ e x *
          ∏ j ∈ Finset.range (n + 1), yInd Y (x + lineOffset h σ e j)) := by
  set u : ℕ → ℤ := fun j => x + lineOffset h σ e j with hu
  have hcl' : u n = u 0 := by simp only [hu, hcl, lineOffset_zero']
  set φ : ℤ → ℝ := fun v => blockInd D₀ k v * yInd Y v / Real.sqrt (oaiW B v) with hφ
  set g : Fin n → ℝ := fun i => edgeWeight B (e i) (w (e i)) (u i) (u ((i : ℕ) + 1)) with hg
  have hbI : ∀ v, blockInd D₀ k v * blockInd D₀ k v = blockInd D₀ k v := fun v => by
    unfold blockInd; split_ifs <;> simp
  have hφsq : ∀ v, φ v * φ v = blockInd D₀ k v * yInd Y v / oaiW B v := fun v => by
    have hW := oaiW_pos B v
    simp only [hφ]
    rw [div_mul_div_comm, Real.mul_self_sqrt hW.le]
    congr 1
    calc blockInd D₀ k v * yInd Y v * (blockInd D₀ k v * yInd Y v)
        = (blockInd D₀ k v * blockInd D₀ k v) * (yInd Y v * yInd Y v) := by ring
      _ = blockInd D₀ k v * yInd Y v := by rw [hbI, yInd_mul_self]
  have hfac : ∀ i : Fin n, blockInd D₀ k (u i) * blockInd D₀ k (u ((i : ℕ) + 1)) *
      edgeRho B w Y (e i) (u i) (u ((i : ℕ) + 1)) = φ (u i) * φ (u ((i : ℕ) + 1)) * g i := by
    intro i
    simp only [hφ, hg, edgeRho]
    rw [Real.sqrt_mul (oaiW_pos B _).le]
    ring
  have hL : ∏ i : Fin n, (blockInd D₀ k (u i) * blockInd D₀ k (u ((i : ℕ) + 1)) *
      edgeRho B w Y (e i) (u i) (u ((i : ℕ) + 1))) =
      ∏ i : Fin n, (φ (u i) * φ (u i) * g i) := by
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, prod_cyc u hcl' φ, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  have hY : ∏ j ∈ Finset.range (n + 1), yInd Y (u j) = ∏ i : Fin n, yInd Y (u i) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => yInd Y (u j)), Finset.prod_range_succ, hcl']
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.prod_range_succ' (fun j => yInd Y (u j))]
    rw [mul_assoc, yInd_mul_self]
  show ∏ i : Fin n, (blockInd D₀ k (u i) * blockInd D₀ k (u ((i : ℕ) + 1)) *
      edgeRho B w Y (e i) (u i) (u ((i : ℕ) + 1))) =
    (∏ i : Fin n, blockInd D₀ k (u i)) *
      (lineKernel B h w σ e x * ∏ j ∈ Finset.range (n + 1), yInd Y (u j))
  rw [hL, hY, lineKernel]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hφsq, hg]
  simp only [hu]
  have hW := (oaiW_pos B (x + lineOffset h σ e i)).ne'
  field_simp

/-! ### The averaged trace (17.2) -/

/-- The integrand of (13.4): `Ψ_d(x) = K_d(x) ∏_{j=0}^{n} 1_Y(x + b_j)`. -/
def linePsi (B : ℝ) (h : ℕ) (w : ℕ → ℤ → ℝ) (Y : Set ℤ) {n : ℕ} {D : Finset ℕ}
    (σ : Fin n → Bool) (e : Fin n → D) (x : ℤ) : ℝ :=
  lineKernel B h w σ e x * ∏ j ∈ Finset.range (n + 1), yInd Y (x + lineOffset h σ e j)

/-- The block trace `Tr_k = Re ∑_{x∈I_k} (w_{2m} δ_x)(x)`. -/
def blockTrace (B : ℝ) (D : Finset ℕ) (h : ℕ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ) (Y : Set ℤ)
    (D₀ k m : ℕ) : ℝ :=
  (∑ x ∈ oaiBlock D₀ k, altWord D h (blockCoef B h w a Y D₀ k) (2 * m) (ptMass x) x).re

theorem sum_oaiBlock (D₀ k : ℕ) {M : Type*} [AddCommMonoid M] (F : ℤ → M) :
    ∑ x ∈ oaiBlock D₀ k, F x = ∑ r ∈ Finset.Ico (0 : ℤ) D₀, F (k * D₀ + r) := by
  have e : oaiBlock D₀ k = (Finset.Ico (0 : ℤ) D₀).map (addLeftEmbedding ((k : ℤ) * D₀)) := by
    rw [Finset.map_add_left_Ico, add_zero]; rfl
  rw [e, Finset.sum_map]
  rfl

theorem blockInd_shift (D₀ k : ℕ) (v : ℤ) :
    blockInd D₀ k (k * D₀ + v) = blockInd D₀ 0 v := by
  unfold blockInd oaiBlock
  simp only [Finset.mem_Ico, Nat.cast_zero, zero_mul, zero_add]
  congr 1
  apply propext; constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]

theorem norm_prod_coef_le {n : ℕ} (a : ℕ → ℂ) (ha : ∀ d, ‖a d‖ ≤ 1) (e : Fin n → D) :
    ‖∏ i : Fin n, (if Odd (n - (i : ℕ)) then a (e i) else conj (a (e i)))‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  split_ifs
  · exact ha _
  · rw [Complex.norm_conj]; exact ha _

theorem abs_prod_blockInd_le {n : ℕ} (D₀ : ℕ) (v : Fin n → ℤ) :
    |∏ i : Fin n, blockInd D₀ 0 (v i)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  unfold blockInd; split_ifs <;> simp

/-- The trace of a block as a sum over starting positions and closed alternating lines. -/
theorem blockTrace_sum (B : ℝ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ) (Y : Set ℤ) (D₀ k m : ℕ)
    (hm : 1 ≤ m) :
    (∑ x ∈ oaiBlock D₀ k, altWord D h (blockCoef B h w a Y D₀ k) (2 * m) (ptMass x) x) =
      ∑ r ∈ Finset.Ico (0 : ℤ) D₀, ∑ e : Fin (2 * m) → D,
        if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then
          (∏ i : Fin (2 * m), (if Odd (2 * m - (i : ℕ)) then a (e i) else conj (a (e i)))) *
            (((∏ i : Fin (2 * m), blockInd D₀ 0 (r + lineOffset h (altLine (2 * m)) e i)) *
              linePsi B h w Y (altLine (2 * m)) e (k * D₀ + r) : ℝ) : ℂ)
        else 0 := by
  rw [sum_oaiBlock]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [altWord, walkComp_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [prod_altCoef]
  split_ifs with hcl
  · have hpt : ptMass ((k : ℤ) * D₀ + r) ((k : ℤ) * D₀ + r +
        lineOffset h (altLine (2 * m)) e (2 * m)) = 1 := by
      simp only [ptMass]; rw [hcl, add_zero, if_pos rfl]
    rw [hpt, mul_one, prod_rho_closed B w Y D₀ k (2 * m) (by omega) _ e _ hcl]
    congr 3
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_assoc, blockInd_shift]
  · have hpt : ptMass ((k : ℤ) * D₀ + r) ((k : ℤ) * D₀ + r +
        lineOffset h (altLine (2 * m)) e (2 * m)) = 0 := by
      simp only [ptMass]; rw [if_neg]; intro hh; apply hcl; linarith
    rw [hpt, mul_zero]

/-- (17.2): `Q_B^{−1} ∑_{k mod Q_B} Tr_k ≤ D₀ ∑_d |E K_d(n) ∏_i 1_Y(n + b_i)|`. -/
theorem trace_avg_le (B : ℝ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ) (ha : ∀ d, ‖a d‖ ≤ 1) (Y : Set ℤ)
    (D₀ m : ℕ) (hm : 1 ≤ m) (hQ : 0 < oaiQ B) (hcop : Nat.Coprime D₀ (oaiQ B))
    (hΨ : ∀ (e : Fin (2 * m) → D) (n : ℤ),
      linePsi B h w Y (altLine (2 * m)) e (n + oaiQ B) = linePsi B h w Y (altLine (2 * m)) e n) :
    (oaiQ B : ℝ)⁻¹ * ∑ k ∈ Finset.range (oaiQ B), blockTrace B D h w a Y D₀ k m ≤
      D₀ * ∑ e : Fin (2 * m) → D,
        if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then
          |resAvg B (linePsi B h w Y (altLine (2 * m)) e)| else 0 := by
  set Q := oaiQ B with hQdef
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  set A : (Fin (2 * m) → D) → ℂ := fun e =>
    ∏ i : Fin (2 * m), (if Odd (2 * m - (i : ℕ)) then a (e i) else conj (a (e i))) with hA
  set β : ℤ → (Fin (2 * m) → D) → ℝ := fun r e =>
    ∏ i : Fin (2 * m), blockInd D₀ 0 (r + lineOffset h (altLine (2 * m)) e i) with hβ
  set Ψ := fun e => linePsi B h w Y (altLine (2 * m)) e with hΨdef
  have hsum : ∑ k ∈ Finset.range Q, blockTrace B D h w a Y D₀ k m =
      (∑ r ∈ Finset.Ico (0 : ℤ) D₀, ∑ e : Fin (2 * m) → D,
        if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then
          A e * ((β r e * ∑ n ∈ Finset.range Q, Ψ e n : ℝ) : ℂ) else 0).re := by
    simp only [blockTrace, blockTrace_sum B w a Y D₀ _ m hm]
    rw [← Complex.re_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [← Finset.mul_sum]
      congr 1
      push_cast
      rw [← Finset.mul_sum]
      have := sum_mul_add_periodic hQ hcop (hΨ e) r
      push_cast at this
      rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, this, hβ, hΨdef]
      push_cast; rfl
    · simp
  rw [hsum]
  have hbound : (∑ r ∈ Finset.Ico (0 : ℤ) D₀, ∑ e : Fin (2 * m) → D,
        if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then
          A e * ((β r e * ∑ n ∈ Finset.range Q, Ψ e n : ℝ) : ℂ) else 0).re ≤
      ∑ r ∈ Finset.Ico (0 : ℤ) D₀, ∑ e : Fin (2 * m) → D,
        if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then
          |∑ n ∈ Finset.range Q, Ψ e n| else 0 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)))
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc ‖A e‖ * (|β r e| * |∑ n ∈ Finset.range Q, Ψ e n|)
          ≤ 1 * (1 * |∑ n ∈ Finset.range Q, Ψ e n|) := by
            gcongr
            · exact norm_prod_coef_le a ha e
            · exact abs_prod_blockInd_le D₀ _
        _ = _ := by ring
    · simp
  have hcount : ∑ r ∈ Finset.Ico (0 : ℤ) D₀, ∑ e : Fin (2 * m) → D,
        (if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then
          |∑ n ∈ Finset.range Q, Ψ e n| else 0) =
      D₀ * (Q * ∑ e : Fin (2 * m) → D,
        if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then |resAvg B (Ψ e)| else 0) := by
    have hc : (Finset.Ico (0 : ℤ) D₀).card = D₀ := by simp
    rw [Finset.sum_const, hc, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [resAvg, abs_mul, abs_inv, abs_of_pos hQr, ← hQdef, mul_inv_cancel_left₀ hQr.ne']
    · simp
  calc (Q : ℝ)⁻¹ * _ ≤ (Q : ℝ)⁻¹ * (D₀ * (Q * ∑ e : Fin (2 * m) → D,
        if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then |resAvg B (Ψ e)| else 0)) := by
        rw [← hcount]; exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hQr.le)
    _ = _ := by rw [mul_left_comm (D₀ : ℝ), inv_mul_cancel_left₀ hQr.ne']

end

end GelfondSarnak.Morphic
