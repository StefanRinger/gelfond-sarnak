import GelfondSarnak.Effective.SoundRows
import GelfondSarnak.Effective.SoundDev
import GelfondSarnak.Effective.SoundConst

/-!
# Soundness of the certificate check

Paper: e:effective. A passing certificate gives the simultaneous subproduct bounds
`EffProducts` with the rational constants `const`, `rate` and `gamma`, on the full torus and on
every positive integral line.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d : ℕ}

/-- The lacunary kinds. -/
def EffKind.lac : EffKind → Bool
  | .perron => true
  | .eigen _ => true
  | _ => false

theorem effS_kills_smul (base : EffBase d) (m : ℤ) (k : Fin d → ℤ) (h : base.kills k = true) :
    base.kills (m • k) = true := by
  cases base with
  | torus =>
    have h1 : ∀ i, k i = 0 := of_decide_eq_true h
    exact decide_eq_true fun i => by simp [h1 i]
  | line u =>
    have h1 : ∑ i, k i * (u i : ℤ) = 0 := of_decide_eq_true h
    refine decide_eq_true ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1, mul_zero]

/-- A frequency of kind `zero` is trivial on the base after one step. -/
theorem effS_zero_kills {σ : Substitution (Fin d)} {base : EffBase d} {n G : ℕ} {k : Fin d → ℤ}
    {b : ℤ} (h : effKindOK σ base n G k (.zero b) = true) (t : ℕ) (ht : 1 ≤ t) :
    base.kills (effRow σ t k) = true := by
  obtain ⟨h1, h2⟩ : (∀ i, effStep σ k i = b * k i) ∧ (b = 0 ∨ base.kills k = true) :=
    of_decide_eq_true h
  rw [effS_row_eigen σ k b h1]
  rcases h2 with rfl | h2
  · have h0 : base.kills (0 : Fin d → ℤ) = true := by
      cases base <;> exact decide_eq_true (by simp)
    rw [zero_pow (by omega), zero_smul]; exact h0
  · exact effS_kills_smul _ _ _ h2

section Abstract

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {Γ : Type*} [AddCommGroup Γ]
  {σ : Substitution (Fin d)} {base : EffBase d} {c : EffCert d}

/-- The value of the majorant along the orbit, split into the nonaveraging part and the lacunary
terms. -/
theorem effS_split (B : BinCharacterBase μ Γ) (h : EffSChecked σ base c)
    (pt : X → Fin d → FrequencyCircle) (φ : (Fin d → ℤ) → Γ)
    (hφ : ∀ k x, torusPhase k (pt x) = B.char (φ k) x)
    (hkill : ∀ k, base.kills k = true → ∀ x, torusPhase k (pt x) = 1)
    (t : ℕ) (ht : c.n ≤ t) (x : X) :
    (c.terms.map fun a => a.val ((incidenceTorusAction σ)^[t] (pt x))).sum =
      (c.terms.map fun a => a.mean ((incidenceTorusAction σ)^[t] (pt x))).sum +
        ∑ p ∈ Finset.univ.filter fun p : Fin c.terms.length => (c.terms.get p).kind.lac = true,
          B.term (c.terms.get p).coef (φ (effRow σ t (c.terms.get p).freq)) x := by
  have hval : ∀ a ∈ c.terms, a.val ((incidenceTorusAction σ)^[t] (pt x)) =
      a.mean ((incidenceTorusAction σ)^[t] (pt x)) +
        if a.kind.lac = true then B.term a.coef (φ (effRow σ t a.freq)) x else 0 := by
    intro a ha
    have hterm : a.val ((incidenceTorusAction σ)^[t] (pt x)) =
        B.term a.coef (φ (effRow σ t a.freq)) x := by
      rw [EffTerm.val, effS_phase, hφ]; rfl
    have hk := h.kind a ha
    have hmean : a.mean ((incidenceTorusAction σ)^[t] (pt x)) =
      effMeanPart a.kind a.coef a.freq ((incidenceTorusAction σ)^[t] (pt x)) := rfl
    rw [hmean]
    generalize a.kind = κ at hk ⊢
    rcases κ with _ | b | _ | b
    · simp only [EffKind.lac, effMeanPart]; simp [EffTerm.val]
    · simp only [EffKind.lac, effMeanPart]
      rw [EffTerm.val, effS_phase, hkill _ (effS_zero_kills hk t (h.hn.trans ht)) x]
      simp
    · simp only [EffKind.lac, effMeanPart, ite_true, zero_add]; exact hterm
    · simp only [EffKind.lac, effMeanPart, ite_true, zero_add]; exact hterm
  rw [List.map_congr_left hval, List.sum_map_add, Finset.sum_filter]
  congr 1
  rw [← Fin.sum_univ_fun_getElem]
  rfl

/-- One block of length `h` at a late time. -/
theorem effS_block (B : BinCharacterBase μ Γ) (h : EffSChecked σ base c) {θ : ℝ}
    (hθ : IsPositivePerronValue σ θ)
    (pt : X → Fin d → FrequencyCircle) (φ : (Fin d → ℤ) → Γ)
    (hφ : ∀ k x, torusPhase k (pt x) = B.char (φ k) x)
    (hkill : ∀ k, base.kills k = true → ∀ x, torusPhase k (pt x) = 1)
    (t : ℕ) (ht : c.n ≤ t) (x : X) :
    frobeniusNorm (additiveFourierProduct σ c.h ((incidenceTorusAction σ)^[t] (pt x))) ≤
      Real.exp (Real.log θ / 2 * c.h - c.kappa +
        ∑ p ∈ Finset.univ.filter fun p : Fin c.terms.length => (c.terms.get p).kind.lac = true,
          B.term (c.terms.get p).coef (φ (effRow σ t (c.terms.get p).freq)) x) := by
  set z := (incidenceTorusAction σ)^[t] (pt x)
  have hs : (0 : ℝ) < c.s := by exact_mod_cast h.hs
  have h1 := h.majorant z
  rw [effS_split B h pt φ hφ hkill t ht x] at h1
  have h2 := h.meanBound z
  set D := ∑ p ∈ Finset.univ.filter fun p : Fin c.terms.length => (c.terms.get p).kind.lac = true,
          B.term (c.terms.get p).coef (φ (effRow σ t (c.terms.get p).freq)) x
  have h3 : frobeniusNorm (additiveFourierProduct σ c.h z) / c.s ≤ Real.exp (-c.kappa + D) := by
    have := Real.add_one_le_exp (-(c.kappa : ℝ) + D)
    linarith
  rw [div_le_iff₀ hs] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left (h.s_le hθ) (Real.exp_pos _).le).trans (le_of_eq ?_))
  rw [← Real.exp_add]; ring_nf

/-- Consecutive blocks and a remainder. -/
theorem effS_blocks (σ : Substitution (Fin d)) (h r : ℕ) (A : ℝ) (e : ℕ → ℝ)
    (z : ℕ → Fin d → FrequencyCircle)
    (hz : ∀ t, z (t + h) = (incidenceTorusAction σ)^[h] (z t)) (n : ℕ)
    (hr : ∀ y, frobeniusNorm (additiveFourierProduct σ r y) ≤ A)
    (hb : ∀ t, n ≤ t → frobeniusNorm (additiveFourierProduct σ h (z t)) ≤ Real.exp (e t))
    (q : ℕ) : ∀ t, n ≤ t → frobeniusNorm (additiveFourierProduct σ (h * q + r) (z t)) ≤
      A * Real.exp (∑ j ∈ Finset.range q, e (t + h * j)) := by
  induction q with
  | zero => intro t _; simpa using hr (z t)
  | succ q ih =>
    intro t ht
    have h1 := ih (t + h) (by omega)
    have h2 := hb t ht
    rw [show h * (q + 1) + r = h + (h * q + r) by ring, additiveFourierProduct_add, ← hz]
    refine (frobeniusNorm_mul_le _ _).trans ?_
    refine (mul_le_mul h1 h2 (frobeniusNorm_nonneg _) ((frobeniusNorm_nonneg _).trans h1)).trans
      (le_of_eq ?_)
    rw [Finset.sum_range_succ', mul_assoc, ← Real.exp_add]
    congr 2
    simp only [mul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring

/-- Paper: e:effective. Soundness on an abstract base. -/
theorem effS_products (B : BinCharacterBase μ Γ) (h : EffSChecked σ base c) {θ : ℝ}
    (hθ : IsPositivePerronValue σ θ)
    (pt : X → Fin d → FrequencyCircle) (φ : (Fin d → ℤ) → Γ)
    (hφ : ∀ k x, torusPhase k (pt x) = B.char (φ k) x)
    (hkill : ∀ k, base.kills k = true → ∀ x, torusPhase k (pt x) = 1)
    (hlac : ∀ a ∈ c.terms, a.kind.lac = true → ∃ ℓ : Γ →+ ℝ, ∀ t, c.n ≤ t →
      0 < |ℓ (φ (effRow σ t a.freq))| ∧
        3 * |ℓ (φ (effRow σ t a.freq))| ≤ |ℓ (φ (effRow σ (t + c.h * c.g) a.freq))|) :
    EffProducts μ pt σ θ (c.const σ) c.rate c.gamma := by
  classical
  set P := Finset.univ.filter fun p : Fin c.terms.length => (c.terms.get p).kind.lac = true with hP
  set T : ℝ := (c.terms.length : ℝ) + 1 with hT
  have hT0 : 0 < T := by positivity
  have hPT : (P.card : ℝ) ≤ T := by
    have : P.card ≤ c.terms.length := (Finset.card_filter_le _ _).trans (by simp)
    have : (P.card : ℝ) ≤ c.terms.length := by exact_mod_cast this
    linarith
  have hγ0 : (0 : ℝ) < c.gamma := by exact_mod_cast h.gamma_pos
  have hr0 : (0 : ℝ) < c.rate := by exact_mod_cast h.rate_pos
  have hr1 : (c.rate : ℝ) ≤ 1 := by exact_mod_cast h.rate_le_one
  have hν0 : (0 : ℝ) < c.nu := by exact_mod_cast h.nu_pos
  have hS := c.one_le_short σ
  set A : ℝ := (c.short σ : ℝ) with hA
  have hconst : ((c.const σ : ℚ) : ℝ) = T * (6 / (c.rate : ℝ) ^ 2) + A ^ 2 := by
    rw [EffCert.const, hT, hA]; push_cast; ring
  have hTr : 0 < T * (6 / (c.rate : ℝ) ^ 2) := by positivity
  refine ⟨by rw [hconst]; positivity, hr0, hγ0, h.gamma_le_log hθ, fun K hK => ?_⟩
  obtain ⟨E, hEm, hEμ, hE⟩ := B.effS_simultaneous P (fun p => (c.terms.get p).coef)
    (fun p t => φ (effRow σ t (c.terms.get p).freq)) c.n (c.h * c.g)
    (fun p hp => hlac _ (List.get_mem _ _) (Finset.mem_filter.mp hp).2)
    (1 + c.ampSum) c.nu c.slope
    (by have := h.ampSum_nonneg
        have : (0 : ℝ) ≤ c.ampSum := by exact_mod_cast this
        positivity)
    (by exact_mod_cast h.slope_pos) (by exact_mod_cast h.slope_mul_le)
    (by exact_mod_cast (Rat.cast_le (K := ℝ)).mpr h.slope_mul_sq_le)
    (fun p _ => by
      rw [EffTerm.norm_coef _ (h.amp _ (List.get_mem _ _))]
      exact_mod_cast h.amp_le _ (List.get_mem _ _)) K
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨E, hEm, ?_, fun x hx i m him => ?_⟩
  · rw [← ofReal_measureReal (μ := μ) (s := E)]
    refine ENNReal.ofReal_le_ofReal (hEμ.trans ?_)
    have e1 : (c.slope : ℝ) * c.nu / 2 = 2 * c.rate := by rw [EffCert.rate]; push_cast; ring
    rw [e1, mul_assoc]
    calc (P.card : ℝ) * (((K : ℝ) + 1) ^ 2 * Real.exp (-(2 * (c.rate : ℝ)) * K))
        ≤ T * (6 / (c.rate : ℝ) ^ 2 * Real.exp (-(c.rate : ℝ) * K)) :=
          mul_le_mul hPT (effS_absorb _ hr0 hr1 K) (by positivity) hT0.le
      _ ≤ _ := by
          rw [← mul_assoc, hconst]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · set z : ℕ → Fin d → FrequencyCircle := fun t => (incidenceTorusAction σ)^[t] (pt x) with hz
    have hzadd : ∀ s t, z (t + s) = (incidenceTorusAction σ)^[s] (z t) := fun s t => by
      simp only [hz]; rw [add_comm, Function.iterate_add_apply]
    have hω : 0 ≤ Real.log θ / 2 - c.gamma := by
      have := h.gamma_le_log hθ
      have := Real.log_pos hθ.1
      linarith
    have hACC : A ^ 2 ≤ c.const σ := by rw [hconst]; linarith
    have hC0 : (0 : ℝ) ≤ c.const σ := (sq_nonneg A).trans hACC
    have hCe : (0 : ℝ) ≤ c.const σ * Real.exp (c.gamma / 2 * K) :=
      mul_nonneg hC0 (Real.exp_pos _).le
    -- the late part
    have hlate : ∀ t m', c.n ≤ t → t + m' ≤ K →
        frobeniusNorm (additiveFourierProduct σ m' (z t)) ≤
          A * Real.exp (c.gamma / 2 * K) * Real.exp ((Real.log θ / 2 - c.gamma) * m') := by
      intro t m' ht hm'
      have hh0 : 0 < c.h := h.hh
      set q := m' / c.h with hq
      set r := m' % c.h with hr
      have hqr : c.h * q + r = m' := Nat.div_add_mod m' c.h
      have hrh : r < c.h := Nat.mod_lt _ hh0
      set e : ℕ → ℝ := fun t => Real.log θ / 2 * c.h - c.kappa +
        ∑ p ∈ P, B.term (c.terms.get p).coef (φ (effRow σ t (c.terms.get p).freq)) x with he
      have h1 := effS_blocks σ c.h r A e z (hzadd c.h) c.n
        (fun y => c.short_bound σ r (by omega) y)
        (fun t ht => effS_block B h hθ pt φ hφ hkill t ht x) q t ht
      rw [hqr] at h1
      refine h1.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
      -- the lacunary sums
      obtain ⟨L, hL1, hL2, hL3⟩ := effS_residues c.g h.hg q
      have hqK : c.h * q ≤ K := by omega
      have hqK' : q ≤ K := (Nat.le_mul_of_pos_left q hh0).trans hqK
      have hone : ∀ p ∈ P, ∑ j ∈ Finset.range q, B.term (c.terms.get p).coef
          (φ (effRow σ (t + c.h * j) (c.terms.get p).freq)) x ≤ c.g * (c.nu * K) := by
        intro p hp
        rw [hL3 fun j => B.term (c.terms.get p).coef
          (φ (effRow σ (t + c.h * j) (c.terms.get p).freq)) x]
        calc _ ≤ ∑ _ρ ∈ Finset.range c.g, (c.nu : ℝ) * K := by
              refine Finset.sum_le_sum fun ρ hρ => ?_
              by_cases h0 : L ρ = 0
              · rw [h0]; simp only [Finset.range_zero, Finset.sum_empty]; positivity
              · have hρq := hL2 ρ (Finset.mem_range.mp hρ) h0
                have h4 : c.h * ρ ≤ c.h * q := Nat.mul_le_mul_left _ hρq.le
                have h5 := hE x hx p hp (t + c.h * ρ) (L ρ) (by omega) (by omega)
                  ((hL1 ρ).trans hqK')
                refine le_trans (le_of_eq ?_) h5
                refine Finset.sum_congr rfl fun l _ => ?_
                congr 3; ring
          _ = _ := by simp
      have hsum : ∑ j ∈ Finset.range q, e (t + c.h * j) ≤
          (Real.log θ / 2 * c.h - c.kappa) * q + T * (c.g * (c.nu * K)) := by
        simp only [he]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        refine add_le_add (le_of_eq (by simp; ring)) ?_
        calc _ ≤ ∑ _p ∈ P, (c.g : ℝ) * (c.nu * K) := Finset.sum_le_sum hone
          _ = P.card * (c.g * (c.nu * K)) := by simp
          _ ≤ _ := by gcongr
      have hνt : T * (c.g * (c.nu * K)) = c.gamma / 2 * K := by
        have h6 := (Rat.cast_inj (α := ℝ)).mpr h.nu_total
        push_cast at h6
        rw [hT, ← h6]; ring
      have hκ := h.gamma_le_kappa
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hm : ((c.h * q : ℕ) : ℝ) ≤ m' := by exact_mod_cast (by omega : c.h * q ≤ m')
      push_cast at hm
      have h7 : (Real.log θ / 2 * c.h - c.kappa) * q ≤
          (Real.log θ / 2 - c.gamma) * (c.h * q) := by nlinarith
      have h8 := mul_le_mul_of_nonneg_left hm hω
      linarith
    -- the early part
    have hexp1 : 1 ≤ Real.exp (c.gamma / 2 * K) := Real.one_le_exp (by positivity)
    have hexp2 : ∀ m : ℕ, 1 ≤ Real.exp ((Real.log θ / 2 - c.gamma) * m) := fun m =>
      Real.one_le_exp (by positivity)
    have hA2 : A ≤ A ^ 2 := by nlinarith
    change frobeniusNorm (additiveFourierProduct σ m (z i)) ≤ _
    by_cases him' : i + m ≤ c.n
    · have h1 := c.short_bound σ m (by omega) (z i)
      calc _ ≤ A := h1
        _ ≤ c.const σ := hA2.trans hACC
        _ = c.const σ * 1 * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hC0) (hexp2 m) zero_le_one hCe
    · obtain ⟨s, m', hs, hsm, hsn⟩ : ∃ s m', s ≤ c.n ∧ m = s + m' ∧ c.n ≤ i + s :=
        ⟨c.n - i, m - (c.n - i), by omega, by omega, by omega⟩
      rw [hsm, additiveFourierProduct_add, ← hzadd]
      refine (frobeniusNorm_mul_le _ _).trans ?_
      have h1 := hlate (i + s) m' hsn (by omega)
      have h2 := c.short_bound σ s (by omega) (z i)
      have h3 : Real.exp ((Real.log θ / 2 - c.gamma) * m') ≤
          Real.exp ((Real.log θ / 2 - c.gamma) * (s + m' : ℕ)) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hω)
        push_cast
        have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        linarith
      have hA0 : 0 ≤ A := by linarith
      calc _ ≤ A * Real.exp (c.gamma / 2 * K) * Real.exp ((Real.log θ / 2 - c.gamma) * m') * A :=
            mul_le_mul h1 h2 (frobeniusNorm_nonneg _) (by positivity)
        _ = A ^ 2 * Real.exp (c.gamma / 2 * K) * Real.exp ((Real.log θ / 2 - c.gamma) * m') := by
            ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hACC (Real.exp_pos _).le) h3
            (Real.exp_pos _).le hCe

end Abstract

/-! ### The two bases -/

/-- The letter torus with its integral rows. -/
def effTorusBase (d : ℕ) : BinCharacterBase (letterTorusHaar d) (Fin d → ℤ) where
  pair k z := ∑ i, k i • z i
  pair_add m n x := by simp [add_smul, Finset.sum_add_distrib]
  pair_cont n := continuous_finsetSum _ (fun i _ => (continuous_apply i).zsmul (n i))
  pair_mp n hn := by
    let f : (Fin d → FrequencyCircle) →+ FrequencyCircle :=
      { toFun := fun z => ∑ i, n i • z i
        map_zero' := by simp
        map_add' := fun x y => by simp [smul_add, Finset.sum_add_distrib] }
    have hc : Continuous f := by
      change Continuous (fun z : Fin d → FrequencyCircle => ∑ i, n i • z i)
      exact continuous_finsetSum _ (fun i _ => (continuous_apply i).zsmul (n i))
    have hs : Function.Surjective f := by
      intro t
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
      refine ⟨Pi.single i (DivisibleBy.div t (n i)), ?_⟩
      change ∑ l, n l • (Pi.single i (DivisibleBy.div t (n i)) : Fin d → FrequencyCircle) l = t
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]; exact DivisibleBy.div_cancel t hi
      · intro l _ hl; rw [Pi.single_eq_of_ne hl, smul_zero]
      · simp
    exact AddMonoidHom.measurePreserving hc hs (by simp)

/-- The value of an integral row on an integral column, as a real functional. -/
def effSFunctional (w : Fin d → ℤ) : (Fin d → ℤ) →+ ℝ where
  toFun x := ((∑ i, x i * w i : ℤ) : ℝ)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem effS_functional_abs (w x : Fin d → ℤ) :
    |effSFunctional w x| = ((|∑ i, x i * w i| : ℤ) : ℝ) := by
  change |((∑ i, x i * w i : ℤ) : ℝ)| = _
  rw [Int.cast_abs]

/-- Lacunarity on the full torus. -/
theorem effS_lac_torus {σ : Substitution (Fin d)} {B : ℕ} (haux : effAux σ B = true) {n G : ℕ}
    (hG : 1 ≤ G) (k : Fin d → ℤ) (κ : EffKind) (hk : effKindOK σ .torus n G k κ = true)
    (hl : κ.lac = true) : ∃ ℓ : (Fin d → ℤ) →+ ℝ, ∀ t, n ≤ t →
      0 < |ℓ (effRow σ t k)| ∧ 3 * |ℓ (effRow σ t k)| ≤ |ℓ (effRow σ (t + G) k)| := by
  rcases κ with _ | b | _ | b
  · simp [EffKind.lac] at hl
  · simp [EffKind.lac] at hl
  · refine ⟨effSFunctional fun _ => 1, fun t ht => ?_⟩
    have h := effS_perron_abs haux hk (fun _ => 1) (fun _ => one_pos) t ht
    rw [effS_functional_abs, effS_functional_abs]
    exact_mod_cast h
  · obtain ⟨h1, h2, h3⟩ : (∀ i, effStep σ k i = b * k i) ∧ 3 ≤ |b| ^ G ∧
      EffBase.torus.kills k = false := of_decide_eq_true hk
    refine ⟨effSFunctional k, fun t _ => ?_⟩
    have hx : ∑ i, k i * k i ≠ 0 := by
      intro h0
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (k i)] at h0
      have : ∀ i, k i = 0 := fun i => mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
      exact of_decide_eq_false h3 this
    have e : ∀ t, ∑ i, effRow σ t k i * k i = b ^ t * ∑ i, k i * k i := fun t => by
      rw [effS_row_eigen σ k b h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
    rw [effS_functional_abs, effS_functional_abs, e, e]
    exact_mod_cast effS_eigen_abs h2 hG hx t

/-- Lacunarity on a positive line. -/
theorem effS_lac_line {σ : Substitution (Fin d)} {B : ℕ} (haux : effAux σ B = true) {n G : ℕ}
    (hG : 1 ≤ G) (u : Fin d → ℕ) (hu : ∀ i, 0 < u i) (k : Fin d → ℤ) (κ : EffKind)
    (hk : effKindOK σ (.line u) n G k κ = true)
    (hl : κ.lac = true) : ∃ ℓ : ℤ →+ ℝ, ∀ t, n ≤ t →
      0 < |ℓ (∑ i, effRow σ t k i * (u i : ℤ))| ∧
        3 * |ℓ (∑ i, effRow σ t k i * (u i : ℤ))| ≤
          |ℓ (∑ i, effRow σ (t + G) k i * (u i : ℤ))| := by
  refine ⟨Int.castAddHom ℝ, fun t ht => ?_⟩
  have key : 0 < |∑ i, effRow σ t k i * (u i : ℤ)| ∧
      3 * |∑ i, effRow σ t k i * (u i : ℤ)| ≤ |∑ i, effRow σ (t + G) k i * (u i : ℤ)| := by
    rcases κ with _ | b | _ | b
    · simp [EffKind.lac] at hl
    · simp [EffKind.lac] at hl
    · exact effS_perron_abs haux hk u hu t ht
    · obtain ⟨h1, h2, h3⟩ : (∀ i, effStep σ k i = b * k i) ∧ 3 ≤ |b| ^ G ∧
        (EffBase.line u).kills k = false := of_decide_eq_true hk
      have e : ∀ t, ∑ i, effRow σ t k i * (u i : ℤ) = b ^ t * ∑ i, k i * (u i : ℤ) := fun t => by
        rw [effS_row_eigen σ k b h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
      rw [e, e]
      exact effS_eigen_abs h2 hG (of_decide_eq_false h3) t
  simp only [Int.coe_castAddHom]
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast key

theorem effS_line_phase (u : Fin d → ℕ) (k : Fin d → ℤ) (t : FrequencyCircle) :
    torusPhase k (fun i => u i • t) = binCircleBase.char (∑ i, k i * (u i : ℤ)) t := by
  rw [torusPhase_eq_fourier_sum]
  change _ = (fourier 1 ((∑ i, k i * (u i : ℤ)) • t) : ℂ)
  congr 1
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul, natCast_zsmul]

/-- Paper: e:effective. Soundness of the check: a passing certificate proves the simultaneous
subproduct bounds on its base, with the rational constants computed from it. -/
theorem effCheck_sound (σ : Substitution (Fin d)) (θ : ℝ) (hθ : IsPositivePerronValue σ θ)
    (base : EffBase d) (hbase : base.Positive) (c : EffCert d)
    (hc : effCheck σ base c = true) : base.Products σ θ (c.const σ) c.rate c.gamma := by
  have h := effS_checked hc
  have hG : 1 ≤ c.h * c.g := Nat.mul_pos h.hh h.hg
  cases base with
  | torus =>
    refine effS_products (effTorusBase d) h hθ id id
      (fun k z => torusPhase_eq_fourier_sum k z) (fun k hk z => ?_)
      (fun a ha hl => effS_lac_torus h.aux hG a.freq a.kind (h.kind a ha) hl)
    have hk0 : k = 0 := funext (of_decide_eq_true hk)
    rw [hk0]; exact ampPhase_zero _
  | line u =>
    refine effS_products binCircleBase h hθ _ (fun k => ∑ i, k i * (u i : ℤ))
      (fun k t => effS_line_phase u k t) (fun k hk t => ?_)
      (fun a ha hl => effS_lac_line h.aux hG u hbase a.freq a.kind (h.kind a ha) hl)
    have hk0 : ∑ i, k i * (u i : ℤ) = 0 := of_decide_eq_true hk
    rw [effS_line_phase, hk0]
    simp [BinCharacterBase.char, BinCharacterBase.pair_zero]

end GelfondSarnak.Spectral
