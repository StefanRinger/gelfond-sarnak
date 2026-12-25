import GelfondSarnak.AutomaticOrbits.OrbitPowerLevel
import GelfondSarnak.AutomaticOrbits.OrbitPowerMain
import GelfondSarnak.AutomaticOrbits.OrbitAssembly
import GelfondSarnak.AutomaticOrbits.OrbitBase
import GelfondSarnak.AutomaticOrbits.TwoEndsShift

/-!
# Assembly of the power saving with progressions and twists

`AutomaticOrbitPowerStatement` (form `CXStmtOrbPower` of Theorem C (ii)) for tuples of
automatic sequences, along the proof of Corollary `cor:automatic-rate`
(`automaticRate_of_core`, module `OrbitAssembly`):

* constant `P`: Lemma `a:polynomial-twist` on the progression cut (`OrbitPowerG.grh_cut_sum`
  with one class), a cut of modulus `m > X^{γ/2}` bounded trivially;
* `deg P ≥ 1`: the class decomposition (`orbitClassDecomp_holds`), small representatives per
  class, and the twisted growing-cylinder estimate `OrbitPowerCoreStatement` with the fixed
  window length `H = h + 1`; the cylinder `F = Φ(x_0, …, x_{h−1})` is read off exactly from the
  joint windows (no oscillation term). For `X^κ < H` the trivial bound.

* `automaticOrbitPower_of_core (hD : OrbitClassDecompStatement) (hCore : OrbitPowerCoreStatement) :
  AutomaticOrbitPowerStatement`;
* `automaticOrbitPower_of (hC : ZOneComparisonStatement) : AutomaticOrbitPowerStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace OrbitPowerAsm

/-- Paper: Lemma `a:polynomial-twist` on a progression cut, for `μ` and `λ` (no cylinder):
`|∑_{n ∈ 𝒫, n ≤ X} u(n) e(Q₀(n))| ≤ C X^{1−γ/2}` uniformly in the cut, `γ` the polynomial
exponent of degree `k`. -/
theorem cut_twist_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ArithmeticWeight,
      (u = .moebius ∨ u = .liouville) → ∀ cut : ProgressionCut, ∀ Q₀ : Polynomial ℝ,
      Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ))‖ ≤
          C * X ^ (1 - GRH.polynomialExponent k / 2) := by
  obtain ⟨CG, hCG, hgrh⟩ := OrbitPowerG.grh_cut_sum k
  refine ⟨CG + 2, by linarith, ?_⟩
  intro X hX u hu cut Q₀ hQ₀
  have hγ0 : 0 < GRH.polynomialExponent k := GRH.polynomialExponent_pos k
  have hγ1 : GRH.polynomialExponent k < 1 / 2 := GRH.polynomialExponent_lt_half k
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXη : 0 ≤ X ^ (1 - GRH.polynomialExponent k / 2) := Real.rpow_nonneg hX0.le _
  by_cases hmbig : X ^ (GRH.polynomialExponent k / 2) < (cut.modulus : ℝ)
  · have htriv := OrbitPowerMain.trivial_cut_bound u hu Q₀ (fun _ : ℕ => ())
      (fun _ => (1 : ℂ)) (fun _ => by simp) (cut.indices ⌊X⌋₊)
    simp only [mul_one] at htriv
    have hc := OrbitPowerMain.large_modulus_card cut hX1 hmbig le_rfl (by linarith)
    calc _ ≤ _ := htriv
      _ ≤ 2 * X ^ (1 - GRH.polynomialExponent k / 2) := hc
      _ ≤ (CG + 2) * X ^ (1 - GRH.polynomialExponent k / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hXη
  · push Not at hmbig
    have hN2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
    have h := hgrh (Finset.univ : Finset Unit) ⌊X⌋₊ hN2 1 le_rfl (fun _ _ => True)
      (fun _ _ => (1 : ℂ)) (fun _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ _ => trivial) u hu Q₀
      hQ₀ cut
    simp only [Finset.univ_unique, Finset.sum_singleton, if_true, mul_one,
      Finset.card_singleton, Nat.cast_one, one_mul] at h
    have hN : ((⌊X⌋₊ : ℕ) : ℝ) ^ (1 - GRH.polynomialExponent k) ≤
        X ^ (1 - GRH.polynomialExponent k) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hX0.le) (by linarith)
    have e : X ^ (GRH.polynomialExponent k / 2) * X ^ (1 - GRH.polynomialExponent k) =
        X ^ (1 - GRH.polynomialExponent k / 2) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have hp0 : 0 ≤ ((⌊X⌋₊ : ℕ) : ℝ) ^ (1 - GRH.polynomialExponent k) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc _ ≤ _ := h
      _ ≤ X ^ (GRH.polynomialExponent k / 2) * (CG * X ^ (1 - GRH.polynomialExponent k)) :=
          mul_le_mul hmbig (mul_le_mul_of_nonneg_left hN hCG.le)
            (mul_nonneg hCG.le hp0) (Real.rpow_nonneg hX0.le _)
      _ = CG * X ^ (1 - GRH.polynomialExponent k / 2) := by rw [← e]; ring
      _ ≤ (CG + 2) * X ^ (1 - GRH.polynomialExponent k / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hXη

/-- A cylinder function is bounded on the windows with letters in a finite alphabet. -/
theorem window_bound {a : ℕ → ℂ} (ha : (Set.range a).Finite) {h : ℕ}
    (Φ : (Fin h → ℂ) → ℂ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w : Fin h → ℂ, (∀ j, w j ∈ Set.range a) → ‖Φ w‖ ≤ B := by
  have hS : (Set.pi Set.univ fun _ : Fin h => Set.range a).Finite :=
    Set.Finite.pi (t := fun _ : Fin h => Set.range a) fun _ => ha
  obtain ⟨B, hB⟩ := (hS.image fun w => ‖Φ w‖).bddAbove
  refine ⟨max B 1, le_max_right _ _, fun w hw => ?_⟩
  exact (hB ⟨w, fun j _ => hw j, rfl⟩).trans (le_max_left _ _)

/-- The bound of a cylinder function on the orbit closure. -/
theorem cyl_bound {a : ℕ → ℂ} (ha : (Set.range a).Finite) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ)
    {B : ℝ} (hB : ∀ w : Fin h → ℂ, (∀ j, w j ∈ Set.range a) → ‖Φ w‖ ≤ B) {x : ℕ → ℂ}
    (hx : x ∈ cfOrbClosure a) : ‖cfOrbCyl Φ x‖ ≤ B := by
  obtain ⟨b, hb⟩ := cfOrb_prefix ha hx h
  exact hB _ fun j => ⟨b + j, (hb j j.2).symm⟩

/-- The trivial bound of a twisted sum of terms bounded by `B`. -/
theorem trivial_bound_B (u : ArithmeticWeight) (hu : u = .moebius ∨ u = .liouville)
    (Q₀ : Polynomial ℝ) (F : ℕ → ℂ) {B : ℝ} (I : Finset ℕ) (hF : ∀ n ∈ I, ‖F n‖ ≤ B) :
    ‖∑ n ∈ I, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * F n‖ ≤ (I.card : ℝ) * B := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ I, ‖(u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * F n‖ ≤ ∑ _n ∈ I, B := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, norm_mul, OrbitPowerG.norm_eR_eq_one, mul_one]
        have h1 := GRH.signedWeight_norm_le_one u hu n
        calc ‖(u.value n : ℂ)‖ * ‖F n‖ ≤ 1 * B :=
              mul_le_mul h1 (hF n hn) (norm_nonneg _) zero_le_one
          _ = B := one_mul B
    _ = (I.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Constant `P`: the modulus-one twisted estimate on the cut times the constant cylinder
value. -/
theorem constant_case {a : ℕ → ℂ} (hfin : (Set.range a).Finite) {h : ℕ}
    (Φ : (Fin h → ℂ) → ℂ) {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ w : Fin h → ℂ, (∀ j, w j ∈ Set.range a) → ‖Φ w‖ ≤ B)
    (P : Polynomial ℚ) (hdeg0 : P.natDegree = 0) (k : ℕ) :
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure a,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤ C * X ^ (1 - η) := by
  obtain ⟨C, hC, hcut⟩ := cut_twist_bound k
  have hγ0 : 0 < GRH.polynomialExponent k := GRH.polynomialExponent_pos k
  refine ⟨GRH.polynomialExponent k / 2, C * B, by positivity, ?_⟩
  intro X hX x hx u hu cut _ Q₀ hQ₀
  have hPc : ∀ n, intEval P n = intEval P 1 := by
    intro n
    unfold intEval
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    simp
  simp only [hPc]
  rw [← Finset.sum_mul, norm_mul]
  have hF := cyl_bound hfin Φ hB (cfOrb_shift_mem hx (intEval P 1).toNat)
  have hS := hcut X hX u hu cut Q₀ hQ₀
  have hX0 : 0 < X := by linarith
  have hp : 0 ≤ C * X ^ (1 - GRH.polynomialExponent k / 2) :=
    mul_nonneg hC.le (Real.rpow_nonneg hX0.le _)
  calc _ ≤ (C * X ^ (1 - GRH.polynomialExponent k / 2)) * B :=
        mul_le_mul hS hF (norm_nonneg _) hp
    _ = C * B * X ^ (1 - GRH.polynomialExponent k / 2) := by ring

/-- `deg P ≥ 1`: small representatives per class and the twisted growing-cylinder estimate
with the fixed window length `H = h + 1`. -/
theorem positive_degree_case (hCore : OrbitPowerCoreStatement) {t : ℕ} (pres : Fin t → AutPres)
    (ι : (Fin t → ℂ) → ℂ) {t' : ℕ} (cls : Fin t → Fin t') (Q : Fin t' → ℕ)
    (hQ : ∀ c, 2 ≤ Q c) (hind : MulIndependentBases Q) (S : Fin t' → Type)
    [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)]
    (M : ∀ c, Automaton (Q c) (S c)) (o : ∀ c, S c → (Fin t → ℂ))
    (hzero : ∀ c s, o c ((M c).step ⟨0, by have := hQ c; omega⟩ s) = o c s)
    (hrep : ∀ n i, tupleSeq pres n i = (M (cls i)).lsdOutput (hQ (cls i)) (o (cls i)) n i)
    {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ w : Fin h → ℂ, (∀ j, w j ∈ Set.range (fun n => ι (tupleSeq pres n))) →
      ‖Φ w‖ ≤ B)
    (P : Polynomial ℚ) (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (k : ℕ) :
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure (fun n => ι (tupleSeq pres n)),
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤ C * X ^ (1 - η) := by
  have hfin := OrbitAsm.tupleImage_range_finite pres ι
  have hsr : ∀ c, ∃ C : ℕ, ∀ H n : ℕ, 1 ≤ H → ∃ b : ℕ, b ≤ C * H ∧
      ∀ i < H, (M c).lsdOutput (hQ c) (o c) (b + i) =
        (M c).lsdOutput (hQ c) (o c) (n + i) := by
    intro c
    exact (M c).small_representatives (hQ c) (o c) (fun w => by
      rw [(M c).run_append, (M c).run_singleton]
      exact hzero c _)
  choose Csr hCsr using hsr
  obtain ⟨c₁, hc₁, hc₁b⟩ := intEval_toNat_le P
  set Cm : ℕ := ∑ c, Csr c with hCm
  set Cb : ℝ := (Cm : ℝ) * (c₁ + 1) + 1 with hCbdef
  have hCb : 0 < Cb := by positivity
  obtain ⟨κ₀, η, K, hκ₀, hη, hK⟩ := hCore t t' Q hQ hind S M o hzero P hP hdeg hPn Cb hCb k
  set κ := min κ₀ 1 with hκdef
  have hκ : 0 < κ := lt_min hκ₀ one_pos
  set H : ℕ := h + 1 with hHdef
  set X₁ : ℝ := (H : ℝ) ^ (1 / κ) with hX₁def
  refine ⟨η, (max K 0 + X₁ ^ η) * B, hη, ?_⟩
  intro X hX x hx u hu cut hcut Q₀ hQ₀
  set a : ℕ → ℂ := fun n => ι (tupleSeq pres n) with ha_def
  have hX0 : 0 < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hXη : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hX0.le _
  have hX₁η : 0 ≤ X₁ ^ η := Real.rpow_nonneg (by positivity) _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  by_cases hHsmall : X ^ κ < (H : ℝ)
  · -- bounded range: the trivial bound
    have htriv := trivial_bound_B u hu Q₀
      (fun n => cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)) (cut.indices ⌊X⌋₊)
      (fun n _ => cyl_bound hfin Φ hB (cfOrb_shift_mem hx _))
    have hcard := OrbitPowerMain.cut_card_le_X cut hX0.le
    have hXX₁ : X ≤ X₁ := by
      calc X = (X ^ κ) ^ (1 / κ) := by
            rw [← Real.rpow_mul hX0.le, mul_one_div_cancel hκ.ne', Real.rpow_one]
        _ ≤ (H : ℝ) ^ (1 / κ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hHsmall.le (by positivity)
    have hXsplit : X = X ^ η * X ^ (1 - η) := by rw [← Real.rpow_add hX0]; simp
    have hXη' : X ^ η ≤ X₁ ^ η := Real.rpow_le_rpow hX0.le hXX₁ hη.le
    have hfin' : (max K 0 + X₁ ^ η) * B * X ^ (1 - η) =
        max K 0 * B * X ^ (1 - η) + (X₁ ^ η * X ^ (1 - η)) * B := by ring
    have h0 : 0 ≤ max K 0 * B * X ^ (1 - η) := mul_nonneg (mul_nonneg hK0 hB0) hXη
    calc _ ≤ ((cut.indices ⌊X⌋₊).card : ℝ) * B := htriv
      _ ≤ X * B := mul_le_mul_of_nonneg_right hcard hB0
      _ = (X ^ η * X ^ (1 - η)) * B := by rw [← hXsplit]
      _ ≤ (X₁ ^ η * X ^ (1 - η)) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXη' hXη) hB0
      _ ≤ (max K 0 + X₁ ^ η) * B * X ^ (1 - η) := by rw [hfin']; linarith
  push Not at hHsmall
  have hH1 : 1 ≤ H := by omega
  set s := P.natDegree with hs
  have hHX : (H : ℝ) ≤ X ^ κ₀ :=
    hHsmall.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _))
  have hHs : (H : ℝ) ≤ X ^ s := by
    calc (H : ℝ) ≤ X ^ κ := hHsmall
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _)
      _ = X := Real.rpow_one X
      _ ≤ X ^ s := le_self_pow₀ hX1 (by omega)
  set N : ℕ := ⌊c₁ * X ^ s⌋₊ + H with hN
  have hN1 : 1 ≤ N := by omega
  have hNX : (N : ℝ) ≤ (c₁ + 1) * X ^ s := by
    have h1 : (⌊c₁ * X ^ s⌋₊ : ℝ) ≤ c₁ * X ^ s := Nat.floor_le (by positivity)
    push_cast [hN]
    linarith
  obtain ⟨bx, hbx⟩ := cfOrb_prefix hfin hx N
  have hcls : ∀ c, ∃ bc : ℕ, bc ≤ Csr c * N ∧ ∀ i < N,
      (M c).lsdOutput (hQ c) (o c) (bc + i) = (M c).lsdOutput (hQ c) (o c) (bx + i) :=
    fun c => hCsr c N bx hN1
  choose bc hbc1 hbc2 using hcls
  have hbcX : ∀ c, (bc c : ℝ) ≤ Cb * X ^ s := by
    intro c
    have h1 : Csr c ≤ Cm := Finset.single_le_sum (fun c _ => Nat.zero_le (Csr c))
      (Finset.mem_univ c)
    have h2 : (bc c : ℝ) ≤ (Cm : ℝ) * N := by
      have : bc c ≤ Cm * N := (hbc1 c).trans (Nat.mul_le_mul_right _ h1)
      exact_mod_cast this
    have hXs : 0 ≤ X ^ s := by positivity
    calc (bc c : ℝ) ≤ (Cm : ℝ) * N := h2
      _ ≤ (Cm : ℝ) * ((c₁ + 1) * X ^ s) := mul_le_mul_of_nonneg_left hNX (Nat.cast_nonneg _)
      _ ≤ Cb * X ^ s := by rw [hCbdef]; nlinarith
  -- the windows of `x` at the polynomial times
  have hwin : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → ∀ j : ℕ, j < H →
      x ((intEval P n).toNat + j) = ι (fun i =>
        (M (cls i)).lsdOutput (hQ (cls i)) (o (cls i))
          ((intEval P n).toNat + bc (cls i) + j) i) := by
    intro n hn1 hnX j hj
    have hy : (intEval P n).toNat ≤ ⌊c₁ * X ^ s⌋₊ := by
      apply Nat.le_floor
      calc (((intEval P n).toNat : ℕ) : ℝ) ≤ c₁ * (n : ℝ) ^ s := hc₁b n hn1
        _ ≤ c₁ * X ^ s := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hnX s) (by linarith)
    have hlt : (intEval P n).toNat + j < N := by omega
    rw [hbx _ hlt]
    simp only [ha_def]
    congr 1
    funext i
    rw [hrep, ← hbc2 (cls i) _ hlt, Nat.add_right_comm, Nat.add_comm (bc (cls i))]
  -- the exact cylinder readout
  obtain ⟨g, hg⟩ : ∃ g : (Fin H → ℂ) → ℂ, g = fun w =>
      if ∀ j : Fin h, w (Fin.castSucc j) ∈ Set.range a then Φ (fun j => w (Fin.castSucc j))
      else 0 := ⟨_, rfl⟩
  have hgb : ∀ w, ‖g w‖ ≤ B := by
    intro w
    rw [hg]
    dsimp only
    split_ifs with hw
    · exact hB _ hw
    · simpa using hB0
  have hBpos : 0 < B := by linarith
  have hBC : (B : ℂ) ≠ 0 := by exact_mod_cast hBpos.ne'
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin t' → Fin H → Fin t → ℂ) → ℂ, G = fun Y =>
      g (fun j => ι (fun i => Y (cls i) j i)) / (B : ℂ) := ⟨_, rfl⟩
  have hGb : ∀ Y, ‖G Y‖ ≤ 1 := by
    intro Y
    simp only [hGdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBpos]
    rw [div_le_one hBpos]
    exact hgb _
  have hcore := hK X hX H hH1 hHX bc hbcX G hGb u hu cut hcut Q₀ hQ₀
  have hident : ∀ n ∈ cut.indices ⌊X⌋₊,
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) =
        (B : ℂ) * ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
          G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + bc c + j))) := by
    intro n hn
    have hmem := ((OrbitPowerG.mem_cut_indices cut _ n).1 hn).1
    have hn1 : 1 ≤ n := hmem.1
    have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 hmem.2).trans (Nat.floor_le hX0.le)
    have hGeq : (B : ℂ) * G (fun c j => (M c).lsdOutput (hQ c) (o c)
        ((intEval P n).toNat + bc c + j)) =
        g (fun j : Fin H => x ((intEval P n).toNat + j)) := by
      simp only [hGdef]
      rw [mul_div_cancel₀ _ hBC]
      congr 1
      funext j
      exact (hwin n hn1 hnX j j.2).symm
    obtain ⟨b', hb'⟩ := cfOrb_prefix hfin (cfOrb_shift_mem hx (intEval P n).toNat) h
    have hgv : g (fun j : Fin H => x ((intEval P n).toNat + j)) =
        cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) := by
      rw [hg]
      dsimp only
      rw [if_pos (fun j => ⟨b' + j, (hb' j j.2).symm⟩)]
      rfl
    rw [← hgv, ← hGeq]
    ring
  rw [Finset.sum_congr rfl hident, ← Finset.mul_sum, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hB0]
  have hK' : K * X ^ (1 - η) ≤ (max K 0 + X₁ ^ η) * X ^ (1 - η) :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left K 0]) hXη
  calc B * _ ≤ B * (K * X ^ (1 - η)) := mul_le_mul_of_nonneg_left hcore hB0
    _ ≤ B * ((max K 0 + X₁ ^ η) * X ^ (1 - η)) := mul_le_mul_of_nonneg_left hK' hB0
    _ = (max K 0 + X₁ ^ η) * B * X ^ (1 - η) := by ring

end OrbitPowerAsm

open OrbitPowerAsm

/-- Paper: Theorem C (ii), form `CXStmtOrbPower`, for tuples of automatic sequences
(`AutomaticOrbitPowerStatement`), from the class decomposition and the twisted growing-cylinder
power saving. -/
theorem automaticOrbitPower_of_core (hD : OrbitClassDecompStatement)
    (hCore : OrbitPowerCoreStatement) : AutomaticOrbitPowerStatement := by
  intro a ha h Φ P hP hPn k
  obtain ⟨t, pres, ι, rfl⟩ := ha
  have hfin := OrbitAsm.tupleImage_range_finite pres ι
  obtain ⟨B, hB1, hB⟩ := window_bound hfin Φ
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg
  · exact constant_case hfin Φ (by linarith) hB P hdeg0 k
  · obtain ⟨t', cls, Q, hQ, hind, S, hSf, hSd, M, o, hzero, hrep⟩ := hD t pres
    exact positive_degree_case hCore pres ι cls Q hQ hind S M o hzero hrep Φ hB1 hB P hP hdeg
      hPn k

/-- Paper: `AutomaticOrbitPowerStatement` from Proposition `b:z1-comparison`
(`b:z1-comparison` with twist degree `k`, the two-ends approximation, Lemma
`a:polynomial-twist`). -/
theorem automaticOrbitPower_of (hC : ZOneComparisonStatement) : AutomaticOrbitPowerStatement :=
  automaticOrbitPower_of_core orbitClassDecomp_holds
    (orbitPowerCore_of_level (orbitPowerLevel_of hC twoEndsShift_holds))

end GelfondSarnak.AutomaticOrbits
