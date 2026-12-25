import GelfondSarnak.AutomaticOrbits.AperiodicStatements
import GelfondSarnak.AutomaticOrbits.OrbitAssembly
import GelfondSarnak.PisotNumeration.CFOrbConst
import GelfondSarnak.PisotNumeration.CAperPhase

/-!
# Theorem `b:aperiodic-orbit` for automatic tuples, reduction to the cylinder claim

Paper: proof of Theorem `b:aperiodic-orbit` ("Every constant input is immediate from the zero
mean on all integers. Fix a nonconstant `P`, and first consider one length-`H` cylinder on the
automatic tuple. Group dependent bases and choose a realizing shift `b_a ≪_{P,H} X^s` per class
as in Lemma `b:integer-conversion`, for the prefix through `max_{n≤X} P(n) + H`. … Uniform
approximation proves the continuous result.").

* `aper_const_case`: constant `P`, any sequence with `F` bounded on the orbit closure.
* `aperTuple_of_core : OrbitClassDecompStatement → AperCoreStatement → …`: uniform cylinder
  approximation (`PisotNumeration.cfOrb_cyl_approx`), the class decomposition and small representatives
  per class (`Automata.small_representatives`), as in the `automaticRate_of_core`
  (`AutomaticOrbits/OrbitAssembly.lean`), whose structure is copied here with the aperiodic weight in place
  of `μ, λ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- Paper: proof of `b:aperiodic-orbit` ("Every constant input is immediate from the zero mean
on all integers"). After `PisotNumeration.cfOrb_const_qual` (stated there for Pisot readings; the proof
only uses a bound of `F` on the orbit closure). -/
theorem aper_const_case {a : ℕ → ℂ} {P : Polynomial ℚ} (hP : P.natDegree = 0) {u : ℕ → ℂ}
    (hu : Morphic.CoprimeMultiplicative u) (hap : Morphic.ProgressionAperiodic u)
    {F : (ℕ → ℂ) → ℂ} {B : ℝ} (hB : ∀ x ∈ cfOrbClosure a, ‖F x‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure a,
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * F (cfOrbShift (intEval P n).toNat x)‖ ≤ ε * X := by
  set B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev := caper_aperiodic_phase hu hap 0 (ε / B') (div_pos hε hB')
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀ + 1, fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX0 : 0 ≤ X := by linarith [show (0 : ℝ) ≤ N₀ from Nat.cast_nonneg _]
  have hN : N₀ ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
  have hm₂' : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  have hs := hN₀ ⌊X⌋₊ hN m₁ m₂ hm₁ hm₂'
  simp only [Polynomial.eval_zero, eR, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hs
  simp_rw [cfOrb_intEval_const hP]
  rw [← Finset.sum_mul, norm_mul]
  have hFx : ‖F (cfOrbShift (intEval P 0).toNat x)‖ ≤ B' :=
    (hB _ (cfOrb_shift_mem hx _)).trans (le_max_left _ _)
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  calc _ ≤ ε / B' * ⌊X⌋₊ * B' := mul_le_mul hs hFx (norm_nonneg _) (by positivity)
    _ = ε * ⌊X⌋₊ := by field_simp
    _ ≤ ε * X := mul_le_mul_of_nonneg_left hNX hε.le

/-- Paper: proof of `b:aperiodic-orbit` for a finite tuple of automatic sequences in arbitrary
integer bases, from the class decomposition and the cylinder claim for the classes. -/
theorem aperTuple_of_core (hD : OrbitClassDecompStatement) (hcore : AperCoreStatement) :
    ∀ a : ℕ → ℂ, IsAutTupleImage a → CXStmtOrbQual a := by
  intro a ha P hP hPn u hu hap F hF ε hε
  obtain ⟨t, pres, ι, rfl⟩ := ha
  set a : ℕ → ℂ := fun n => ι (tupleSeq pres n) with ha_def
  have hfin := OrbitAsm.tupleImage_range_finite pres ι
  obtain ⟨BF, hBF⟩ := (cfOrb_isCompact hfin).exists_bound_of_continuousOn hF
  set B := max BF 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ x ∈ cfOrbClosure a, ‖F x‖ ≤ B := fun x hx => (hBF x hx).trans (le_max_left _ _)
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg
  · exact aper_const_case hdeg0 hu hap hB hε
  obtain ⟨Cu, hCu⟩ := hap.1
  set Bu := max Cu 1 with hBudef
  have hBu : 0 < Bu := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hu' : ∀ n, ‖u n‖ ≤ Bu := fun n => (hCu n).trans (le_max_left _ _)
  obtain ⟨H, Φ, hΦB, hΦ⟩ := cfOrb_cyl_approx hfin hF hB hB0 (η := ε / (2 * Bu)) (by positivity)
  obtain ⟨t', cls, Q, hQ, hind, S, hSf, hSd, M, o, hzero, hrep⟩ := hD t pres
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
  set Cb : ℝ := (Cm : ℝ) * (c₁ + 2) + 1 with hCbdef
  have hCb : 0 < Cb := by positivity
  set s := P.natDegree with hs
  -- the window function of the classes
  set G : (Fin t' → Fin H → Fin t → ℂ) → ℂ := fun Y =>
    Φ (fun j => ι (fun i => Y (cls i) j i)) / ((B + 1 : ℝ) : ℂ) with hGdef
  have hB1 : ‖((B + 1 : ℝ) : ℂ)‖ = B + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hne : ((B + 1 : ℝ) : ℂ) ≠ 0 := by rw [Ne, Complex.ofReal_eq_zero]; linarith
  have hGb : ∀ Y, ‖G Y‖ ≤ 1 := fun Y => by
    rw [hGdef, norm_div, hB1, div_le_one (by linarith)]
    exact (hΦB _).trans (by linarith)
  obtain ⟨X₁, hX₁⟩ := hcore t t' Q hQ hind S M o hzero P hP hdeg hPn u hu hap H G hGb Cb hCb
    (ε / (2 * (B + 1))) (by positivity)
  refine ⟨max X₁ ((H : ℝ) + 1), fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have hXX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hXH : (H : ℝ) + 1 ≤ X := (le_max_right _ _).trans hX
  have hX1 : (1 : ℝ) ≤ X := by linarith [show (0 : ℝ) ≤ H from Nat.cast_nonneg _]
  have hX0 : 0 < X := by linarith
  have hHs : (H : ℝ) ≤ X ^ s := by
    calc (H : ℝ) ≤ X := by linarith
      _ ≤ X ^ s := le_self_pow₀ hX1 (by omega)
  set N : ℕ := ⌊c₁ * X ^ s⌋₊ + H + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hNX : (N : ℝ) ≤ (c₁ + 1) * X ^ s + 1 := by
    have h1 : (⌊c₁ * X ^ s⌋₊ : ℝ) ≤ c₁ * X ^ s := Nat.floor_le (by positivity)
    push_cast [hN]
    linarith
  obtain ⟨bx, hbx⟩ := cfOrb_prefix hfin hx N
  have hcls : ∀ c, ∃ bc : ℕ, bc ≤ Csr c * N ∧ ∀ i < N,
      (M c).lsdOutput (hQ c) (o c) (bc + i) = (M c).lsdOutput (hQ c) (o c) (bx + i) :=
    fun c => hCsr c N bx hN1
  choose bc hbc1 hbc2 using hcls
  have hXs1 : (1 : ℝ) ≤ X ^ s := one_le_pow₀ hX1
  have hbcX : ∀ c, (bc c : ℝ) ≤ Cb * X ^ s := by
    intro c
    have h1 : Csr c ≤ Cm := Finset.single_le_sum (fun c _ => Nat.zero_le (Csr c))
      (Finset.mem_univ c)
    have h2 : (bc c : ℝ) ≤ (Cm : ℝ) * N := by
      have : bc c ≤ Cm * N := (hbc1 c).trans (Nat.mul_le_mul_right _ h1)
      exact_mod_cast this
    have hCm0 : (0 : ℝ) ≤ Cm := Nat.cast_nonneg _
    calc (bc c : ℝ) ≤ (Cm : ℝ) * N := h2
      _ ≤ (Cm : ℝ) * ((c₁ + 1) * X ^ s + 1) := mul_le_mul_of_nonneg_left hNX hCm0
      _ ≤ (Cm : ℝ) * ((c₁ + 1) * X ^ s + X ^ s) := by nlinarith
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
    congr 1
    funext i
    rw [hrep, ← hbc2 (cls i) _ hlt]
    congr 2
    ring
  have hcylEq : ∀ n ∈ Finset.Icc m₁ m₂, cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) =
      ((B + 1 : ℝ) : ℂ) * G (fun c j => (M c).lsdOutput (hQ c) (o c)
        ((intEval P n).toNat + bc c + j)) := by
    intro n hn
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.1 hn).1
    have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 (Finset.mem_Icc.1 hn).2).trans hm₂
    simp only [hGdef]
    rw [mul_div_cancel₀ _ hne]
    unfold cfOrbCyl cfOrbShift
    congr 1
    funext j
    exact hwin n hn1 hnX j j.2
  have hcard : ((Finset.Icc m₁ m₂).card : ℝ) ≤ X := cfprm_card_Icc_le hm₁ hm₂
  have hsplit : ∑ n ∈ Finset.Icc m₁ m₂, u n * F (cfOrbShift (intEval P n).toNat x) =
      ∑ n ∈ Finset.Icc m₁ m₂, u n * (F (cfOrbShift (intEval P n).toNat x) -
        cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)) +
      ((B + 1 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc m₁ m₂, u n *
        G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + bc c + j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hcylEq n hn]
    ring
  have h1 : ‖∑ n ∈ Finset.Icc m₁ m₂, u n * (F (cfOrbShift (intEval P n).toNat x) -
      cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x))‖ ≤ ε / 2 * X := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n ∈ Finset.Icc m₁ m₂, Bu * (ε / (2 * Bu)) := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          exact mul_le_mul (hu' n) (hΦ _ (cfOrb_shift_mem hx _)) (norm_nonneg _) hBu.le
      _ = ((Finset.Icc m₁ m₂).card : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ ≤ X * (ε / 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ε / 2 * X := by ring
  have h2 := hX₁ X hXX₁ bc hbcX m₁ m₂ hm₁ hm₂
  rw [hsplit]
  calc _ ≤ ‖∑ n ∈ Finset.Icc m₁ m₂, u n * (F (cfOrbShift (intEval P n).toNat x) -
        cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x))‖ +
        ‖((B + 1 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc m₁ m₂, u n *
          G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + bc c + j))‖ :=
        norm_add_le _ _
    _ ≤ ε / 2 * X + (B + 1) * (ε / (2 * (B + 1)) * X) := by
        rw [norm_mul, hB1]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ = ε * X := by field_simp; ring

end GelfondSarnak.AutomaticOrbits
