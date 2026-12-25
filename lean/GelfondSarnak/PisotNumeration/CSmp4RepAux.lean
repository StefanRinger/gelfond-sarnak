import GelfondSarnak.PisotNumeration.CSmp4BoxRep
import GelfondSarnak.PisotNumeration.CSmp4Int

/-!
# Auxiliary facts for the local representations

* `csmp4_rep_empty`: short intervals are represented by the empty data measure;
* `csmp4_rep_insert`: enlarging the interval costs `#(new points)/Y`;
* `csmp4_ordConnected_eq`: an order-connected finite set of naturals is an interval;
* `csmp4_sum_enum`: sums over `S` are sums over the copies `ccharEnum S`;
* `csmp4_ccharF_eq`: the character `f(n)` in the coordinates `csmp2PolyR`:
  `f(n) = e(Q_0(n) + ∑_j θ_j z_+((P(n+j) + b_j)/c))`;
* `csmp4_act_one`, `csmp4_act_two`: the actual summands of Type I and Type II.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Short intervals: the empty data measure, error `#J/Y`. -/
theorem csmp4_rep_empty {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ}
    (hplh : PisotLocalHypotheses c sh ε N (csmp4Empty sh)) (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) : CCharLocalRep c sh ε N k θ en Y G J (J.card / Y) := by
  refine ⟨csmp4Empty sh, hplh, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, ?_⟩
  have h0 : ∀ (F : Fin (csmp4Empty sh).count → ℂ), ∑ ι, F ι = 0 := fun F =>
    Finset.sum_eq_zero fun ι _ => Fin.elim0 ι
  rw [h0, sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ y ∈ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hG y))
          (by positivity)
    _ = J.card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

/-- Enlarging the interval. -/
theorem csmp4_rep_insert {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J J' : Finset ℕ} {err : ℝ}
    (h : CCharLocalRep c sh ε N k θ en Y G J err) (hJ : J ⊆ J') (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) :
    CCharLocalRep c sh ε N k θ en Y G J' (err + (J' \ J).card / Y) := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  refine ⟨data, hd, tw, htw, f, hf, term, hterm, ?_⟩
  rw [← Finset.sum_sdiff hJ, mul_add]
  set D := ∑ ι, (data.mass ι : ℂ) * term ι *
    cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι) (data.datum ι).P
      Prod.fst (clocUpperV c ε N) (f ι)
      (fun i j => ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i)
  have h2 : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ ≤ (J' \ J).card / Y := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
    calc Y⁻¹ * ‖∑ y ∈ J' \ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J' \ J, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun y _ => hG y)) (by positivity)
      _ = (J' \ J).card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp
  calc ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y + (Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖
      ≤ ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ + ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖ := by
        rw [add_sub_assoc]; exact norm_add_le _ _
    _ ≤ (J' \ J).card / Y + err := add_le_add h2 hb
    _ = err + (J' \ J).card / Y := add_comm _ _

/-- An order-connected nonempty finite set of naturals is an interval. -/
theorem csmp4_ordConnected_eq (F : Finset ℕ) (hF : Set.OrdConnected (F : Set ℕ))
    (hne : F.Nonempty) :
    F = (Finset.range (F.max' hne - F.min' hne + 1)).image (fun n => F.min' hne + n) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · intro hy
    have h1 := F.min'_le y hy
    have h2 := F.le_max' y hy
    exact ⟨y - F.min' hne, by omega, by omega⟩
  · rintro ⟨n, hn, rfl⟩
    have hle := F.min'_le _ (F.max'_mem hne)
    have hmem := hF.out (F.min'_mem hne) (F.max'_mem hne)
    exact hmem ⟨by omega, by omega⟩

/-- Sums over `S` are sums over the enumerated copies. -/
theorem csmp4_sum_enum {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (F : ℕ → M) :
    ∑ j : Fin S.card, F (ccharEnum S j) = ∑ j ∈ S, F j := by
  unfold ccharEnum
  rw [Equiv.sum_comp S.equivFin.symm (fun j : S => F j)]
  exact Finset.sum_coe_sort S F

theorem csmp4_ccharEnum_injective (S : Finset ℕ) : Function.Injective (ccharEnum S) := by
  intro a b h
  unfold ccharEnum at h
  exact S.equivFin.symm.injective (Subtype.ext h)

theorem csmp4_ccharEnum_mem (S : Finset ℕ) (j : Fin S.card) : ccharEnum S j ∈ S :=
  (S.equivFin.symm j).2

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:pisot-character, the character in the sampling coordinates: if all arguments
`P(n + j) + b_j` lie where `P ≥ 0`, then
`f(n) = e(Q_0(n) + ∑_j θ_j z_+((P(n + j) + b_j)/c))`. -/
theorem csmp4_ccharF_eq {P : Polynomial ℚ} (hP : IntegerValued P) (c : ℝ) (S : Finset ℕ)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (n : ℕ)
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((n : ℝ) + j)) :
    ccharF β c P S b θ Q₀ n = e (Q₀.eval (n : ℝ) + ∑ j : Fin S.card, θ (ccharEnum S j) *
      (posDigitSum β ((csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
        ((n : ℝ) + ccharEnum S j) + b (ccharEnum S j)) / c) : ℝ)) := by
  unfold ccharF
  rw [eR_eq_e]
  congr 2
  rw [csmp4_sum_enum S (fun j => θ j * (posDigitSum β ((csmp2PolyR P.natDegree (csmp4A P)
    (csmp4Bp P) ((n : ℝ) + j) + b j) / c) : ℝ))]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  have hv : ((intEval P (n + j) + (b j : ℤ) : ℤ) : ℝ) =
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((n : ℝ) + j) + b j := by
    push_cast
    rw [csmp4_intEval_eq hP (n + j)]
    push_cast
    ring
  have hv0 : 0 ≤ intEval P (n + j) + (b j : ℤ) := by
    have h1 : (0 : ℝ) ≤ ((intEval P (n + j) + (b j : ℤ) : ℤ) : ℝ) := by
      rw [hv]; exact add_nonneg (hpos j hj) (Nat.cast_nonneg _)
    exact_mod_cast h1
  unfold pisotScore
  rw [ite_eq_left_iff.mpr (fun h => absurd hv0 h), hv]


end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

/-- An interval `J ⊆ [Y, 2Y)` as a box `[A, A + L)`, `L ≤ Y`, plus at most one point. -/
theorem csmp4_Jbox (J : Finset ℕ) (hJ : Set.OrdConnected (J : Set ℕ)) {Y : ℝ}
    (hlow : ∀ n ∈ J, Y ≤ n) (hup : ∀ n ∈ J, (n : ℝ) < 2 * Y) (hne : J.Nonempty) :
    ∃ A L : ℕ, Y ≤ A ∧ (L : ℝ) ≤ Y ∧ (A : ℝ) + L ≤ 2 * Y + 1 ∧ J.card ≤ L + 1 ∧
      (Finset.range L).image (fun n : ℕ => ((A : ℤ) + n).toNat) ⊆ J ∧
      (J \ (Finset.range L).image (fun n : ℕ => ((A : ℤ) + n).toNat)).card ≤ 1 := by
  have hJe := csmp4_ordConnected_eq J hJ hne
  set A := J.min' hne with hA
  set Lf := J.max' hne - J.min' hne + 1 with hLf
  have hAY : Y ≤ A := hlow _ (J.min'_mem hne)
  have hmax : ((J.max' hne : ℕ) : ℝ) < 2 * Y := hup _ (J.max'_mem hne)
  have hle := J.min'_le _ (J.max'_mem hne)
  have hY0 : 0 ≤ Y := by
    have : ((J.min' hne : ℕ) : ℝ) ≤ (J.max' hne : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hdiff : J.max' hne - J.min' hne ≤ ⌊Y⌋₊ := by
    apply Nat.le_floor
    have : ((J.max' hne - J.min' hne : ℕ) : ℝ) = (J.max' hne : ℝ) - (J.min' hne : ℝ) := by
      push_cast [hle]; ring
    rw [this]; linarith
  have htoNat : ∀ n : ℕ, ((A : ℤ) + n).toNat = A + n := fun n => by
    rw [show ((A : ℤ) + n) = ((A + n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  refine ⟨A, min Lf ⌊Y⌋₊, hAY, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hY0)
  · have h1 : ((min Lf ⌊Y⌋₊ : ℕ) : ℝ) ≤ Lf := Nat.cast_le.mpr (min_le_left _ _)
    have h2 : (A : ℝ) + Lf = (J.max' hne : ℝ) + 1 := by
      rw [hLf]; push_cast [hle]; ring
    linarith
  · rw [hJe, Finset.card_image_of_injective _ (fun x y h => by simpa using h),
      Finset.card_range]
    omega
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    rw [htoNat, hJe]
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hn; omega), rfl⟩
  · refine (Finset.card_le_card (t := {A + min Lf ⌊Y⌋₊}) ?_).trans (by simp)
    intro y hy
    rw [Finset.mem_sdiff] at hy
    obtain ⟨hyJ, hyn⟩ := hy
    rw [hJe] at hyJ
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hyJ
    have hn' := Finset.mem_range.mp hn
    rw [Finset.mem_singleton]
    by_contra hne'
    apply hyn
    refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, htoNat n⟩
    omega

end GelfondSarnak.PisotNumeration
