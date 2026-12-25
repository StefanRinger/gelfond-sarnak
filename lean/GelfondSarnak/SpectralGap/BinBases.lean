import GelfondSarnak.SpectralGap.BinArith
import GelfondSarnak.SpectralGap.BinFibreGap
import GelfondSarnak.Spectral.BinaryExpandingLogGap

/-!
# The torus and line bases, and the Perron circles over fixed points

Paper: e:binary-proof. The two character bases, the integral Perron direction in the neutral
and rank-one cases, and the covering of orbit points by Perron circles over fixed points.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

instance bin_circleHaar_isAddHaar : Measure.IsAddHaarMeasure circleHaar := by
  unfold circleHaar; infer_instance

instance bin_torusHaar_isAddHaar (d : ℕ) : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
  unfold letterTorusHaar; infer_instance

/-- The full torus with its integral rows. -/
def binTorusBase : BinCharacterBase (letterTorusHaar 2) (Fin 2 → ℤ) where
  pair k z := ∑ i, k i • z i
  pair_add m n x := by simp [add_smul, Finset.sum_add_distrib]
  pair_cont n := continuous_finsetSum _ (fun i _ => (continuous_apply i).zsmul (n i))
  pair_mp n hn := by
    let f : (Fin 2 → FrequencyCircle) →+ FrequencyCircle :=
      { toFun := fun z => ∑ i, n i • z i
        map_zero' := by simp
        map_add' := fun x y => by simp [smul_add, Finset.sum_add_distrib] }
    have hc : Continuous f := by
      change Continuous (fun z : Fin 2 → FrequencyCircle => ∑ i, n i • z i)
      exact continuous_finsetSum _ (fun i _ => (continuous_apply i).zsmul (n i))
    have hs : Function.Surjective f := by
      intro t
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
      refine ⟨Pi.single i (DivisibleBy.div t (n i)), ?_⟩
      change ∑ l, n l • (Pi.single i (DivisibleBy.div t (n i)) : Fin 2 → FrequencyCircle) l = t
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]; exact DivisibleBy.div_cancel t hi
      · intro l _ hl; rw [Pi.single_eq_of_ne hl, smul_zero]
      · simp
    exact AddMonoidHom.measurePreserving hc hs (by simp)

/-- The circle with its integral frequencies. -/
def binCircleBase : BinCharacterBase circleHaar ℤ where
  pair n t := n • t
  pair_add m n x := add_smul m n x
  pair_cont n := continuous_id.zsmul n
  pair_mp n hn := by
    let f : FrequencyCircle →+ FrequencyCircle := zsmulAddGroupHom n
    have hc : Continuous f := continuous_id.zsmul n
    have hs : Function.Surjective f := fun t =>
      ⟨DivisibleBy.div t n, DivisibleBy.div_cancel t hn⟩
    exact AddMonoidHom.measurePreserving hc hs (by simp)

theorem binTorusBase_char (k : Fin 2 → ℤ) (z : Fin 2 → FrequencyCircle) :
    torusPhase k z = binTorusBase.char k z := torusPhase_eq_fourier_sum k z

theorem binCircleBase_char (u : Fin 2 → ℕ) (k : Fin 2 → ℤ) (t : FrequencyCircle) :
    torusPhase k (fun i => u i • t) = binCircleBase.char (binLineFreq u k) t := by
  rw [torusPhase_eq_fourier_sum]
  change _ = (fourier 1 (binLineFreq u k • t) : ℂ)
  congr 1
  rw [Fin.sum_univ_two, binLineFreq, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]

/-- Paper: e:binary-proof. The eigenvalue data of a powered binary substitution. -/
structure BinData (σ : Substitution (Fin 2)) (lam β : ℝ) : Prop where
  perron : IsPositivePerronValue σ lam
  hb : 0 < incidenceMatrix σ 0 1
  hc : 0 < incidenceMatrix σ 1 0
  htr : lam + β = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1
  hdet : lam * β = (incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
      incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0
  h4 : 4 < lam
  hβ : |β| < lam

theorem bin_perron_gt_diag (σ : Substitution (Fin 2)) (θ : ℝ) (hP : IsPositivePerronValue σ θ)
    (hb : 0 < incidenceMatrix σ 0 1) (hc : 0 < incidenceMatrix σ 1 0) :
    (incidenceMatrix σ 0 0 : ℝ) < θ ∧ (incidenceMatrix σ 1 1 : ℝ) < θ := by
  obtain ⟨_, v, hv, he⟩ := hP
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hb' : (0 : ℝ) < incidenceMatrix σ 0 1 := by exact_mod_cast hb
  have hc' : (0 : ℝ) < incidenceMatrix σ 1 0 := by exact_mod_cast hc
  have p0 := mul_pos hb' (hv 1)
  have p1 := mul_pos hc' (hv 0)
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith) (hv 0).le
  · exact lt_of_mul_lt_mul_right (by linarith) (hv 1).le

theorem bin_continuous_action (σ : Substitution (Fin 2)) : Continuous (incidenceTorusAction σ) := by
  rw [← integerTorusHom_incidence]; exact continuous_integerTorusHom _

/-- The uniform majorant on Perron circles over fixed points. -/
theorem bin_fibre_majorant (σ : Substitution (Fin 2)) (θ : ℝ) (hP : IsPositivePerronValue σ θ)
    (h4 : 4 < θ) (L : ℤ) (hL : (L : ℝ) = θ) (v : Fin 2 → ℕ) (hv : ∀ i, 0 < v i)
    (hev : ∀ i, ∑ j, (incidenceMatrix σ i j : ℤ) * v j = L * v i) :
    BinMajorant (binaryTorusDeterminant σ) (fun k => integerLineFrequency (binDir v) k = 0)
      {z | ∃ y ∈ {y | incidenceTorusAction σ y = y}, ∃ t, z = torusAffineLine (binDir v) y t}
      (Real.log θ / 2) :=
  bin_majorant_fibre _ _ _ _
    (isClosed_eq (bin_continuous_action σ) continuous_id).isCompact
    (fun y hy => bin_fibre_gap σ θ hP h4 L hL v hv hev y hy)

/-- The full torus majorant in the expanding case. -/
theorem bin_expanding_majorant (σ : Substitution (Fin 2)) (lam β : ℝ) (h : BinData σ lam β)
    (h3 : 3 ≤ |β|) :
    BinMajorant (binaryTorusDeterminant σ) (fun k => k = 0) Set.univ (Real.log lam / 2) := by
  apply bin_majorant_full
  have hexp : IsExpandingIntegerMatrix (binInt σ) := by
    intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two] at hz
    simp [Polynomial.IsRoot, Matrix.trace_fin_two, Matrix.det_fin_two] at hz
    simp only [binInt, Int.cast_natCast] at hz
    have ht : ((lam : ℂ) + β) = (incidenceMatrix σ 0 0 : ℂ) + incidenceMatrix σ 1 1 := by
      exact_mod_cast h.htr
    have hd : ((lam : ℂ) * β) = (incidenceMatrix σ 0 0 : ℂ) * incidenceMatrix σ 1 1 -
        incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0 := by exact_mod_cast h.hdet
    have hf : (z - lam) * (z - β) = 0 := by
      linear_combination hz - z * ht + hd
    rcases mul_eq_zero.mp hf with h1 | h1
    · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs]
      have := le_abs_self lam; linarith [h.h4]
    · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hg := binary_expanding_determinant_log_gap σ lam h.perron hexp
  have heq : (fun z : Fin 2 → FrequencyCircle =>
      (fourierMatrix σ (fun i => fourier 1 (z i))).det) = binaryTorusDeterminant σ :=
    funext (fun z => (binaryTorusDeterminant_apply σ z).symm)
  rwa [heq] at hg

/-- Paper: e:binary-proof. The integral Perron direction in the neutral and rank-one cases,
with the covering of orbit points by Perron circles over fixed points. -/
theorem bin_exists_perron_direction (σ : Substitution (Fin 2)) (lam β : ℝ) (h : BinData σ lam β)
    (hcase : β = 1 ∨ β = 0) :
    ∃ (L : ℤ) (v : Fin 2 → ℕ), (L : ℝ) = lam ∧ (∀ i, 0 < v i) ∧
      (∀ i, ∑ j, (incidenceMatrix σ i j : ℤ) * v j = L * v i) ∧
      ((v 0 : ℝ) = incidenceMatrix σ 0 1 ∧ (v 1 : ℝ) = lam - incidenceMatrix σ 0 0) ∧
      ∀ z, ∀ j, 1 ≤ j → (incidenceTorusAction σ)^[j] z ∈
        {z | ∃ y ∈ {y | incidenceTorusAction σ y = y}, ∃ t,
          z = torusAffineLine (binDir v) y t} := by
  obtain ⟨hla, hld⟩ := bin_perron_gt_diag σ lam h.perron h.hb h.hc
  obtain ⟨e, he, he01⟩ : ∃ e : ℤ, (e : ℝ) = β ∧ (e = 1 ∨ e = 0) := by
    rcases hcase with h1 | h1
    · exact ⟨1, by simp [h1], Or.inl rfl⟩
    · exact ⟨0, by simp [h1], Or.inr rfl⟩
  set a : ℤ := (incidenceMatrix σ 0 0 : ℤ) with ha
  set b : ℤ := (incidenceMatrix σ 0 1 : ℤ) with hb
  set c : ℤ := (incidenceMatrix σ 1 0 : ℤ) with hc
  set d : ℤ := (incidenceMatrix σ 1 1 : ℤ) with hd
  have hbpos : 0 < b := by simp only [hb]; exact_mod_cast h.hb
  have htr := h.htr
  have hdet := h.hdet
  have ea : (incidenceMatrix σ 0 0 : ℝ) = (a : ℝ) := by simp [ha]
  have eb : (incidenceMatrix σ 0 1 : ℝ) = (b : ℝ) := by simp [hb]
  have ec : (incidenceMatrix σ 1 0 : ℝ) = (c : ℝ) := by simp [hc]
  have ed : (incidenceMatrix σ 1 1 : ℝ) = (d : ℝ) := by simp [hd]
  rw [ea, ed] at htr
  rw [ea, eb, ec, ed] at hdet
  rw [ea] at hla
  let L : ℤ := a + d - e
  have hL : (L : ℝ) = lam := by simp only [L]; push_cast; rw [he]; linarith
  have hLa : a < L := by rw [← hL] at hla; exact_mod_cast hla
  have hq : L * e = a * d - b * c := by
    rw [← hL, ← he] at hdet; exact_mod_cast hdet
  let v : Fin 2 → ℕ := ![incidenceMatrix σ 0 1, (L - a).toNat]
  have hv0 : ((v 0 : ℕ) : ℤ) = b := by simp [v, hb]
  have hv1 : ((v 1 : ℕ) : ℤ) = L - a := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Int.toNat_of_nonneg (by omega)
  have hLe : L = a + d - e := rfl
  refine ⟨L, v, hL, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact h.hb
    · change 0 < v 1; omega
  · intro i
    rw [Fin.sum_univ_two, hv0, hv1]
    fin_cases i
    · change a * b + b * (L - a) = L * ((v 0 : ℕ) : ℤ)
      rw [hv0]; ring
    · change c * b + d * (L - a) = L * ((v 1 : ℕ) : ℤ)
      rw [hv1]
      have : L * e = L * (a + d - L) := by rw [hLe]; ring
      rw [this] at hq
      linear_combination hq
  · have : ((v 0 : ℕ) : ℝ) = ((v 0 : ℕ) : ℤ) := by push_cast; rfl
    rw [this, hv0, eb]
  · have : ((v 1 : ℕ) : ℝ) = ((v 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [this, hv1, ea]; push_cast; rw [hL]
  · -- the covering
    intro z j hj
    have hact : ∀ w : Fin 2 → FrequencyCircle, incidenceTorusAction σ w =
        ![a • w 0 + b • w 1, c • w 0 + d • w 1] := by
      intro w
      ext i
      fin_cases i <;>
        simp [incidenceTorusAction, Fin.sum_univ_two, ha, hb, hc, hd]
    have haff : ∀ (y : Fin 2 → FrequencyCircle) t, torusAffineLine (binDir v) y t =
        ![y 0 + b • t, y 1 + (L - a) • t] := by
      intro y t
      ext i
      fin_cases i
      · change y 0 + ((v 0 : ℕ) : ℤ) • t = y 0 + b • t
        rw [hv0]
      · change y 1 + ((v 1 : ℕ) : ℤ) • t = y 1 + (L - a) • t
        rw [hv1]
    rcases he01 with h1 | h0
    · -- neutral case: every point lies on a circle over a fixed point
      generalize (incidenceTorusAction σ)^[j] z = w
      subst h1
      let W : Matrix (Fin 2) (Fin 2) ℤ := !![b, b; L - a, 1 - a]
      have hLbig : L ≠ 1 := by
        have h4 := h.h4
        rw [← hL] at h4
        have : (4 : ℤ) < L := by exact_mod_cast h4
        omega
      have hW : W.det ≠ 0 := by
        have : W.det = b * (1 - L) := by simp [W, Matrix.det_fin_two]; ring
        rw [this]
        exact mul_ne_zero hbpos.ne' (by omega)
      obtain ⟨s, hs⟩ := surjective_integerTorusHom W hW w
      have hs0 := congrFun hs 0
      have hs1 := congrFun hs 1
      simp only [integerTorusHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_two, W,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        at hs0 hs1
      refine ⟨![b • s 1, (1 - a) • s 1], ?_, s 0, ?_⟩
      · change incidenceTorusAction σ _ = _
        rw [hact]
        ext i
        have hq' : b * c = (1 - a) * (1 - d) := by
          rw [hLe] at hq; linear_combination hq
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, smul_smul, ← add_smul]
          congr 1; ring
        · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, smul_smul, ← add_smul]
          congr 1; linear_combination hq'
      · rw [haff]
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          rw [← hs0, add_comm]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [← hs1, add_comm]
    · -- rank one: the image lies on the Perron circle through the origin
      subst h0
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply']
      generalize (incidenceTorusAction σ)^[j'] z = w
      let y' : FrequencyCircle := DivisibleBy.div (w 0) b
      have hy' : b • y' = w 0 := DivisibleBy.div_cancel (w 0) hbpos.ne'
      refine ⟨0, ?_, w 1 + a • y', ?_⟩
      · change incidenceTorusAction σ 0 = 0
        rw [hact]; ext i; fin_cases i <;> simp
      · rw [hact, haff]
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.zero_apply, zero_add]
          rw [smul_add, smul_smul, mul_comm b a, mul_smul, hy', add_comm]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
            zero_add]
          have hLd : L - a = d := by rw [hLe]; ring
          have hq' : d * a = c * b := by linear_combination -hq
          rw [hLd, smul_add, smul_smul, hq', mul_smul, hy', add_comm]

end GelfondSarnak.Spectral
