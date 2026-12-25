import GelfondSarnak.PisotNumeration.CNegSAlg

/-!
# Case (B) sampling: decoding the deep remainder

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), "the deep terminal reading".
At the depth `h = J_- W` the remainder `r_{−h}(v) ∈ ℤ[β]` has integer coordinates `c`
(`cnegSCoords`), and `P = v q_{−h}(1)` (`q_{−h}(1) = cnegUpV h`) satisfies `phys P = 0`,
`σ(P) = v σ(β)^h`. Hence `P − c` is bounded (`cnegS_coords_near`): `c` lies in the box of radius
`B₀ = cnegSB0` around the integer part `⌊P⌋` (the *frozen index*). The word `w` of `v` on
`[−h−W, −h)` gives `r_{−h}(v)` up to `β^{−W}` (`cnegS_word_value`), and a norm argument shows
that `c` is the only point of the box whose physical coordinate is that close
(`cnegS_decode_unique`). So `cnegSDec B₀ W ⌊P⌋ w = c` (`cnegS_decode_eq`): the deep remainder is
a function of the frozen index and of the word.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The vector `q₀` and the negative upper vectors -/

theorem cnegS_q0_eq : cnegQ0 β = physPoint β (-1) +
    (fun m => if m = calgIdx0 β then (1 : ℝ) else 0) := rfl

theorem cnegS_phys_e0 : phys β (fun m => if m = calgIdx0 β then (1 : ℝ) else 0) = 1 := by
  unfold phys
  rw [Finset.sum_eq_single (calgIdx0 β)]
  · simp [calgIdx0]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cnegS_conjF_e0 (σ : Emb β) :
    conjF β σ (fun m => if m = calgIdx0 β then (1 : ℝ) else 0) = 1 := by
  unfold conjF
  rw [Finset.sum_eq_single (calgIdx0 β)]
  · simp [calgIdx0]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cnegS_phys_q0 : phys β (cnegQ0 β) = 0 := by
  rw [cnegS_q0_eq, phys_add, phys_physPoint, cnegS_phys_e0]; ring

theorem cnegS_conjF_q0 (σ : Emb β) (hσ : σ ≠ realEmb β) : conjF β σ (cnegQ0 β) = 1 := by
  rw [cnegS_q0_eq, conjF_add, conjF_physPoint σ hσ, cnegS_conjF_e0, zero_add]

theorem cnegS_upV_succ (j : ℕ) : cnegUpV β (j + 1) = Amul (cnegUpV β j) := by
  unfold cnegUpV
  rw [← calgA_map_mulVec, Matrix.mulVec_mulVec, pow_succ',
    show ((calgA β * calgA β ^ j).map (fun z : ℤ => (z : ℝ))) =
      (calgA β).map (fun z : ℤ => (z : ℝ)) * (calgA β ^ j).map (fun z : ℤ => (z : ℝ)) from
    (Int.castRingHom ℝ).mapMatrix.map_mul _ _]

theorem cnegS_phys_upV (j : ℕ) : phys β (cnegUpV β j) = 0 := by
  induction j with
  | zero =>
    unfold cnegUpV
    rw [pow_zero, show ((1 : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ).map
      (fun z : ℤ => (z : ℝ))) = 1 from (Int.castRingHom ℝ).mapMatrix.map_one, Matrix.one_mulVec]
    exact cnegS_phys_q0
  | succ j ih => rw [cnegS_upV_succ, phys_Amul, ih, mul_zero]

theorem cnegS_conjF_upV (σ : Emb β) (hσ : σ ≠ realEmb β) (j : ℕ) :
    conjF β σ (cnegUpV β j) = σ (gen β) ^ j := by
  induction j with
  | zero =>
    unfold cnegUpV
    rw [pow_zero, show ((1 : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ).map
      (fun z : ℤ => (z : ℝ))) = 1 from (Int.castRingHom ℝ).mapMatrix.map_one, Matrix.one_mulVec,
      pow_zero]
    exact cnegS_conjF_q0 σ hσ
  | succ j ih => rw [cnegS_upV_succ, conjF_Amul, ih, pow_succ']

theorem cnegS_phys_smul (a : ℝ) (l : Fin (dimP β) → ℝ) :
    phys β (fun m => a * l m) = a * phys β l := by
  unfold phys; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring

theorem cnegS_conjF_smul (σ : Emb β) (a : ℝ) (l : Fin (dimP β) → ℝ) :
    conjF β σ (fun m => a * l m) = (a : ℂ) * conjF β σ l := by
  unfold conjF; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; ring

/-! ### Coordinates of the remainders -/

omit [Fact (IsIntegral ℤ β)] in
theorem cnegS_remE_mem_adjoin (v : ℤ) (j : ℕ) :
    ((cnegSRemE v j : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  have hb : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.subset_adjoin rfl
  unfold cnegSRemE
  push_cast
  rw [coe_gen]
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ v)
    (Subalgebra.pow_mem _ hb _)) (Subalgebra.sum_mem _ fun i _ => ?_)
  exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.pow_mem _ hb _)

/-- The integer coordinates of the remainder `r_{−j}(v) ∈ ℤ[β]`. -/
def cnegSCoords (v : ℤ) (j : ℕ) : Fin (dimP β) → ℤ :=
  (exists_int_coords (cnegS_remE_mem_adjoin (β := β) v j)).choose

theorem cnegS_ofCoords (v : ℤ) (j : ℕ) : ofCoords β (cnegSCoords v j) = cnegSRemE v j := by
  apply Subtype.val_injective
  show ((ofCoords β (cnegSCoords v j) : Fld β) : ℝ) = ((cnegSRemE v j : Fld β) : ℝ)
  rw [coe_ofCoords]
  exact (exists_int_coords (cnegS_remE_mem_adjoin (β := β) v j)).choose_spec.symm

theorem cnegS_phys_coords (hβ : 1 < β) {v : ℤ} (hv : 0 ≤ v) (j : ℕ) :
    phys β (fun k => (cnegSCoords (β := β) v j k : ℝ)) = ccharRemNeg β (v : ℝ) j := by
  rw [phys_intVec, ← coe_ofCoords, cnegS_ofCoords, cnegS_remE_coe hβ hv]

theorem cnegS_conjF_coords (σ : Emb β) (v : ℤ) (j : ℕ) :
    conjF β σ (fun k => (cnegSCoords (β := β) v j k : ℝ)) = σ (cnegSRemE v j) := by
  rw [conjF_intVec, cnegS_ofCoords]

/-! ### Coordinates from conjugates -/

variable (β) in
/-- `∑_j ∑_σ |σ(β_j^∨)|`: coordinates are bounded by this times the largest conjugate. -/
def cnegSDualM : ℝ := ∑ j : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β j)‖

theorem cnegS_dualM_nonneg : 0 ≤ cnegSDualM β := by unfold cnegSDualM; positivity

/-- A vector whose conjugates are bounded by `K` has coordinates at most `K · cnegSDualM`. -/
theorem cnegS_coord_le_of_conj {l : Fin (dimP β) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ σ : Emb β, ‖conjF β σ l‖ ≤ K) (j : Fin (dimP β)) : |l j| ≤ K * cnegSDualM β := by
  have h := coord_eq_sum_conjF l j
  have h1 : |l j| = ‖((l j : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∑ σ : Emb β, ‖conjF β σ l * σ (dualB β j)‖ ≤ ∑ σ : Emb β, K * ‖σ (dualB β j)‖ :=
    Finset.sum_le_sum fun σ _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hl σ) (norm_nonneg _)
  refine h2.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK
  unfold cnegSDualM
  exact Finset.single_le_sum (f := fun j => ∑ σ : Emb β, ‖σ (dualB β j)‖)
    (fun j _ => by positivity) (Finset.mem_univ j)

variable (β) in
/-- The conjugate bound `K₀ = 1 + ⌊β⌋/(1 − ρ)` of `P − c`. -/
def cnegSK0 : ℝ := 1 + ⌊β⌋₊ / (1 - csampRho β)

variable (β) in
/-- The radius `B₀ = K₀ · cnegSDualM + 1` of the decoding box around the frozen index. -/
def cnegSB0 : ℝ := cnegSK0 β * cnegSDualM β + 1

/-- Paper: c:arithmetic-sampling, case (B): `P = v q_{−j}(1)` and the coordinates `c` of
`r_{−j}(v)` differ by at most `K₀ · cnegSDualM`. -/
theorem cnegS_coords_near (hP : IsPisot β) (hd : 2 ≤ dimP β) {v : ℤ} (hv : 0 ≤ v) (j : ℕ)
    (m : Fin (dimP β)) :
    |(v : ℝ) * cnegUpV β j m - (cnegSCoords (β := β) v j m : ℝ)| ≤
      cnegSK0 β * cnegSDualM β := by
  have hβ : 1 < β := hP.2.1
  have hρ := csep_rho_lt_one hP hd
  have hC0 : 0 ≤ (⌊β⌋₊ : ℝ) / (1 - csampRho β) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  set l : Fin (dimP β) → ℝ := (fun m => (v : ℝ) * cnegUpV β j m) -
    (fun k => (cnegSCoords (β := β) v j k : ℝ)) with hl
  have hK : ∀ σ : Emb β, ‖conjF β σ l‖ ≤ cnegSK0 β := by
    intro σ
    rw [hl, conjF_sub, cnegS_conjF_smul, cnegS_conjF_coords]
    by_cases hσ : σ = realEmb β
    · subst hσ
      rw [conjF_realEmb, cnegS_phys_upV, Complex.ofReal_zero, mul_zero, zero_sub, norm_neg,
        realEmb_apply, Complex.norm_real, Real.norm_eq_abs, cnegS_remE_coe hβ hv]
      have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
      have hm := cqRem_mem hβ hx (-(j : ℤ))
      rw [cqRem_neg_eq hβ hx] at hm
      rw [abs_of_nonneg hm.1]
      unfold cnegSK0
      linarith [hm.2]
    · have hs := norm_emb_gen_lt_one hP σ hσ
      rw [cnegS_conjF_upV σ hσ, norm_sub_rev]
      have h1 := cnegS_remE_conj hβ hv σ hs j
      have h2 : (⌊β⌋₊ : ℝ) / (1 - ‖σ (gen β)‖) ≤ ⌊β⌋₊ / (1 - csampRho β) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
          (by linarith [csep_le_rho hσ])
      have h3 : ((v : ℝ) : ℂ) = (v : ℂ) := by push_cast; rfl
      rw [h3]
      unfold cnegSK0
      linarith
  have := cnegS_coord_le_of_conj (by unfold cnegSK0; linarith) hK m
  simpa [hl] using this

/-- The coordinates of `r_{−j}(v)` lie in the box of radius `B₀` around the frozen index
`⌊v q_{−j}(1)⌋`. -/
theorem cnegS_coords_box (hP : IsPisot β) (hd : 2 ≤ dimP β) {v : ℤ} (hv : 0 ≤ v) (j : ℕ)
    (m : Fin (dimP β)) :
    |((cnegSCoords (β := β) v j m - ⌊(v : ℝ) * cnegUpV β j m⌋ : ℤ) : ℝ)| ≤ cnegSB0 β := by
  have h := cnegS_coords_near hP hd hv j m
  have h1 := Int.floor_le ((v : ℝ) * cnegUpV β j m)
  have h2 := Int.lt_floor_add_one ((v : ℝ) * cnegUpV β j m)
  push_cast
  unfold cnegSB0
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-! ### The word value -/

omit [Fact (IsIntegral ℤ β)] in
theorem cnegS_hornerR_clocWord (x : ℝ) (h : ℕ) : ∀ n : ℕ,
    hornerR β (clocWord β x h n) = ∑ j ∈ range n, (digitAt β x (h - 1 - j) : ℝ) * β ^ (n - 1 - j)
  | 0 => by simp [clocWord]
  | n + 1 => by
    have e : clocWord β x h (n + 1) = clocWord β x h n ++ [digitAt β x (h - 1 - n)] := by
      unfold clocWord; rw [List.range_succ, List.map_append]; rfl
    rw [e, hornerR_append, cnegS_hornerR_clocWord x h n, Finset.sum_range_succ, Finset.mul_sum,
      show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]
    ring

/-- The word of `v` on `[−(J+1)W, −JW)` gives `r_{−JW}(v)` up to `β^{−W}`:
`0 ≤ r_{−JW}(v) − hornerR(w)/β^W < β^{−W}`. -/
theorem cnegS_word_value (hβ : 1 < β) {v : ℝ} (hv : 0 ≤ v) (J W : ℕ) :
    0 ≤ ccharRemNeg β v (J * W) - hornerR β (cnegNegWord β v J W) / β ^ W ∧
      ccharRemNeg β v (J * W) - hornerR β (cnegNegWord β v J W) / β ^ W < 1 / β ^ W := by
  have hb : 0 < β := by linarith
  have hW : (0 : ℝ) < β ^ W := pow_pos hb _
  set x := v * β ^ ((J + 1) * W) with hxdef
  have hx : 0 ≤ x := mul_nonneg hv (pow_nonneg hb.le _)
  have hval := cq_value hβ hx 0 W
  simp only [zero_add, zpow_natCast, zpow_zero, mul_one] at hval
  have e1 : cqRem β x (W : ℤ) = ccharRemNeg β v (J * W) := by
    have := cnegS_cqRem_shift hβ hv ((J + 1) * W) (-((J * W : ℕ) : ℤ))
    rw [show -((J * W : ℕ) : ℤ) + (((J + 1) * W : ℕ) : ℤ) = (W : ℤ) by push_cast; ring,
      cqRem_neg_eq hβ hv] at this
    exact this
  have e0 : cqRem β x 0 = ccharRemNeg β v ((J + 1) * W) := by
    have := cnegS_cqRem_shift hβ hv ((J + 1) * W) (-(((J + 1) * W : ℕ) : ℤ))
    rw [neg_add_cancel, cqRem_neg_eq hβ hv] at this
    exact this
  have hsum : hornerR β (cnegNegWord β v J W) = ∑ i ∈ range W, (cqDig β x i : ℝ) * β ^ i := by
    unfold cnegNegWord
    rw [← hxdef, cnegS_hornerR_clocWord]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show W - 1 - (W - 1 - i) = i by omega, cqDig_eq_digitAt hβ hx]
  rw [e1, e0, ← hsum] at hval
  have hm := cqRem_mem hβ hv (-(((J + 1) * W : ℕ) : ℤ))
  rw [cqRem_neg_eq hβ hv] at hm
  have key : ccharRemNeg β v (J * W) - hornerR β (cnegNegWord β v J W) / β ^ W =
      ccharRemNeg β v ((J + 1) * W) / β ^ W := by
    field_simp
    linarith
  rw [key]
  exact ⟨div_nonneg hm.1 hW.le, div_lt_div_of_pos_right hm.2 hW⟩

/-! ### Uniqueness and the decoder -/

variable (β) in
/-- `∑_σ ∑_k |σ(β)|^k`: the conjugates of an integer vector of sup norm `≤ B` are at most
`B` times this. -/
def cnegSPowM : ℝ := ∑ σ : Emb β, ∑ k : Fin (dimP β), ‖σ (gen β)‖ ^ (k : ℕ)

theorem cnegS_conj_intVec_le (σ : Emb β) (c : Fin (dimP β) → ℤ) {B : ℝ}
    (hc : ∀ m, |(c m : ℝ)| ≤ B) : ‖σ (ofCoords β c)‖ ≤ B * cnegSPowM β := by
  rw [← conjF_intVec]
  unfold conjF
  refine (norm_sum_le _ _).trans ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc (calgIdx0 β))
  have h1 : ∑ k, ‖((c k : ℝ) : ℂ) * σ (gen β) ^ (k : ℕ)‖ ≤
      ∑ k : Fin (dimP β), B * ‖σ (gen β)‖ ^ (k : ℕ) :=
    Finset.sum_le_sum fun k _ => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc k) (by positivity)
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hB
  unfold cnegSPowM
  exact Finset.single_le_sum (f := fun σ : Emb β => ∑ k : Fin (dimP β), ‖σ (gen β)‖ ^ (k : ℕ))
    (fun σ _ => by positivity) (Finset.mem_univ σ)

/-- Paper: c:arithmetic-sampling, case (B), the norm argument: a nonzero integer vector of
sup norm `≤ B` has `|phys| · (B · cnegSPowM)^{d−1} ≥ 1`. -/
theorem cnegS_phys_lower (c : Fin (dimP β) → ℤ) (hc0 : c ≠ 0) {B : ℝ}
    (hc : ∀ m, |(c m : ℝ)| ≤ B) :
    1 ≤ |phys β (fun k => (c k : ℝ))| * (B * cnegSPowM β) ^ (dimP β - 1) := by
  have hx0 : ofCoords β c ≠ 0 := by
    intro h
    apply hc0
    exact int_coords_eq_zero (β := β) c (by
      have := congrArg (fun x : Fld β => (x : ℝ)) h
      simpa [coe_ofCoords] using this)
  have hint : IsIntegral ℤ (ofCoords β c) := by
    unfold ofCoords
    refine IsIntegral.sum _ fun k _ => IsIntegral.mul ?_ (IsIntegral.pow isIntegral_gen _)
    exact calg_isIntegral_intCast (c k)
  have h := calg_norm_lower hint hx0 (realEmb β) (fun τ => cnegS_conj_intVec_le τ c hc)
  rwa [realEmb_apply, Complex.norm_real, Real.norm_eq_abs, coe_ofCoords, ← phys_intVec] at h

/-- Two integer vectors in a box of radius `B` around `I` whose physical coordinates are within
`β^{−W}` of the same value coincide, once `2 (2B · cnegSPowM)^{d−1} < β^W`. -/
theorem cnegS_decode_unique {B : ℝ} {W : ℕ} (hβ : 1 < β)
    (hW : 2 * (2 * B * cnegSPowM β) ^ (dimP β - 1) < β ^ W) (I c c' : Fin (dimP β) → ℤ)
    (hc : ∀ m, |((c m - I m : ℤ) : ℝ)| ≤ B) (hc' : ∀ m, |((c' m - I m : ℤ) : ℝ)| ≤ B) {a : ℝ}
    (ha : |phys β (fun k => (c k : ℝ)) - a| < 1 / β ^ W)
    (ha' : |phys β (fun k => (c' k : ℝ)) - a| < 1 / β ^ W) : c = c' := by
  by_contra hne
  have hb : 0 < β := by linarith
  have hW0 : (0 : ℝ) < β ^ W := pow_pos hb _
  have hd0 : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have hbox : ∀ m, |((c - c') m : ℝ)| ≤ 2 * B := by
    intro m
    have h1 := hc m; have h2 := hc' m
    rw [Pi.sub_apply]
    push_cast at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hlow := cnegS_phys_lower (c - c') hd0 hbox
  have hphys : phys β (fun k => ((c - c') k : ℝ)) =
      phys β (fun k => (c k : ℝ)) - phys β (fun k => (c' k : ℝ)) := by
    rw [phys_intVec, phys_intVec, phys_intVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.sub_apply]; push_cast; ring
  have hsmall : |phys β (fun k => ((c - c') k : ℝ))| < 2 / β ^ W := by
    rw [hphys]
    have := abs_sub_le (phys β (fun k => (c k : ℝ))) a (phys β (fun k => (c' k : ℝ)))
    rw [abs_sub_comm a] at this
    have e : (2 : ℝ) / β ^ W = 1 / β ^ W + 1 / β ^ W := by ring
    linarith
  have hU : 0 ≤ (2 * B * cnegSPowM β) ^ (dimP β - 1) := by
    have hB : 0 ≤ B := by have := hc (calgIdx0 β); exact (abs_nonneg _).trans this
    have : 0 ≤ cnegSPowM β := by unfold cnegSPowM; positivity
    positivity
  have h3 : |phys β (fun k => ((c - c') k : ℝ))| * (2 * B * cnegSPowM β) ^ (dimP β - 1) ≤
      2 / β ^ W * (2 * B * cnegSPowM β) ^ (dimP β - 1) :=
    mul_le_mul_of_nonneg_right hsmall.le hU
  have h4 : 2 / β ^ W * (2 * B * cnegSPowM β) ^ (dimP β - 1) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hW0]; linarith
  linarith

open Classical in
/-- Paper: c:arithmetic-sampling, case (B): the decoder. Given the frozen index `I` and the
word `w` of `[−(J+1)W, −JW)`, the integer vector of the box of radius `B` around `I` whose
physical coordinate is within `β^{−W}` of `hornerR(w)/β^W` (or `I` if there is none). -/
def cnegSDec (β : ℝ) [Fact (IsIntegral ℤ β)] (B : ℝ) (W : ℕ) (I : Fin (dimP β) → ℤ)
    (w : List ℕ) : Fin (dimP β) → ℤ :=
  if h : ∃ c : Fin (dimP β) → ℤ, (∀ m, |((c m - I m : ℤ) : ℝ)| ≤ B) ∧
      |phys β (fun k => (c k : ℝ)) - hornerR β w / β ^ W| < 1 / β ^ W then h.choose else I

theorem cnegS_dec_eq {B : ℝ} {W : ℕ} (hβ : 1 < β)
    (hW : 2 * (2 * B * cnegSPowM β) ^ (dimP β - 1) < β ^ W) (I c : Fin (dimP β) → ℤ)
    (w : List ℕ) (hc : ∀ m, |((c m - I m : ℤ) : ℝ)| ≤ B)
    (ha : |phys β (fun k => (c k : ℝ)) - hornerR β w / β ^ W| < 1 / β ^ W) :
    cnegSDec β B W I w = c := by
  have hex : ∃ c : Fin (dimP β) → ℤ, (∀ m, |((c m - I m : ℤ) : ℝ)| ≤ B) ∧
      |phys β (fun k => (c k : ℝ)) - hornerR β w / β ^ W| < 1 / β ^ W := ⟨c, hc, ha⟩
  unfold cnegSDec
  rw [dite_cond_eq_true (eq_true hex)]
  exact cnegS_decode_unique hβ hW I _ c hex.choose_spec.1 hc hex.choose_spec.2 ha

/-- Paper: c:arithmetic-sampling, case (B), the deep terminal reading: the decoder applied to
the frozen index `⌊v q_{−JW}(1)⌋` and the word of `v` on `[−(J+1)W, −JW)` returns the coordinates
of `r_{−JW}(v)`; in particular its physical coordinate is `r_{−JW}(v)`. -/
theorem cnegS_decode_eq (hP : IsPisot β) (hd : 2 ≤ dimP β) {v : ℤ} (hv : 0 ≤ v) (J W : ℕ)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ W) :
    cnegSDec β (cnegSB0 β) W (fun m => ⌊(v : ℝ) * cnegUpV β (J * W) m⌋)
        (cnegNegWord β (v : ℝ) J W) = cnegSCoords v (J * W) := by
  have hβ : 1 < β := hP.2.1
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  refine cnegS_dec_eq hβ hW _ _ _ (fun m => cnegS_coords_box hP hd hv (J * W) m) ?_
  rw [cnegS_phys_coords hβ hv]
  obtain ⟨h1, h2⟩ := cnegS_word_value hβ hx J W
  rw [abs_of_nonneg h1]
  exact h2

theorem cnegS_phys_decode (hP : IsPisot β) (hd : 2 ≤ dimP β) {v : ℤ} (hv : 0 ≤ v) (J W : ℕ)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ W) :
    phys β (fun k => (cnegSDec β (cnegSB0 β) W (fun m => ⌊(v : ℝ) * cnegUpV β (J * W) m⌋)
        (cnegNegWord β (v : ℝ) J W) k : ℝ)) = ccharRemNeg β (v : ℝ) (J * W) := by
  rw [cnegS_decode_eq hP hd hv J W hW, cnegS_phys_coords hP.2.1 hv]

end GelfondSarnak.PisotNumeration
