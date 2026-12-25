import GelfondSarnak.Morphic.ReturnPisotCase
import GelfondSarnak.Morphic.ReturnSpaceStable
import GelfondSarnak.Morphic.TileFrequenciesProof
import GelfondSarnak.MorphicInputs.PerronFrobenius

/-!
# The simple Perron root of the return-length recurrence

Paper, subsection d:returns: "On `𝓡*` consider `Uφ(V) = φ(VM)` and the cyclic space generated
by `u|_𝓡`. Its minimal polynomial, the return-length recurrence, is rational and divides
`det(XI − M)`. It contains the simple Perron root `Λ`, since some return has `Vr > 0`."
With d:dominant-component: "Its Perron value `Λ` is strictly larger than the Perron values of all
recurrent strict descendants."

The return rows count letters reachable from `a₀`; on these letters the incidence matrix is block
triangular (active block, strict descendants), and all other rows may be set to zero
(`rowRestrict`). The active block is positive (`OccurrenceClosed`), so Perron's theorem applies
(`MorphicInputs.PerronPositive`); the strict descendants grow more slowly than `Λ^m`
(`DominantDescendantGrowth`, d:dominant-component in growth form, proved in
`DominantGrowth.lean` as `dominantDescendantGrowth_of`).

* `returnPerronSimple_of : PerronPositive → DominantDescendantGrowth → ReturnPerronSimple`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Polynomial
open scoped Matrix

/-! ### Rows outside a successor-closed set -/

section Restrict

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The matrix with the rows outside `T` set to zero. -/
def rowRestrict (T : ι → Prop) [DecidablePred T] (N : Matrix ι ι R) : Matrix ι ι R :=
  fun i j => if T i then N i j else 0

theorem rowRestrict_map {S : Type*} [CommRing S] (T : ι → Prop) [DecidablePred T]
    (N : Matrix ι ι R) (f : R →+* S) : (rowRestrict T N).map f = rowRestrict T (N.map f) := by
  ext i j
  simp only [rowRestrict, Matrix.map_apply]
  split_ifs <;> simp

theorem pow_mulVec_rowRestrict {T : ι → Prop} [DecidablePred T] {N : Matrix ι ι R}
    (hT : ∀ i j, T i → N i j ≠ 0 → T j) (k : ℕ) (w : ι → R) {t : ι} (ht : T t) :
    ((N ^ k) *ᵥ w) t = ((rowRestrict T N ^ k) *ᵥ w) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : (N *ᵥ (N ^ k *ᵥ w)) t = ∑ j, N t j * (N ^ k *ᵥ w) j := rfl
    have h2 : (rowRestrict T N *ᵥ (rowRestrict T N ^ k *ᵥ w)) t =
        ∑ j, rowRestrict T N t j * (rowRestrict T N ^ k *ᵥ w) j := rfl
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rowRestrict, if_pos ht]
    by_cases hj : N t j = 0
    · rw [hj, zero_mul, zero_mul]
    · rw [ih (hT t j ht hj)]

theorem aeval_mulVec_rowRestrict {T : ι → Prop} [DecidablePred T] {N : Matrix ι ι R}
    (hT : ∀ i j, T i → N i j ≠ 0 → T j) (p : R[X]) (w : ι → R) {t : ι} (ht : T t) :
    (aeval N p *ᵥ w) t = (aeval (rowRestrict T N) p *ᵥ w) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, Pi.add_apply, hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, Pi.smul_apply]
    rw [pow_mulVec_rowRestrict hT k w ht]

theorem dotProduct_aeval_rowRestrict {T : ι → Prop} [DecidablePred T] {N : Matrix ι ι R}
    (hT : ∀ i j, T i → N i j ≠ 0 → T j) {V : ι → R} (hV : ∀ i, ¬ T i → V i = 0) (p : R[X])
    (w : ι → R) : V ⬝ᵥ (aeval N p *ᵥ w) = V ⬝ᵥ (aeval (rowRestrict T N) p *ᵥ w) := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : T i
  · rw [aeval_mulVec_rowRestrict hT p w hi]
  · rw [hV i hi, zero_mul, zero_mul]

end Restrict

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-! ### Letters reachable from `a₀` -/

theorem reaches_of_incidence_ne_zero {i j : D.Letter} (h : D.incidence i j ≠ 0) :
    D.Reaches i j := by
  refine D.reaches_of_mem_subst ?_
  by_contra hj
  exact h (by simp [incidence, List.count_eq_zero_of_not_mem hj])

theorem reach_closed (a₀ : D.Letter) {R : Type*} [CommRing R] (f : ℤ →+* R) :
    ∀ i j, D.Reaches a₀ i → D.incidence.map f i j ≠ 0 → D.Reaches a₀ j := by
  intro i j hi hij
  have h : D.incidence i j ≠ 0 := by
    intro h0
    exact hij (by simp [Matrix.map_apply, h0])
  exact D.reaches_trans hi (D.reaches_of_incidence_ne_zero h)

theorem eq_or_reaches_of_mem_letterIter {n : ℕ} {a c : D.Letter} (h : c ∈ D.letterIter n a) :
    c = a ∨ D.Reaches a c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl (D.mem_letterIter_zero.mp h)
  · exact Or.inr ⟨n, hn, h⟩

theorem reaches_of_mem_legal {a₀ : D.Letter} {w : List D.Letter} (hw : D.Legal a₀ w)
    {c : D.Letter} (hc : c ∈ w) : D.Reaches a₀ c := by
  obtain ⟨n, a, ha, hinf⟩ := hw
  rcases D.eq_or_reaches_of_mem_letterIter (hinf.subset hc) with rfl | h
  · exact ha.1
  · exact D.reaches_trans ha.1 h

/-- Return rows (and the return space) live on the letters reachable from `a₀`. -/
theorem returnSpace_support {a₀ : D.Letter} {V : D.Letter → ℚ} (hV : V ∈ D.returnSpace a₀)
    (i : D.Letter) (hi : ¬ D.Reaches a₀ i) : V i = 0 := by
  induction hV using Submodule.span_induction with
  | mem V hV =>
    obtain ⟨c, v, _, hleg, rfl⟩ := hV
    simp only [wordRow, Nat.cast_eq_zero, List.count_eq_zero]
    intro hmem
    have hmem' : i ∈ c :: v ++ [c] := by
      rw [List.cons_append]
      exact List.mem_cons.mpr ((List.mem_cons.mp hmem).imp id fun h => List.mem_append_left _ h)
    exact hi (D.reaches_of_mem_legal hleg hmem')
  | zero => rfl
  | add V W _ _ hV hW => simp [hV, hW]
  | smul a V _ hV => simp [hV]

open Classical in
/-- The incidence matrix over `ℚ` with the rows of letters not reachable from `a₀` set to zero. -/
def incReachQ (a₀ : D.Letter) : Matrix D.Letter D.Letter ℚ :=
  rowRestrict (D.Reaches a₀) D.incidenceQ

/-- `det(XI − M_T)` for the letters `T` reachable from `a₀` (other rows zero) annihilates the
return-length sequences ("is rational and divides `det(XI − M)`" on the relevant letters). -/
theorem returnAnnihilates_charpoly (a₀ : D.Letter) :
    D.ReturnAnnihilates a₀ (D.incReachQ a₀).charpoly := by
  classical
  intro V hV j
  have hT := D.reach_closed a₀ (Int.castRingHom ℚ)
  have e : D.incidenceQ ^ j * aeval D.incidenceQ (D.incReachQ a₀).charpoly =
      aeval D.incidenceQ (X ^ j * (D.incReachQ a₀).charpoly) := by
    rw [map_mul, map_pow, aeval_X]
  rw [e]
  have := dotProduct_aeval_rowRestrict (N := D.incidenceQ) (T := D.Reaches a₀)
    (fun i j hi hij => hT i j hi hij) (D.returnSpace_support hV)
    (X ^ j * (D.incReachQ a₀).charpoly) D.lenColQ
  rw [this]
  have h0 : aeval (rowRestrict (D.Reaches a₀) D.incidenceQ)
      (X ^ j * (D.incReachQ a₀).charpoly) = 0 := by
    rw [map_mul, incReachQ, Matrix.aeval_self_charpoly, mul_zero]
  rw [h0, Matrix.zero_mulVec, dotProduct_zero]


/-! ### The real incidence matrix on the letters reachable from `a₀` -/

/-- The incidence matrix over `ℝ`. -/
def incR : Matrix D.Letter D.Letter ℝ := D.incidence.map (Int.cast : ℤ → ℝ)

/-- The output-length column `u` over `ℝ`. -/
def lenR : D.Letter → ℝ := fun b => (D.tileLen 0 b : ℝ)

open Classical in
/-- The real incidence matrix with the rows of letters not reachable from `a₀` set to zero. -/
def incReachR (a₀ : D.Letter) : Matrix D.Letter D.Letter ℝ :=
  rowRestrict (D.Reaches a₀) D.incR

open Classical in
/-- Block index: `0` on the active letters, `1` on the strict descendants, `2` elsewhere. -/
def blk (a₀ : D.Letter) (c : D.Letter) : ℕ :=
  if D.Active a₀ c then 0 else if D.Reaches a₀ c then 1 else 2

theorem incR_nonneg (i j : D.Letter) : 0 ≤ D.incR i j := by
  simp only [incR, incidence, Matrix.map_apply, Int.cast_natCast]
  positivity

theorem incReachR_nonneg (a₀ i j : D.Letter) : 0 ≤ D.incReachR a₀ i j := by
  unfold incReachR rowRestrict
  split_ifs
  · exact D.incR_nonneg i j
  · exact le_rfl

theorem incReachR_ne_zero {a₀ i j : D.Letter} (h : D.incReachR a₀ i j ≠ 0) :
    D.Reaches a₀ i ∧ D.Reaches i j := by
  unfold incReachR rowRestrict at h
  split_ifs at h with hi
  · refine ⟨hi, D.reaches_of_incidence_ne_zero fun h0 => h ?_⟩
    simp [incR, h0]
  · exact absurd rfl h

theorem incReachR_of_reaches {a₀ i : D.Letter} (hi : D.Reaches a₀ i) (j : D.Letter) :
    D.incReachR a₀ i j = D.incR i j := by
  unfold incReachR rowRestrict
  rw [if_pos hi]

theorem blk_eq_zero_iff {a₀ c : D.Letter} : D.blk a₀ c = 0 ↔ D.Active a₀ c := by
  unfold blk
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

theorem blk_eq_one_iff {a₀ c : D.Letter} :
    D.blk a₀ c = 1 ↔ D.Reaches a₀ c ∧ ¬ D.Reaches c a₀ := by
  unfold blk
  split_ifs with h1 h2
  · simp only [zero_ne_one, false_iff, not_and, not_not]
    exact fun _ => h1.2
  · simp only [true_iff]
    exact ⟨h2, fun h => h1 ⟨h2, h⟩⟩
  · simp only [OfNat.ofNat_ne_one, false_iff, not_and, not_not]
    exact fun h => absurd h h2

theorem blk_eq_two_iff {a₀ c : D.Letter} : D.blk a₀ c = 2 ↔ ¬ D.Reaches a₀ c := by
  unfold blk
  split_ifs with h1 h2
  · simp only [OfNat.zero_ne_ofNat, false_iff, not_not]
    exact h1.1
  · simp only [OfNat.one_ne_ofNat, false_iff, not_not]
    exact h2
  · simp only [true_iff]
    exact h2

theorem blk_le_two (a₀ c : D.Letter) : D.blk a₀ c ≤ 2 := by
  unfold blk
  split_ifs <;> omega

theorem blk_one_succ {a₀ i j : D.Letter} (hi : D.blk a₀ i = 1) (h : D.incReachR a₀ i j ≠ 0) :
    D.blk a₀ j = 1 := by
  obtain ⟨hai, hij⟩ := D.incReachR_ne_zero h
  obtain ⟨-, hia⟩ := D.blk_eq_one_iff.mp hi
  exact D.blk_eq_one_iff.mpr ⟨D.reaches_trans hai hij, fun hja => hia (D.reaches_trans hij hja)⟩

theorem incReachR_blk_two {a₀ i : D.Letter} (hi : D.blk a₀ i = 2) (j : D.Letter) :
    D.incReachR a₀ i j = 0 := by
  unfold incReachR rowRestrict
  rw [if_neg (D.blk_eq_two_iff.mp hi)]

theorem blk_ne_two_of_ne_zero {a₀ i j : D.Letter} (h : D.incReachR a₀ i j ≠ 0) :
    D.blk a₀ j ≠ 2 := by
  obtain ⟨hai, hij⟩ := D.incReachR_ne_zero h
  exact fun h2 => D.blk_eq_two_iff.mp h2 (D.reaches_trans hai hij)

/-- The matrix is block triangular: active letters, then strict descendants, then the rest. -/
theorem blockTriangular_incReachR (a₀ : D.Letter) :
    (D.incReachR a₀).BlockTriangular (D.blk a₀) := by
  intro i j hij
  by_contra hne
  obtain ⟨hai, hrij⟩ := D.incReachR_ne_zero hne
  have hi2 : D.blk a₀ i ≠ 2 := fun h => D.blk_eq_two_iff.mp h hai
  have hile := D.blk_le_two a₀ i
  have hj0 : D.blk a₀ j = 0 := by omega
  have hi1 : D.blk a₀ i = 1 := by omega
  exact (D.blk_eq_one_iff.mp hi1).2 (D.reaches_trans hrij (D.blk_eq_zero_iff.mp hj0).2)

theorem one_le_incReachR_active (hocc : D.OccurrenceClosed) {a₀ i j : D.Letter}
    (hi : D.Active a₀ i) (hj : D.Active a₀ j) : 1 ≤ D.incReachR a₀ i j := by
  rw [D.incReachR_of_reaches hi.1]
  have hmem : j ∈ D.subst i := D.active_mem_subst hocc hj hi
  simp only [incR, incidence, Matrix.map_apply, Int.cast_natCast, Nat.one_le_cast]
  exact List.count_pos_iff.mpr hmem

theorem pow_incReachR_nonneg (a₀ : D.Letter) (m : ℕ) (i j : D.Letter) :
    0 ≤ (D.incReachR a₀ ^ m) i j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (D.incReachR_nonneg a₀ k j)

theorem lenR_one_le (hne : D.Nonerasing) (b : D.Letter) : 1 ≤ D.lenR b := by
  have h := List.length_pos_of_ne_nil (D.tile_ne_nil hne 0 b)
  simp only [lenR, tileLen, Int.cast_natCast, Nat.one_le_cast]
  exact h

theorem pow_mulVec_lenR (a₀ : D.Letter) (m : ℕ) {e : D.Letter} (he : D.Reaches a₀ e) :
    ((D.incReachR a₀ ^ m) *ᵥ D.lenR) e = (D.tileLen m e : ℝ) := by
  classical
  have hT := D.reach_closed a₀ (Int.castRingHom ℝ)
  have h1 := pow_mulVec_rowRestrict (N := D.incR) (T := D.Reaches a₀)
    (fun i j hi hij => hT i j hi hij) m D.lenR he
  have h1' : ((D.incReachR a₀ ^ m) *ᵥ D.lenR) e = ((D.incR ^ m) *ᵥ D.lenR) e := by
    rw [h1]
    rfl
  rw [h1', D.tileLen_eq_pow_mulVec m]
  have h := RingHom.map_mulVec (Int.castRingHom ℝ) (D.incidence ^ m) (D.tileLen 0) e
  have hp : (D.incidence ^ m).map (Int.castRingHom ℝ) = D.incR ^ m := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    rfl
  rw [hp] at h
  simp only [eq_intCast] at h
  rw [h]
  rfl

/-- Strict descendants growing more slowly than `Λ^m` carry no eigenvector for `Λ`. -/
theorem eq_zero_of_blockOne_eigen (hne : D.Nonerasing) (a₀ : D.Letter) {Λ : ℝ} (hΛ : 0 < Λ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0))
    {w : D.Letter → ℝ} (hw : ∀ j, D.blk a₀ j ≠ 1 → w j = 0)
    (heig : ∀ e, D.blk a₀ e = 1 → (D.incReachR a₀ *ᵥ w) e = Λ * w e) : w = 0 := by
  have hpow : ∀ m, ∀ e, D.blk a₀ e = 1 → ((D.incReachR a₀ ^ m) *ᵥ w) e = Λ ^ m * w e := by
    intro m
    induction m with
    | zero => intro e _; simp
    | succ m ih =>
      intro e he
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have h1 : (D.incReachR a₀ *ᵥ ((D.incReachR a₀ ^ m) *ᵥ w)) e =
          ∑ j, D.incReachR a₀ e j * ((D.incReachR a₀ ^ m) *ᵥ w) j := rfl
      have h2 : (D.incReachR a₀ *ᵥ w) e = ∑ j, D.incReachR a₀ e j * w j := rfl
      have h3 : ∑ j, D.incReachR a₀ e j * ((D.incReachR a₀ ^ m) *ᵥ w) j =
          Λ ^ m * ∑ j, D.incReachR a₀ e j * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : D.incReachR a₀ e j = 0
        · simp [hj]
        · rw [ih j (D.blk_one_succ he hj)]
          ring
      rw [h1, h3, ← h2, heig e he, pow_succ]
      ring
  funext e
  by_cases he : D.blk a₀ e = 1
  swap
  · exact hw e he
  set K := ∑ j, |w j| with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => abs_nonneg (w j)
  have hK : ∀ j, |w j| ≤ K * D.lenR j := fun j =>
    (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ j)).trans
      (le_mul_of_one_le_right hK0 (D.lenR_one_le hne j))
  have hreach : D.Reaches a₀ e := (D.blk_eq_one_iff.mp he).1
  have hbound : ∀ m, Λ ^ m * |w e| ≤ K * (D.tileLen m e : ℝ) := by
    intro m
    rw [← abs_of_pos (pow_pos hΛ m), ← abs_mul, ← hpow m e he, ← D.pow_mulVec_lenR a₀ m hreach]
    calc |((D.incReachR a₀ ^ m) *ᵥ w) e| = |∑ j, (D.incReachR a₀ ^ m) e j * w j| := rfl
      _ ≤ ∑ j, |(D.incReachR a₀ ^ m) e j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (D.incReachR a₀ ^ m) e j * (K * D.lenR j) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (D.pow_incReachR_nonneg a₀ m e j)]
          exact mul_le_mul_of_nonneg_left (hK j) (D.pow_incReachR_nonneg a₀ m e j)
      _ = K * ((D.incReachR a₀ ^ m) *ᵥ D.lenR) e := by
          rw [show ((D.incReachR a₀ ^ m) *ᵥ D.lenR) e =
            ∑ j, (D.incReachR a₀ ^ m) e j * D.lenR j from rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hlim := (hgrow e he).const_mul K
  rw [mul_zero] at hlim
  have habs : |w e| ≤ 0 := ge_of_tendsto' hlim fun m => by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hΛ m)]
    linarith [hbound m]
  exact abs_nonpos_iff.mp habs


/-! ### Blocks and letter vectors -/

/-- Extension by zero of a vector on block `k`. -/
def blkExt (a₀ : D.Letter) (k : ℕ) (x : {c // D.blk a₀ c = k} → ℝ) : D.Letter → ℝ :=
  fun c => if h : D.blk a₀ c = k then x ⟨c, h⟩ else 0

theorem blkExt_of {a₀ : D.Letter} {k : ℕ} (x : {c // D.blk a₀ c = k} → ℝ) {c : D.Letter}
    (h : D.blk a₀ c = k) : D.blkExt a₀ k x c = x ⟨c, h⟩ := dif_pos h

theorem blkExt_off {a₀ : D.Letter} {k : ℕ} (x : {c // D.blk a₀ c = k} → ℝ) {c : D.Letter}
    (h : D.blk a₀ c ≠ k) : D.blkExt a₀ k x c = 0 := dif_neg h

theorem sum_eq_sum_blk {a₀ : D.Letter} {k : ℕ} (f : D.Letter → ℝ)
    (hf : ∀ c, D.blk a₀ c ≠ k → f c = 0) :
    ∑ c, f c = ∑ c : {c // D.blk a₀ c = k}, f c := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun c => D.blk a₀ c = k)
    (fun c _ hc => by by_contra h; exact hc (hf c h))]
  exact Finset.sum_subtype _ (fun c => by simp) f

theorem mulVec_blkExt (a₀ : D.Letter) (k : ℕ) (x : {c // D.blk a₀ c = k} → ℝ)
    (c : {c // D.blk a₀ c = k}) :
    (D.incReachR a₀ *ᵥ D.blkExt a₀ k x) c =
      ((D.incReachR a₀).toSquareBlock (D.blk a₀) k *ᵥ x) c := by
  show ∑ j, D.incReachR a₀ c j * D.blkExt a₀ k x j = ∑ j, _ * x j
  rw [D.sum_eq_sum_blk (k := k) _ fun j hj => by rw [D.blkExt_off x hj, mul_zero]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.blkExt_of x j.2, Matrix.toSquareBlock_def]
  rfl

theorem blkExt_vecMul (a₀ : D.Letter) (k : ℕ) (x : {c // D.blk a₀ c = k} → ℝ)
    (c : {c // D.blk a₀ c = k}) :
    (D.blkExt a₀ k x ᵥ* D.incReachR a₀) c =
      (x ᵥ* (D.incReachR a₀).toSquareBlock (D.blk a₀) k) c := by
  show ∑ j, D.blkExt a₀ k x j * D.incReachR a₀ j c = ∑ j, x j * _
  rw [D.sum_eq_sum_blk (k := k) _ fun j hj => by rw [D.blkExt_off x hj, zero_mul]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.blkExt_of x j.2, Matrix.toSquareBlock_def]
  rfl

theorem blkExt_restrict {a₀ : D.Letter} {k : ℕ} {v : D.Letter → ℝ}
    (hv : ∀ c, D.blk a₀ c ≠ k → v c = 0) : D.blkExt a₀ k (fun c => v c) = v := by
  funext c
  by_cases h : D.blk a₀ c = k
  · rw [D.blkExt_of _ h]
  · rw [D.blkExt_off _ h, hv c h]

/-- Rows outside block `0` do not see block `0` (block triangularity). -/
theorem incReachR_blk_zero_col {a₀ i j : D.Letter} (hi : D.blk a₀ i ≠ 0) (hj : D.blk a₀ j = 0) :
    D.incReachR a₀ i j = 0 :=
  D.blockTriangular_incReachR a₀ (by omega)

/-- The Perron data of the active block, read on letter vectors. -/
structure PerronData (a₀ : D.Letter) (Λ : ℝ) (r ℓ : D.Letter → ℝ) : Prop where
  pos : 0 < Λ
  r_pos : ∀ c, D.blk a₀ c = 0 → 0 < r c
  r_off : ∀ c, D.blk a₀ c ≠ 0 → r c = 0
  r_eig : D.incReachR a₀ *ᵥ r = Λ • r
  r_uniq : ∀ v : D.Letter → ℝ, (∀ c, D.blk a₀ c ≠ 0 → v c = 0) →
    (∀ c, D.blk a₀ c = 0 → (D.incReachR a₀ *ᵥ v) c = Λ * v c) → ∃ κ : ℝ, v = κ • r
  l_pos : ∀ c, D.blk a₀ c = 0 → 0 < ℓ c
  l_off : ∀ c, D.blk a₀ c ≠ 0 → ℓ c = 0
  l_eig : ∀ j, D.blk a₀ j = 0 → (ℓ ᵥ* D.incReachR a₀) j = Λ * ℓ j
  l_uniq : ∀ v : D.Letter → ℝ, (∀ c, D.blk a₀ c ≠ 0 → v c = 0) →
    (∀ j, D.blk a₀ j = 0 → (v ᵥ* D.incReachR a₀) j = Λ * v j) → ∃ κ : ℝ, v = κ • ℓ
  mult : ((D.incReachR a₀).toSquareBlock (D.blk a₀) 0).charpoly.rootMultiplicity Λ = 1

/-- Perron's theorem applied to the positive active block. -/
theorem exists_perronData (hPF : MorphicInputs.PerronPositive) (hocc : D.OccurrenceClosed)
    {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) :
    ∃ Λ r ℓ, D.PerronData a₀ Λ r ℓ := by
  set A := (D.incReachR a₀).toSquareBlock (D.blk a₀) 0 with hAdef
  haveI : Nonempty {c // D.blk a₀ c = 0} := ⟨⟨a₀, D.blk_eq_zero_iff.mpr ha₀⟩⟩
  have hApos : ∀ i j, 0 < A i j := by
    intro i j
    rw [hAdef, Matrix.toSquareBlock_def]
    exact lt_of_lt_of_le one_pos (D.one_le_incReachR_active hocc
      (D.blk_eq_zero_iff.mp i.2) (D.blk_eq_zero_iff.mp j.2))
  obtain ⟨Λ, hΛ, ⟨r0, hr0, hr0e, hr0u⟩, ⟨ℓ0, hl0, hl0e, hl0u⟩, hmult⟩ :=
    hPF {c // D.blk a₀ c = 0} A hApos
  refine ⟨Λ, D.blkExt a₀ 0 r0, D.blkExt a₀ 0 ℓ0, ⟨hΛ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmult⟩⟩
  · intro c hc
    rw [D.blkExt_of _ hc]
    exact hr0 _
  · intro c hc
    exact D.blkExt_off _ hc
  · funext c
    by_cases hc : D.blk a₀ c = 0
    · have h := D.mulVec_blkExt a₀ 0 r0 ⟨c, hc⟩
      rw [hr0e] at h
      rw [Pi.smul_apply, D.blkExt_of _ hc]
      exact h
    · rw [Pi.smul_apply, D.blkExt_off _ hc, smul_zero]
      show ∑ j, D.incReachR a₀ c j * D.blkExt a₀ 0 r0 j = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : D.blk a₀ j = 0
      · rw [D.incReachR_blk_zero_col hc hj, zero_mul]
      · rw [D.blkExt_off _ hj, mul_zero]
  · intro v hv heig
    obtain ⟨κ, hκ⟩ := hr0u (fun c => v c) (by
      funext c
      have h := D.mulVec_blkExt a₀ 0 (fun c => v c) c
      rw [D.blkExt_restrict hv] at h
      rw [Pi.smul_apply, smul_eq_mul, ← h]
      exact heig c c.2)
    refine ⟨κ, ?_⟩
    rw [← D.blkExt_restrict hv]
    funext c
    by_cases hc : D.blk a₀ c = 0
    · rw [D.blkExt_of _ hc, Pi.smul_apply, D.blkExt_of _ hc]
      exact congrFun hκ ⟨c, hc⟩
    · rw [D.blkExt_off _ hc, Pi.smul_apply, D.blkExt_off _ hc, smul_zero]
  · intro c hc
    rw [D.blkExt_of _ hc]
    exact hl0 _
  · intro c hc
    exact D.blkExt_off _ hc
  · intro j hj
    have h := D.blkExt_vecMul a₀ 0 ℓ0 ⟨j, hj⟩
    rw [hl0e] at h
    rw [D.blkExt_of _ hj]
    exact h
  · intro v hv heig
    obtain ⟨κ, hκ⟩ := hl0u (fun c => v c) (by
      funext c
      have h := D.blkExt_vecMul a₀ 0 (fun c => v c) c
      rw [D.blkExt_restrict hv] at h
      rw [Pi.smul_apply, smul_eq_mul, ← h]
      exact heig c c.2)
    refine ⟨κ, ?_⟩
    rw [← D.blkExt_restrict hv]
    funext c
    by_cases hc : D.blk a₀ c = 0
    · rw [D.blkExt_of _ hc, Pi.smul_apply, D.blkExt_of _ hc]
      exact congrFun hκ ⟨c, hc⟩
    · rw [D.blkExt_off _ hc, Pi.smul_apply, D.blkExt_off _ hc, smul_zero]


/-! ### `Λ` is a simple eigenvalue of the restricted matrix -/

theorem scalar_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : ℝ) (v : ι → ℝ) :
    Matrix.scalar ι Λ *ᵥ v = Λ • v := by
  funext i
  rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rfl

theorem vecMul_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : ℝ) (v : ι → ℝ) :
    v ᵥ* Matrix.scalar ι Λ = Λ • v := by
  funext i
  rw [Matrix.scalar_apply, Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem smul_vecMul' {ι : Type*} [Fintype ι] (κ : ℝ) (v : ι → ℝ) (M : Matrix ι ι ℝ) :
    (κ • v) ᵥ* M = κ • (v ᵥ* M) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem rootMultiplicity_finset_prod {α : Type*} (s : Finset α) (f : α → ℝ[X])
    (hf : ∀ a ∈ s, f a ≠ 0) (x : ℝ) :
    (∏ a ∈ s, f a).rootMultiplicity x = ∑ a ∈ s, (f a).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, f b ≠ 0 := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul, ih hs]
    exact mul_ne_zero (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs)

/-- The strict descendants contribute no eigenvalue `Λ`. -/
theorem not_isRoot_blockOne (hne : D.Nonerasing) (a₀ : D.Letter) {Λ : ℝ} (hΛ : 0 < Λ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0)) :
    ¬ ((D.incReachR a₀).toSquareBlock (D.blk a₀) 1).charpoly.IsRoot Λ := by
  intro hroot
  set E := (D.incReachR a₀).toSquareBlock (D.blk a₀) 1 with hE
  have hdet : (Matrix.scalar _ Λ - E).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hroot
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hEv : E *ᵥ v = Λ • v := by
    rw [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hw := D.eq_zero_of_blockOne_eigen hne a₀ hΛ hgrow (w := D.blkExt a₀ 1 v)
    (fun j hj => D.blkExt_off v hj) (fun e he => by
      have h := D.mulVec_blkExt a₀ 1 v ⟨e, he⟩
      rw [← hE, hEv] at h
      rw [h, D.blkExt_of v he]
      rfl)
  apply hv0
  funext c
  have := congrFun hw c
  rw [D.blkExt_of v c.2] at this
  exact this

theorem toSquareBlock_two_eq_zero (a₀ : D.Letter) :
    (D.incReachR a₀).toSquareBlock (D.blk a₀) 2 = 0 := by
  ext i j
  rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.zero_apply]
  exact D.incReachR_blk_two i.2 j

theorem rootMultiplicity_charpoly_incReachR (hne : D.Nonerasing) {a₀ : D.Letter}
    (ha₀ : D.Active a₀ a₀) {Λ : ℝ} {r ℓ : D.Letter → ℝ} (P : D.PerronData a₀ Λ r ℓ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0)) :
    (D.incReachR a₀).charpoly.rootMultiplicity Λ = 1 := by
  rw [(D.blockTriangular_incReachR a₀).charpoly,
    rootMultiplicity_finset_prod _ _ (fun a _ => (Matrix.charpoly_monic _).ne_zero)]
  have h : ∀ a ∈ Finset.image (D.blk a₀) Finset.univ,
      ((D.incReachR a₀).toSquareBlock (D.blk a₀) a).charpoly.rootMultiplicity Λ =
        if a = 0 then 1 else 0 := by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    have hle := D.blk_le_two a₀ c
    rcases (show D.blk a₀ c = 0 ∨ D.blk a₀ c = 1 ∨ D.blk a₀ c = 2 by omega) with h | h | h
    · rw [h, if_pos rfl]
      exact P.mult
    · rw [h, if_neg one_ne_zero]
      exact rootMultiplicity_eq_zero (D.not_isRoot_blockOne hne a₀ P.pos hgrow)
    · rw [h, if_neg two_ne_zero, D.toSquareBlock_two_eq_zero, Matrix.charpoly_zero]
      refine rootMultiplicity_eq_zero fun hr => ?_
      rw [IsRoot, eval_pow, eval_X] at hr
      exact pow_ne_zero _ P.pos.ne' hr
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, D.blk_eq_zero_iff.mpr ha₀⟩)]

/-- The eigenvectors of the restricted matrix for `Λ` are the multiples of `r`. -/
theorem eigen_eq_smul (hne : D.Nonerasing) {a₀ : D.Letter} {Λ : ℝ} {r ℓ : D.Letter → ℝ}
    (P : D.PerronData a₀ Λ r ℓ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0))
    {v : D.Letter → ℝ} (hv : D.incReachR a₀ *ᵥ v = Λ • v) : ∃ κ : ℝ, v = κ • r := by
  have h2 : ∀ c, D.blk a₀ c = 2 → v c = 0 := fun c hc => by
    have := congrFun hv c
    have h0 : (D.incReachR a₀ *ᵥ v) c = 0 :=
      Finset.sum_eq_zero fun j _ => by
        beta_reduce
        rw [D.incReachR_blk_two hc, zero_mul]
    rw [h0, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left P.pos.ne'
  set w : D.Letter → ℝ := fun j => if D.blk a₀ j = 1 then v j else 0 with hwdef
  have hw0 : w = 0 := D.eq_zero_of_blockOne_eigen hne a₀ P.pos hgrow
    (fun j hj => if_neg hj) (fun e he => by
      have hwe : w e = v e := if_pos he
      rw [hwe, ← smul_eq_mul, ← Pi.smul_apply, ← hv]
      show ∑ j, D.incReachR a₀ e j * w j = ∑ j, D.incReachR a₀ e j * v j
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : D.incReachR a₀ e j = 0
      · rw [hj, zero_mul, zero_mul]
      · rw [show w j = v j from if_pos (D.blk_one_succ he hj)])
  have h1 : ∀ c, D.blk a₀ c = 1 → v c = 0 := fun c hc => by
    have := congrFun hw0 c
    rw [hwdef] at this
    simpa [hc] using this
  refine P.r_uniq v (fun c hc => ?_) (fun c _ => by rw [hv]; rfl)
  have hle := D.blk_le_two a₀ c
  rcases (show D.blk a₀ c = 1 ∨ D.blk a₀ c = 2 by omega) with h | h
  · exact h1 c h
  · exact h2 c h

/-- A left eigenvector of the restricted matrix for `Λ`, equal to `ℓ` on the active letters. -/
theorem exists_left_eigen (hne : D.Nonerasing) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) {Λ : ℝ}
    {r ℓ : D.Letter → ℝ} (P : D.PerronData a₀ Λ r ℓ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0)) :
    ∃ lt : D.Letter → ℝ, lt ᵥ* D.incReachR a₀ = Λ • lt ∧
      ∀ c, D.blk a₀ c = 0 → lt c = ℓ c := by
  have hb0 : D.blk a₀ a₀ = 0 := D.blk_eq_zero_iff.mpr ha₀
  have hr0 : r ≠ 0 := fun h => (P.r_pos a₀ hb0).ne' (congrFun h a₀)
  have hdet : (Matrix.scalar _ Λ - D.incReachR a₀).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨r, hr0, by rw [Matrix.sub_mulVec, scalar_mulVec, P.r_eig, sub_self]⟩
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hxe : x ᵥ* D.incReachR a₀ = Λ • x := by
    rw [Matrix.vecMul_sub, vecMul_scalar, sub_eq_zero] at hx
    exact hx.symm
  set x0 : D.Letter → ℝ := fun c => if D.blk a₀ c = 0 then x c else 0 with hx0def
  have hx0eig : ∀ j, D.blk a₀ j = 0 → (x0 ᵥ* D.incReachR a₀) j = Λ * x0 j := by
    intro j hj
    have h : (x0 ᵥ* D.incReachR a₀) j = (x ᵥ* D.incReachR a₀) j := by
      show ∑ i, x0 i * D.incReachR a₀ i j = ∑ i, x i * D.incReachR a₀ i j
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : D.blk a₀ i = 0
      · rw [hx0def]
        simp only [hi, if_true]
      · rw [D.incReachR_blk_zero_col hi hj, mul_zero, mul_zero]
    rw [h, hxe, Pi.smul_apply, smul_eq_mul, hx0def]
    simp only [hj, if_true]
  obtain ⟨κ, hκ⟩ := P.l_uniq x0 (fun c hc => if_neg hc) hx0eig
  have hxκ : ∀ c, D.blk a₀ c = 0 → x c = κ * ℓ c := fun c hc => by
    have := congrFun hκ c
    rw [hx0def] at this
    simpa [hc] using this
  by_cases hκ0 : κ = 0
  · exfalso
    apply hx0
    have hb0' : ∀ c, D.blk a₀ c = 0 → x c = 0 := fun c hc => by rw [hxκ c hc, hκ0, zero_mul]
    have hb2 : ∀ c, D.blk a₀ c = 2 → x c = 0 := fun c hc => by
      have := congrFun hxe c
      have h0 : (x ᵥ* D.incReachR a₀) c = 0 := Finset.sum_eq_zero fun i _ => by
        beta_reduce
        by_cases hm : D.incReachR a₀ i c = 0
        · rw [hm, mul_zero]
        · exact absurd hc (D.blk_ne_two_of_ne_zero hm)
      rw [h0, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_left P.pos.ne'
    have hb1 : ∀ c, D.blk a₀ c = 1 → x c = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨c, hc1, hxc⟩ := hcon
      set x1 : {c // D.blk a₀ c = 1} → ℝ := fun c => x c with hx1def
      have hx1ne : x1 ≠ 0 := fun h => hxc (congrFun h ⟨c, hc1⟩)
      have hext : D.blkExt a₀ 1 x1 = x := by
        funext c'
        by_cases hc' : D.blk a₀ c' = 1
        · rw [D.blkExt_of _ hc']
        · rw [D.blkExt_off _ hc']
          have hle := D.blk_le_two a₀ c'
          rcases (show D.blk a₀ c' = 0 ∨ D.blk a₀ c' = 2 by omega) with h | h
          · exact (hb0' c' h).symm
          · exact (hb2 c' h).symm
      have hx1eig : x1 ᵥ* (D.incReachR a₀).toSquareBlock (D.blk a₀) 1 = Λ • x1 := by
        funext j
        have h := D.blkExt_vecMul a₀ 1 x1 j
        rw [hext, hxe] at h
        rw [← h]
        rfl
      have hdet1 : (Matrix.scalar _ Λ - (D.incReachR a₀).toSquareBlock (D.blk a₀) 1).det = 0 :=
        Matrix.exists_vecMul_eq_zero_iff.mp
          ⟨x1, hx1ne, by rw [Matrix.vecMul_sub, vecMul_scalar, hx1eig, sub_self]⟩
      exact D.not_isRoot_blockOne hne a₀ P.pos hgrow (by
        rw [IsRoot, Matrix.eval_charpoly]
        exact hdet1)
    funext c
    have hle := D.blk_le_two a₀ c
    rcases (show D.blk a₀ c = 0 ∨ D.blk a₀ c = 1 ∨ D.blk a₀ c = 2 by omega) with h | h | h
    · exact hb0' c h
    · exact hb1 c h
    · exact hb2 c h
  · refine ⟨κ⁻¹ • x, ?_, fun c hc => ?_⟩
    · rw [smul_vecMul', hxe, smul_comm]
    · rw [Pi.smul_apply, smul_eq_mul, hxκ c hc]
      field_simp


/-! ### Growth: the left eigenvector sees `u`, `Λ > 1`, and a return exists -/

theorem pow_mulVec_lenR_nonneg (hne : D.Nonerasing) (a₀ : D.Letter) (m : ℕ) (c : D.Letter) :
    0 ≤ ((D.incReachR a₀ ^ m) *ᵥ D.lenR) c :=
  Finset.sum_nonneg fun j _ => mul_nonneg (D.pow_incReachR_nonneg a₀ m c j)
    (le_trans zero_le_one (D.lenR_one_le hne j))

theorem pow_succ_mulVec_blk_two {a₀ c : D.Letter} (hc : D.blk a₀ c = 2) (m : ℕ) (w : D.Letter → ℝ) :
    ((D.incReachR a₀ ^ (m + 1)) *ᵥ w) c = 0 := by
  rw [pow_succ', ← Matrix.mulVec_mulVec]
  exact Finset.sum_eq_zero fun j _ => by
    beta_reduce
    rw [D.incReachR_blk_two hc, zero_mul]

theorem vecMul_pow_eigen {a₀ : D.Letter} {Λ : ℝ} {lt : D.Letter → ℝ}
    (hlt : lt ᵥ* D.incReachR a₀ = Λ • lt) (m : ℕ) :
    lt ᵥ* (D.incReachR a₀ ^ m) = Λ ^ m • lt := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, smul_vecMul', hlt, smul_smul, pow_succ]

/-- The left eigenvector has nonzero pairing with the output-length column: otherwise the
active part `ℓ·L_m ≥ Λ^m ℓ·u` would be cancelled by the strict descendants, which grow more
slowly than `Λ^m`. -/
theorem leftEigen_dot_lenR_ne_zero (hne : D.Nonerasing) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀)
    {Λ : ℝ} {r ℓ : D.Letter → ℝ} (P : D.PerronData a₀ Λ r ℓ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0))
    {lt : D.Letter → ℝ} (hlt : lt ᵥ* D.incReachR a₀ = Λ • lt)
    (hl : ∀ c, D.blk a₀ c = 0 → lt c = ℓ c) : lt ⬝ᵥ D.lenR ≠ 0 := by
  intro h0
  have hℓ0 : ∀ c, 0 ≤ ℓ c := fun c => by
    by_cases hc : D.blk a₀ c = 0
    · exact (P.l_pos c hc).le
    · rw [P.l_off c hc]
  set s : ℕ → ℝ := fun m => ℓ ⬝ᵥ ((D.incReachR a₀ ^ m) *ᵥ D.lenR) with hs
  -- `s (m+1) ≥ Λ s m`
  have hstep : ∀ m, Λ * s m ≤ s (m + 1) := by
    intro m
    have e1 : s (m + 1) = (ℓ ᵥ* D.incReachR a₀) ⬝ᵥ ((D.incReachR a₀ ^ m) *ᵥ D.lenR) := by
      rw [hs]
      beta_reduce
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [e1, hs]
    beta_reduce
    rw [← smul_eq_mul, ← dotProduct_smul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (ℓ j) Λ]
    have hu := D.pow_mulVec_lenR_nonneg hne a₀ m j
    refine mul_le_mul_of_nonneg_right ?_ hu
    by_cases hj : D.blk a₀ j = 0
    · rw [P.l_eig j hj]
    · rw [P.l_off j hj, mul_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hℓ0 i) (D.incReachR_nonneg a₀ i j)
  have hlow : ∀ m, Λ ^ m * s 0 ≤ s m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc Λ ^ (m + 1) * s 0 = Λ * (Λ ^ m * s 0) := by ring
        _ ≤ Λ * s m := mul_le_mul_of_nonneg_left ih P.pos.le
        _ ≤ s (m + 1) := hstep m
  have hs0 : 0 < s 0 := by
    rw [hs]
    beta_reduce
    rw [pow_zero, Matrix.one_mulVec]
    have hb0 : D.blk a₀ a₀ = 0 := D.blk_eq_zero_iff.mpr ha₀
    calc 0 < ℓ a₀ * D.lenR a₀ := mul_pos (P.l_pos a₀ hb0)
          (lt_of_lt_of_le one_pos (D.lenR_one_le hne a₀))
      _ ≤ ∑ c, ℓ c * D.lenR c := Finset.single_le_sum (f := fun c => ℓ c * D.lenR c)
          (fun c _ => mul_nonneg (hℓ0 c) (le_trans zero_le_one (D.lenR_one_le hne c)))
          (Finset.mem_univ a₀)
  -- `s (m+1)` is cancelled by the strict descendants
  set g : ℕ → ℝ := fun m => ∑ c, (if D.blk a₀ c = 1 then |lt c| * (D.tileLen m c : ℝ) else 0)
    with hg
  have hcancel : ∀ m, s (m + 1) ≤ g (m + 1) := by
    intro m
    have hz : lt ⬝ᵥ ((D.incReachR a₀ ^ (m + 1)) *ᵥ D.lenR) = 0 := by
      rw [Matrix.dotProduct_mulVec, D.vecMul_pow_eigen hlt, smul_dotProduct, h0, smul_zero]
    have hdiff : s (m + 1) = -∑ c, (lt c - ℓ c) * ((D.incReachR a₀ ^ (m + 1)) *ᵥ D.lenR) c := by
      rw [hs]
      beta_reduce
      have : ∑ c, (lt c - ℓ c) * ((D.incReachR a₀ ^ (m + 1)) *ᵥ D.lenR) c =
          lt ⬝ᵥ ((D.incReachR a₀ ^ (m + 1)) *ᵥ D.lenR) - ℓ ⬝ᵥ ((D.incReachR a₀ ^ (m + 1)) *ᵥ D.lenR) := by
        simp only [dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      rw [this, hz]
      ring
    rw [hdiff, hg]
    beta_reduce
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc1 : D.blk a₀ c = 1
    · rw [if_pos hc1, D.pow_mulVec_lenR a₀ (m + 1) (D.blk_eq_one_iff.mp hc1).1,
        P.l_off c (by omega), sub_zero]
      have hL : (0 : ℝ) ≤ (D.tileLen (m + 1) c : ℝ) := by
        simp only [tileLen, Int.cast_natCast]
        positivity
      rw [neg_le, ← neg_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (neg_abs_le (lt c)) hL)
      exact le_of_eq rfl
    · rw [if_neg hc1]
      by_cases hc0 : D.blk a₀ c = 0
      · rw [hl c hc0, sub_self, zero_mul, neg_zero]
      · have hc2 : D.blk a₀ c = 2 := by have := D.blk_le_two a₀ c; omega
        rw [D.pow_succ_mulVec_blk_two hc2, mul_zero, neg_zero]
  have hglim : Tendsto (fun m => g (m + 1) / Λ ^ (m + 1)) atTop (𝓝 0) := by
    have : (fun m => g (m + 1) / Λ ^ (m + 1)) = fun m => ∑ c,
        (if D.blk a₀ c = 1 then |lt c| * ((D.tileLen (m + 1) c : ℝ) / Λ ^ (m + 1)) else 0) := by
      funext m
      rw [hg]
      beta_reduce
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · ring
      · simp
    rw [this]
    have key : Tendsto (fun m => ∑ c,
        (if D.blk a₀ c = 1 then |lt c| * ((D.tileLen (m + 1) c : ℝ) / Λ ^ (m + 1)) else 0))
        atTop (𝓝 (∑ c : D.Letter, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun c _ => ?_
      split_ifs with hc1
      · have := ((hgrow c hc1).comp (tendsto_add_atTop_nat 1)).const_mul |lt c|
        rw [mul_zero] at this
        exact this
      · exact tendsto_const_nhds
    rw [Finset.sum_const_zero] at key
    exact key
  have hle : s 0 ≤ 0 := by
    refine ge_of_tendsto' hglim fun m => ?_
    rw [le_div_iff₀ (pow_pos P.pos _)]
    linarith [hlow (m + 1), hcancel m]
  linarith

/-- `Λ > 1`: otherwise the strict descendants are absent and the tiles of `a₀` stay bounded. -/
theorem one_lt_of_growing (hne : D.Nonerasing) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀)
    (hgr : D.Growing a₀) {Λ : ℝ} {r ℓ : D.Letter → ℝ} (P : D.PerronData a₀ Λ r ℓ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0)) :
    1 < Λ := by
  by_contra hΛ
  push Not at hΛ
  have hpow : ∀ m, Λ ^ m ≤ 1 := fun m => pow_le_one₀ P.pos.le hΛ
  -- no strict descendants
  have hno1 : ∀ e, D.blk a₀ e ≠ 1 := by
    intro e he
    have hlim := hgrow e he
    have : (1 : ℝ) ≤ 0 := by
      refine ge_of_tendsto' hlim fun m => ?_
      rw [le_div_iff₀ (pow_pos P.pos m), one_mul]
      have h1 : (1 : ℝ) ≤ (D.tileLen m e : ℝ) := by
        have := List.length_pos_of_ne_nil (D.tile_ne_nil hne m e)
        simp only [tileLen, Int.cast_natCast, Nat.one_le_cast]
        exact this
      linarith [hpow m]
    linarith
  set M := D.incReachR a₀ with hM
  set K : ℝ := ∑ c, D.lenR c / (if D.blk a₀ c = 0 then r c else 1) with hK
  have hKr : ∀ c, D.blk a₀ c = 0 → D.lenR c ≤ K * r c := by
    intro c hc
    have hrc := P.r_pos c hc
    have h1 : D.lenR c / r c ≤ K := by
      have := Finset.single_le_sum (f := fun c => D.lenR c / (if D.blk a₀ c = 0 then r c else 1))
        (fun c _ => by
          refine div_nonneg (le_trans zero_le_one (D.lenR_one_le hne c)) ?_
          split_ifs with h
          · exact (P.r_pos c h).le
          · exact zero_le_one) (Finset.mem_univ c)
      simpa [hc] using this
    rwa [div_le_iff₀ hrc] at h1
  have hbound : ∀ m, ∀ c, D.blk a₀ c = 0 → ((M ^ m) *ᵥ D.lenR) c ≤ K * Λ ^ m * r c := by
    intro m
    induction m with
    | zero =>
      intro c hc
      rw [pow_zero, Matrix.one_mulVec, pow_zero, mul_one]
      exact hKr c hc
    | succ m ih =>
      intro c hc
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hrow : (M *ᵥ r) c = Λ * r c := by rw [P.r_eig]; rfl
      calc (M *ᵥ ((M ^ m) *ᵥ D.lenR)) c = ∑ j, M c j * ((M ^ m) *ᵥ D.lenR) j := rfl
        _ ≤ ∑ j, M c j * (K * Λ ^ m * r j) := Finset.sum_le_sum fun j _ => by
            by_cases hm : M c j = 0
            · rw [hm, zero_mul, zero_mul]
            · have hj2 := D.blk_ne_two_of_ne_zero hm
              have hle := D.blk_le_two a₀ j
              have hj0 : D.blk a₀ j = 0 := by have := hno1 j; omega
              exact mul_le_mul_of_nonneg_left (ih j hj0) (D.incReachR_nonneg a₀ c j)
        _ = K * Λ ^ m * (M *ᵥ r) c := by
            rw [show (M *ᵥ r) c = ∑ j, M c j * r j from rfl, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
        _ = K * Λ ^ (m + 1) * r c := by rw [hrow, pow_succ]; ring
  have hb0 : D.blk a₀ a₀ = 0 := D.blk_eq_zero_iff.mpr ha₀
  apply hgr
  refine ⟨⌈K * r a₀⌉₊, ?_⟩
  rintro _ ⟨m, rfl⟩
  have h := hbound m a₀ hb0
  rw [D.pow_mulVec_lenR a₀ m ha₀.1] at h
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun c _ => by
    refine div_nonneg (le_trans zero_le_one (D.lenR_one_le hne c)) ?_
    split_ifs with h
    · exact (P.r_pos c h).le
    · exact zero_le_one
  have h2 : K * Λ ^ m * r a₀ ≤ K * r a₀ := by
    have := mul_le_mul_of_nonneg_left (hpow m) hK0
    nlinarith [(P.r_pos a₀ hb0).le]
  have h3 : ((D.tile m a₀).length : ℝ) ≤ K * r a₀ := by
    have : (D.tileLen m a₀ : ℝ) = ((D.tile m a₀).length : ℝ) := by simp [tileLen]
    linarith
  exact_mod_cast h3.trans (Nat.le_ceil _)

/-- Two occurrences of `a` in a list give a return segment `a v a`. -/
theorem exists_return_infix {α : Type*} [DecidableEq α] {a : α} {l : List α}
    (h : 2 ≤ l.count a) : ∃ v : List α, (a :: v ++ [a]) <:+: l := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    by_cases hx : x = a
    · subst hx
      rw [List.count_cons_self] at h
      obtain ⟨v, s, ht⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < t.count x))
      refine ⟨v, [], s, ?_⟩
      rw [ht]
      simp
    · rw [List.count_cons_of_ne hx] at h
      obtain ⟨v, hv⟩ := ih h
      exact ⟨v, hv.trans (List.suffix_cons x t).isInfix⟩

theorem add_le_sum_map_of_mem {α : Type*} {l : List α} {x y : α} (hxy : x ≠ y) (hx : x ∈ l)
    (hy : y ∈ l) (g : α → ℕ) : g x + g y ≤ (l.map g).sum := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
  have hy' : y ∈ p ∨ y ∈ s := by
    rcases List.mem_append.mp hy with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm hxy
      · exact Or.inr h
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rcases hy' with h | h
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := g) h)
    omega
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := g) h)
    omega

/-- "Some return": the active letter `a₀` returns inside `σ(a₀)` or `σ²(a₀)`. -/
theorem exists_return (hocc : D.OccurrenceClosed) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀)
    {Λ : ℝ} {r ℓ : D.Letter → ℝ} (P : D.PerronData a₀ Λ r ℓ) (hΛ : 1 < Λ) :
    ∃ v : List D.Letter, D.Legal a₀ (a₀ :: v ++ [a₀]) := by
  have hself : a₀ ∈ D.subst a₀ := D.active_mem_subst hocc ha₀ ha₀
  have hcount : ∃ n, 2 ≤ (D.letterIter n a₀).count a₀ := by
    by_cases hc : ∃ c, D.Active a₀ c ∧ c ≠ a₀
    · obtain ⟨c, hc, hca⟩ := hc
      refine ⟨2, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, D.letterIter_succ', D.letterIter_one, List.count_flatMap]
      have hcm : c ∈ D.subst a₀ := D.active_mem_subst hocc hc ha₀
      have h1 := add_le_sum_map_of_mem hca.symm hself hcm (fun x => (D.subst x).count a₀)
      have h2 : 1 ≤ (D.subst a₀).count a₀ := List.count_pos_iff.mpr hself
      have h3 : 1 ≤ (D.subst c).count a₀ :=
        List.count_pos_iff.mpr (D.active_mem_subst hocc ha₀ hc)
      have : (List.map (fun x => List.count a₀ (D.subst x)) (D.subst a₀)).sum =
          ((D.subst a₀).map (List.count a₀ ∘ D.subst)).sum := rfl
      omega
    · push Not at hc
      refine ⟨1, ?_⟩
      rw [D.letterIter_one]
      have hb0 : D.blk a₀ a₀ = 0 := D.blk_eq_zero_iff.mpr ha₀
      have hrow : (D.incReachR a₀ *ᵥ r) a₀ = Λ * r a₀ := by rw [P.r_eig]; rfl
      have hsum : (D.incReachR a₀ *ᵥ r) a₀ = D.incReachR a₀ a₀ a₀ * r a₀ := by
        show ∑ j, D.incReachR a₀ a₀ j * r j = _
        rw [Finset.sum_eq_single a₀]
        · intro j _ hj
          rw [P.r_off j (fun h => hj (hc j (D.blk_eq_zero_iff.mp h))), mul_zero]
        · simp
      rw [hsum] at hrow
      have hra := P.r_pos a₀ hb0
      have hM : D.incReachR a₀ a₀ a₀ = Λ := by
        have := mul_right_cancel₀ hra.ne' hrow
        exact this
      rw [D.incReachR_of_reaches ha₀.1] at hM
      simp only [incR, incidence, Matrix.map_apply, Int.cast_natCast] at hM
      have : (1 : ℝ) < ((D.subst a₀).count a₀ : ℝ) := hM ▸ hΛ
      exact_mod_cast this
  obtain ⟨n, hn⟩ := hcount
  obtain ⟨v, hv⟩ := exists_return_infix hn
  exact ⟨v, ⟨n, a₀, ha₀, hv⟩⟩


/-! ### `Λ` is a root of every annihilating polynomial -/

theorem cast_pow_mulVec (k : ℕ) (w : D.Letter → ℚ) (c : D.Letter) :
    (((D.incidenceQ ^ k) *ᵥ w) c : ℝ) = ((D.incR ^ k) *ᵥ fun c => (w c : ℝ)) c := by
  induction k generalizing c with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    show ((∑ j, D.incidenceQ c j * ((D.incidenceQ ^ k) *ᵥ w) j : ℚ) : ℝ) =
      ∑ j, D.incR c j * ((D.incR ^ k) *ᵥ fun c => (w c : ℝ)) j
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j]
    simp [incidenceQ, incR]

theorem cast_aeval_mulVec (p : ℚ[X]) (w : D.Letter → ℚ) (c : D.Letter) :
    ((aeval D.incidenceQ p *ᵥ w) c : ℝ) =
      (aeval D.incR (p.map (algebraMap ℚ ℝ)) *ᵥ fun c => (w c : ℝ)) c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, Pi.add_apply, Rat.cast_add, hp, hq, Polynomial.map_add,
      map_add, Matrix.add_mulVec, Pi.add_apply]
  | monomial k a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, Rat.cast_mul, D.cast_pow_mulVec k w c]
    rfl

/-- A real row annihilated by `g`: `W M^j g(M) u = 0` for all `j`. -/
def AnnR (W : D.Letter → ℝ) (g : ℝ[X]) : Prop :=
  ∀ j : ℕ, W ⬝ᵥ (aeval D.incR (X ^ j * g) *ᵥ D.lenR) = 0

theorem annR_add {W : D.Letter → ℝ} {g h : ℝ[X]} (hg : D.AnnR W g) (hh : D.AnnR W h) :
    D.AnnR W (g + h) := fun j => by
  rw [mul_add, map_add, Matrix.add_mulVec, dotProduct_add, hg j, hh j, add_zero]

theorem annR_mul {W : D.Letter → ℝ} {g : ℝ[X]} (hg : D.AnnR W g) (q : ℝ[X]) :
    D.AnnR W (q * g) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul]
    exact D.annR_add hp hq
  | monomial k a =>
    intro j
    have e : X ^ j * (monomial k a * g) = C a * (X ^ (j + k) * g) := by
      rw [← C_mul_X_pow_eq_monomial, pow_add]
      ring
    rw [e, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, dotProduct_smul, hg (j + k), smul_zero]

theorem vecMul_aeval_eigen {a₀ : D.Letter} {Λ : ℝ} {lt : D.Letter → ℝ}
    (hlt : lt ᵥ* D.incReachR a₀ = Λ • lt) (p : ℝ[X]) :
    lt ᵥ* aeval (D.incReachR a₀) p = eval Λ p • lt := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.vecMul_add, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.vecMul_smul, D.vecMul_pow_eigen hlt, eval_monomial, smul_smul]

/-- Paper, subsection d:returns: the return-length recurrence "contains the simple Perron root
`Λ`, since some return has `Vr > 0`". -/
theorem aeval_eq_zero_of_returnAnnihilates (hD : D.Decorated) {a₀ : D.Letter}
    (ha₀ : D.Active a₀ a₀) {Λ : ℝ} {r ℓ : D.Letter → ℝ} (P : D.PerronData a₀ Λ r ℓ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0))
    (hΛ1 : 1 < Λ) {f : ℚ[X]} (hf : D.ReturnAnnihilates a₀ f) : aeval Λ f = 0 := by
  classical
  have hne := hD.1
  by_contra hfΛ
  obtain ⟨v, hleg⟩ := D.exists_return hD.2.1 ha₀ P hΛ1
  set V : D.Letter → ℚ := D.wordRow (a₀ :: v) with hVdef
  have hVmem : V ∈ D.returnSpace a₀ := Submodule.subset_span ⟨a₀, v, ha₀, hleg, rfl⟩
  set W : D.Letter → ℝ := fun c => (V c : ℝ) with hWdef
  have hT := D.reach_closed a₀ (Int.castRingHom ℝ)
  have hWsupp : ∀ i, ¬ D.Reaches a₀ i → W i = 0 := fun i hi => by
    rw [hWdef]
    beta_reduce
    rw [D.returnSpace_support hVmem i hi, Rat.cast_zero]
  have hr0 : ∀ c, 0 ≤ r c := fun c => by
    by_cases hc : D.blk a₀ c = 0
    · exact (P.r_pos c hc).le
    · rw [P.r_off c hc]
  have hb0 : D.blk a₀ a₀ = 0 := D.blk_eq_zero_iff.mpr ha₀
  have hWr : 0 < W ⬝ᵥ r := by
    have hW0 : ∀ c, 0 ≤ W c := fun c => by simp [hWdef, hVdef, wordRow]
    have hWa : 1 ≤ W a₀ := by simp [hWdef, hVdef, wordRow]
    calc 0 < W a₀ * r a₀ := mul_pos (lt_of_lt_of_le one_pos hWa) (P.r_pos a₀ hb0)
      _ ≤ ∑ c, W c * r c := Finset.single_le_sum (f := fun c => W c * r c)
          (fun c _ => mul_nonneg (hW0 c) (hr0 c)) (Finset.mem_univ a₀)
  have hconv : ∀ g : ℝ[X], W ⬝ᵥ (aeval D.incR g *ᵥ D.lenR) =
      W ⬝ᵥ (aeval (D.incReachR a₀) g *ᵥ D.lenR) := fun g =>
    dotProduct_aeval_rowRestrict (N := D.incR) (T := D.Reaches a₀)
      (fun i j hi hij => hT i j hi hij) hWsupp g D.lenR
  have hAf : D.AnnR W (f.map (algebraMap ℚ ℝ)) := by
    intro j
    have h := hf V hVmem j
    have e : D.incidenceQ ^ j * aeval D.incidenceQ f = aeval D.incidenceQ (X ^ j * f) := by
      rw [map_mul, map_pow, aeval_X]
    rw [e] at h
    have h' := congrArg (fun q : ℚ => (q : ℝ)) h
    simp only [dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] at h'
    simp only [dotProduct]
    rw [← h']
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [D.cast_aeval_mulVec, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rfl
  set Pc := (D.incReachR a₀).charpoly with hPc
  have hAP : D.AnnR W Pc := fun j => by
    rw [hconv, map_mul, hPc, Matrix.aeval_self_charpoly, mul_zero, Matrix.zero_mulVec,
      dotProduct_zero]
  have hm := D.rootMultiplicity_charpoly_incReachR hne ha₀ P hgrow
  have hPc0 : Pc ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hroot : Pc.IsRoot Λ := (rootMultiplicity_pos hPc0).mp (by rw [hPc, hm]; exact one_pos)
  set h := Pc /ₘ (X - C Λ) with hhdef
  have hPh : (X - C Λ) * h = Pc := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hnr : ¬ (f.map (algebraMap ℚ ℝ)).IsRoot Λ := by
    rw [IsRoot, eval_map_algebraMap]
    exact hfΛ
  have hcop : IsCoprime (X - C Λ) (f.map (algebraMap ℚ ℝ)) :=
    (irreducible_X_sub_C Λ).coprime_iff_not_dvd.mpr (by rw [dvd_iff_isRoot]; exact hnr)
  obtain ⟨a, b, hab⟩ := hcop
  have hAh : D.AnnR W h := by
    have e : h = a * Pc + (b * h) * f.map (algebraMap ℚ ℝ) := by
      calc h = (a * (X - C Λ) + b * f.map (algebraMap ℚ ℝ)) * h := by rw [hab, one_mul]
        _ = a * ((X - C Λ) * h) + (b * h) * f.map (algebraMap ℚ ℝ) := by ring
        _ = a * Pc + (b * h) * f.map (algebraMap ℚ ℝ) := by rw [hPh]
    rw [e]
    exact D.annR_add (D.annR_mul hAP a) (D.annR_mul hAf (b * h))
  set z := aeval (D.incReachR a₀) h *ᵥ D.lenR with hzdef
  have hz : D.incReachR a₀ *ᵥ z = Λ • z := by
    have h0 : aeval (D.incReachR a₀) ((X - C Λ) * h) = 0 := by
      rw [hPh, hPc, Matrix.aeval_self_charpoly]
    rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_mul,
      smul_mul_assoc, one_mul, sub_eq_zero] at h0
    rw [hzdef, Matrix.mulVec_mulVec, h0, Matrix.smul_mulVec]
  obtain ⟨κ, hκ⟩ := D.eigen_eq_smul hne P hgrow hz
  have hWz : W ⬝ᵥ z = 0 := by
    have h0 := hAh 0
    rw [pow_zero, one_mul, hconv] at h0
    exact h0
  rw [hκ, dotProduct_smul, smul_eq_mul] at hWz
  have hκ0 : κ = 0 := (mul_eq_zero.mp hWz).resolve_right hWr.ne'
  obtain ⟨lt, hlt, hl⟩ := D.exists_left_eigen hne ha₀ P hgrow
  have hlz : lt ⬝ᵥ z = eval Λ h * (lt ⬝ᵥ D.lenR) := by
    rw [hzdef, Matrix.dotProduct_mulVec, D.vecMul_aeval_eigen hlt h, smul_dotProduct,
      smul_eq_mul]
  rw [hκ, hκ0, zero_smul, dotProduct_zero] at hlz
  have hh0 : h ≠ 0 := fun h0 => hPc0 (by rw [← hPh, h0, mul_zero])
  have hhΛ : eval Λ h ≠ 0 := by
    rw [← hPc, ← hPh, rootMultiplicity_mul (hPh ▸ hPc0), rootMultiplicity_X_sub_C_self] at hm
    intro he
    have hpos := (rootMultiplicity_pos hh0).mpr he
    omega
  exact D.leftEigen_dot_lenR_ne_zero hne ha₀ P hgrow hlt hl
    ((mul_eq_zero.mp hlz.symm).resolve_left hhΛ)

theorem incReachQ_map_eq (a₀ : D.Letter) :
    (D.incReachQ a₀).map (algebraMap ℚ ℝ) = D.incReachR a₀ := by
  ext i j
  simp only [incReachQ, incReachR, rowRestrict, Matrix.map_apply, incidenceQ, incR]
  split_ifs <;> simp

/-- `Λ` is a simple root of the annihilating polynomial `det(XI − M_T)`. -/
theorem not_minpoly_sq_dvd (hne : D.Nonerasing) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀)
    {Λ : ℝ} {r ℓ : D.Letter → ℝ} (P : D.PerronData a₀ Λ r ℓ)
    (hgrow : ∀ e, D.blk a₀ e = 1 → Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0)) :
    ¬ (minpoly ℚ Λ) ^ 2 ∣ (D.incReachQ a₀).charpoly := by
  intro hdvd
  have hmap : (D.incReachQ a₀).charpoly.map (algebraMap ℚ ℝ) = (D.incReachR a₀).charpoly := by
    rw [← Matrix.charpoly_map, D.incReachQ_map_eq]
  have hm := D.rootMultiplicity_charpoly_incReachR hne ha₀ P hgrow
  have hne0 : (D.incReachR a₀).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hX : (X - C Λ) ∣ (minpoly ℚ Λ).map (algebraMap ℚ ℝ) := by
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap, minpoly.aeval]
  have h2 : (X - C Λ) ^ 2 ∣ (D.incReachR a₀).charpoly := by
    rw [← hmap]
    refine (pow_dvd_pow_of_dvd hX 2).trans ?_
    rw [← Polynomial.map_pow]
    exact Polynomial.map_dvd _ hdvd
  have := (le_rootMultiplicity_iff hne0).mpr h2
  omega

theorem perron_row {a₀ : D.Letter} {Λ : ℝ} {r ℓ : D.Letter → ℝ}
    (P : D.PerronData a₀ Λ r ℓ) {b : D.Letter} (hb : D.Active a₀ b) :
    ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b := by
  have h := congrFun P.r_eig b
  rw [Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  show _ = ∑ c, D.incReachR a₀ b c * r c
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [D.incReachR_of_reaches hb.1]
  simp [incR]

theorem componentPerron_of {a₀ : D.Letter} {Λ : ℝ} {r ℓ : D.Letter → ℝ}
    (P : D.PerronData a₀ Λ r ℓ) (hΛ1 : 1 < Λ) : D.ComponentPerron a₀ Λ :=
  ⟨hΛ1, r, fun c hc => P.r_pos c (D.blk_eq_zero_iff.mpr hc),
    fun c hc => P.r_off c (fun h => hc (D.blk_eq_zero_iff.mp h)), fun b hb => D.perron_row P hb⟩

end MorphicPresentation

/-! ### The statements and the assembly -/

/-- Statement, proved by `dominantDescendantGrowth_of` (`DominantGrowth.lean`).
Paper, d:dominant-component, second sentence ("Its Perron value `Λ` is
strictly larger than the Perron values of all recurrent strict descendants"), in the growth form
used in subsection d:returns: for a dominant growing letter `a₀` of an ergodic probability on the
decorated system and the Perron value `Λ` of its component (a positive eigenvector `r` of the
active block), every strict descendant `c` of the component (reachable from `a₀`, not reaching
`a₀`) satisfies `L_m(c) Λ^{−m} → 0`. In the paper this follows from the stated comparison of Perron
values: a strict descendant reaches only components of Perron value `Λ' < Λ`, so
`L_m(c) = O(m^d (Λ')^m)` for the block triangular nonnegative matrix on the descendants. The proof
of the comparison in the paper counts complete tiles in typical segments ("a descendant of Perron
value `Λ' > Λ` supplies `≫ (Λ')^m` slots", "`L_m(a) ≫ mΛ^m`"). -/
def DominantDescendantGrowth : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ ν : Measure D.OrbitClosure, IsProbabilityMeasure ν → Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ (Λ : ℝ) (r : D.Letter → ℝ), (∀ c, D.Active a₀ c → 0 < r c) →
      (∀ c, ¬ D.Active a₀ c → r c = 0) →
      (∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b) →
      ∀ c, D.Reaches a₀ c → ¬ D.Reaches c a₀ →
        Tendsto (fun m => (D.tileLen m c : ℝ) / Λ ^ m) atTop (𝓝 0)

/-- Paper, subsection d:returns: "It contains the simple Perron root `Λ`, since some return has
`Vr > 0`", from Perron's theorem for the positive active block and d:dominant-component in growth
form. -/
theorem returnPerronSimple_of (hPF : MorphicInputs.PerronPositive)
    (hDG : DominantDescendantGrowth) : ReturnPerronSimple := by
  intro D hD ν hprob herg a₀ hgr hmass hpred
  haveI := hprob
  have hT := herg.toMeasurePreserving
  have hG := D.ae_noPred ν hT a₀ hpred
  have ha₀ := D.active_self_of_mass hD ν hT hG hmass
  obtain ⟨Λ, r, ℓ, P⟩ := D.exists_perronData hPF hD.2.1 ha₀
  have hgrow : ∀ e, D.blk a₀ e = 1 →
      Tendsto (fun m => (D.tileLen m e : ℝ) / Λ ^ m) atTop (𝓝 0) := by
    intro e he
    obtain ⟨hre, hnr⟩ := D.blk_eq_one_iff.mp he
    exact hDG D hD ν hprob herg a₀ hgr hmass hpred Λ r
      (fun c hc => P.r_pos c (D.blk_eq_zero_iff.mpr hc))
      (fun c hc => P.r_off c (fun h => hc (D.blk_eq_zero_iff.mp h)))
      (fun b hb => D.perron_row P hb) e hre hnr
  have hΛ1 := D.one_lt_of_growing hD.1 ha₀ hgr P hgrow
  refine ⟨Λ, D.componentPerron_of P hΛ1, ?_, (D.incReachQ a₀).charpoly,
    D.returnAnnihilates_charpoly a₀, D.not_minpoly_sq_dvd hD.1 ha₀ P hgrow⟩
  intro f hf
  have h := D.aeval_eq_zero_of_returnAnnihilates hD ha₀ P hgrow hΛ1 hf
  have e : (Λ : ℂ) = algebraMap ℝ ℂ Λ := by simp
  rw [e, aeval_algebraMap_apply, h, map_zero]

end

end GelfondSarnak.Morphic
