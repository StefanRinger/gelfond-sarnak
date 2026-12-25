import GelfondSarnak.LocalLaws.BlockCubeCls

/-!
# Block cube: the factorization of the order-two cube integrand

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`: "No term straddling two
blocks changes, so the averaged phase product is the product of the separate averages times fixed
exterior factors", and the phase of a successful centre: the external phases cancel, the
reference phase is `e(θ₀ d)` with the defect `d`.

* `bcB`, `bcG`: the stream product and the cube integrand of order two
  `G(u) = B(u₁) 𝒞B(u₁ + u₀) 𝒞B(u₂) B(u₂ + u₀)`;
* `bcBlk`: the block factor of a move;
* `bc_G_fact`: the factorization;
* `bc_phase`: the block factor of the forward move is `e(θ₀ d)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration ComplexConjugate
open scoped goldenRatio

/-! ### Fibonacci circle digits -/

lemma bc_fibCircDigit_measurable (i : ℕ) : Measurable (fibCircDigit i) := by
  rcases i with _ | j
  · have : fibCircDigit 0 = fun _ => 0 := funext fibCircDigit_zero
    rw [this]; exact measurable_const
  · have : fibCircDigit (j + 1) = COst.circDigit fibOneA j := funext fun x => bc_fib_digit_succ j x
    rw [this]; exact COst.costk_circDigit_measurable fibOneA_bounded j

lemma bc_fibCircDigit_add_int (i : ℕ) (x : ℝ) (n : ℤ) :
    fibCircDigit i (x + n) = fibCircDigit i x := by
  rcases i with _ | j
  · rw [fibCircDigit_zero, fibCircDigit_zero]
  · rw [bc_fib_digit_succ, bc_fib_digit_succ, COst.costk_circDigit_add_int fibOneA_bounded]

/-! ### The stream product -/

/-- `B_c(t) = ∏_i H_i(t + c_i)` over a finite set of streams. -/
def bcB {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : ι → ℝ) (t : ℝ) : ℂ :=
  ∏ i, blockCubeH m F W (θ i) (b i) (t + c i)

/-- The cube integrand of order two `G(u) = B(u₁) 𝒞B(u₁ + u₀) 𝒞B(u₂) B(u₂ + u₀)`. -/
def bcG {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : ι → ℝ) (u : Fin 3 → ℝ) : ℂ :=
  bcB m F W θ b c (u 1) * conj (bcB m F W θ b c (u 1 + u 0)) * conj (bcB m F W θ b c (u 2)) *
    bcB m F W θ b c (u 2 + u 0)

lemma bc_H_norm (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (hb : ∀ v v', ‖b v v'‖ ≤ 1) (x : ℝ) :
    ‖blockCubeH m F W θ b x‖ ≤ 1 := by
  unfold blockCubeH
  rw [norm_mul, COst.costk_norm_eR, one_mul]; exact hb _ _

lemma bc_B_norm {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (hb : ∀ i v v', ‖b i v v'‖ ≤ 1) (c : ι → ℝ)
    (t : ℝ) : ‖bcB m F W θ b c t‖ ≤ 1 := by
  unfold bcB
  rw [norm_prod]
  exact prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => bc_H_norm m F W _ _ (hb i) _

lemma bc_G_norm {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (hb : ∀ i v v', ‖b i v v'‖ ≤ 1) (c : ι → ℝ)
    (u : Fin 3 → ℝ) : ‖bcG m F W θ b c u‖ ≤ 1 := by
  unfold bcG
  simp only [norm_mul, Complex.norm_conj]
  have h := fun t => bc_B_norm m F W θ b hb c t
  have h0 := fun t => norm_nonneg (bcB m F W θ b c t)
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (h _) (h0 _) (h _)) (h0 _) (h _)) (h0 _) (h _)

lemma bc_H_add_int (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (x : ℝ) (n : ℤ) :
    blockCubeH m F W θ b (x + n) = blockCubeH m F W θ b x := by
  unfold blockCubeH blockFcirc
  simp only [bc_fibCircDigit_add_int]

lemma bc_B_add_int {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : ι → ℝ) (t : ℝ) (n : ℤ) :
    bcB m F W θ b c (t + n) = bcB m F W θ b c t := by
  unfold bcB
  refine prod_congr rfl fun i _ => ?_
  rw [show t + n + c i = t + c i + n by ring, bc_H_add_int]

lemma bc_G_add_int {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : ι → ℝ) (u : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    bcG m F W θ b c (u + fibCastZ n) = bcG m F W θ b c u := by
  unfold bcG
  simp only [Pi.add_apply, fibCastZ]
  rw [show u 1 + (n 1 : ℝ) + (u 0 + n 0) = u 1 + u 0 + ((n 1 + n 0 : ℤ) : ℝ) by push_cast; ring,
    show u 2 + (n 2 : ℝ) + (u 0 + n 0) = u 2 + u 0 + ((n 2 + n 0 : ℤ) : ℝ) by push_cast; ring,
    bc_B_add_int, bc_B_add_int, bc_B_add_int, bc_B_add_int]

lemma bc_H_measurable (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) : Measurable (blockCubeH m F W θ b) := by
  unfold blockCubeH blockFcirc
  have hw : ∀ (f : ℕ → ℕ), Measurable fun x : ℝ => (fun t : Fin m => fibCircDigit (f t) x) :=
    fun f => Measurable.of_eval fun t => bc_fibCircDigit_measurable _
  refine Measurable.mul (COst.costk_eR_measurable.comp (measurable_const.mul ?_)) ?_
  · refine (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (f := fun x => ∑ i ∈ Icc 2 (W - m),
      F (fun t => fibCircDigit (i + t) x)) ?_
    exact Finset.measurable_sum _ fun i _ => (measurable_of_countable F).comp
      (hw fun t => i + t)
  · exact (measurable_of_countable (Function.uncurry b)).comp
      ((hw fun t => 2 + t).prodMk (hw fun t => W - m + t))

/-! ### The vertices of the moved coordinate -/

variable {R : ℕ}

lemma bc_vert_false (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (s : Fin (R + 1)) :
    bcVert c u s false = u 2 + c s := by simp [bcVert]

lemma bc_vert_true (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (s : Fin (R + 1)) :
    bcVert c u s true = u 2 + u 0 + c s := by simp [bcVert]

/-- The Fibonacci circle digits of a vertex. -/
def bcFD (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (s : Fin (R + 1)) (b : Bool) : ℕ → ℕ :=
  fun i => fibCircDigit i (bcVert c u s b)

lemma bc_FD_zero (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (s : Fin (R + 1)) (b : Bool) :
    bcFD c u s b 0 = 0 := fibCircDigit_zero _

lemma bc_FD_succ (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (s : Fin (R + 1)) (b : Bool) (j : ℕ) :
    bcFD c u s b (j + 1) = bcD c u s b j := bc_fib_digit_succ j _

/-- The score change of the vertex `(s, b)` under the translation `a`. -/
def bcDelta (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ)
    (a : Fin 3 → ℤ) (s : Fin (R + 1)) (b : Bool) : ℤ :=
  bcScoreD m F W (bcFD c (fibShift u a) s b) - bcScoreD m F W (bcFD c u s b)

/-- The block factor of the translation `a`: `∏_s e(θ_s (Δ_{s,1} - Δ_{s,0}))`. -/
def bcBlk (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : Fin (R + 1) → ℝ) (c : Fin (R + 1) → ℝ)
    (u : Fin 3 → ℝ) (a : Fin 3 → ℤ) : ℂ :=
  ∏ s, eR (θ s * ((bcDelta m F W c u a s true : ℝ) - bcDelta m F W c u a s false))

lemma bc_blk_norm (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : Fin (R + 1) → ℝ)
    (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (a : Fin 3 → ℤ) : ‖bcBlk m F W θ c u a‖ = 1 := by
  unfold bcBlk; rw [norm_prod]; exact prod_eq_one fun s _ => COst.costk_norm_eR _

lemma bc_blk_zero (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : Fin (R + 1) → ℝ)
    (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) : bcBlk m F W θ c u 0 = 1 := by
  unfold bcBlk bcDelta
  refine prod_eq_one fun s _ => ?_
  simp only [fibavg_shift_zero, sub_self, Int.cast_zero, mul_zero]
  simp [eR]

/-! ### The change of `H` -/

lemma bc_H_change {m : ℕ} (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) {δ δ' : ℕ → ℕ} (hlo : ∀ i, i < 2 + m → δ' i = δ i)
    (hhi : ∀ i, W - m ≤ i → δ' i = δ i) :
    bcHD m F W θ b δ' =
      bcHD m F W θ b δ * eR (θ * ((bcScoreD m F W δ' : ℝ) - bcScoreD m F W δ)) := by
  unfold bcHD
  have e1 : (fun t : Fin m => δ' (2 + t)) = fun t : Fin m => δ (2 + t) :=
    funext fun t => hlo _ (by have := t.isLt; omega)
  have e2 : (fun t : Fin m => δ' (W - m + t)) = fun t : Fin m => δ (W - m + t) :=
    funext fun t => hhi _ (by omega)
  rw [e1, e2, show θ * (bcScoreD m F W δ' : ℝ) =
    θ * bcScoreD m F W δ + θ * ((bcScoreD m F W δ' : ℝ) - bcScoreD m F W δ) by ring,
    COst.costk_eR_add]
  ring

/-! ### The factorization -/

/-- The conditions on the centres: data at every centre, the windows inside the word and
separated by more than `m`. -/
structure BcCentres (m W : ℕ) (p : BcPar) (K : Finset ℕ) : Prop where
  ok : ∀ k ∈ K, BcOK m p (k - 1)
  lo : ∀ k ∈ K, p.E₁ + 2 + m ≤ k
  hi : ∀ k ∈ K, k + p.E₁ + m ≤ W
  sep : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → k + 2 * p.E₁ + m ≤ k' ∨ k' + 2 * p.E₁ + m ≤ k

lemma bc_centres_sep {m W : ℕ} {p : BcPar} {K : Finset ℕ} (hK : BcCentres m W p K) :
    ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → k + 2 * p.E₁ ≤ k' ∨ k' + 2 * p.E₁ ≤ k := fun k hk k' hk' h => by
  rcases hK.sep k hk k' hk' h with h | h <;> omega

/-- Paper: cllt:blockcube. The Fibonacci digits after the joint move. -/
lemma bc_multi_fib {m W : ℕ} {p : BcPar} {K : Finset ℕ} (hK : BcCentres m W p K)
    {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ} (A : ℕ → Fin 3 → ℤ)
    (hA : ∀ k ∈ K, A k ∈ bcCls p (k - 1) c u) (s : Fin (R + 1)) (b : Bool) :
    (∀ i, (∀ k ∈ K, ¬ (k - p.E₁ ≤ i ∧ i < k + p.E₁)) →
      bcFD c (fibShift u (∑ k ∈ K, A k)) s b i = bcFD c u s b i) ∧
    (∀ k ∈ K, ∀ i, k - p.E₁ ≤ i → i < k + p.E₁ →
      bcFD c (fibShift u (∑ k ∈ K, A k)) s b i = bcFD c (fibShift u (A k)) s b i) := by
  obtain ⟨h1, h2⟩ := bc_multi A K hK.ok (bc_centres_sep hK) hA
  refine ⟨fun i hi => ?_, fun k hk i hi1 hi2 => ?_⟩
  · rcases i with _ | j
    · rw [bc_FD_zero, bc_FD_zero]
    · rw [bc_FD_succ, bc_FD_succ]
      exact h1 s b j fun k hk h => hi k hk (by have := hK.lo k hk; omega)
  · have := hK.lo k hk
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [bc_FD_succ, bc_FD_succ]
    exact h2 k hk s b j (by omega) (by omega)

lemma bc_single_fib {m W : ℕ} {p : BcPar} {K : Finset ℕ} (hK : BcCentres m W p K)
    {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ} {k : ℕ} (hk : k ∈ K) {a : Fin 3 → ℤ}
    (ha : a ∈ bcCls p (k - 1) c u) (s : Fin (R + 1)) (b : Bool) (i : ℕ)
    (hi : ¬ (k - p.E₁ ≤ i ∧ i < k + p.E₁)) : bcFD c (fibShift u a) s b i = bcFD c u s b i := by
  rcases i with _ | j
  · rw [bc_FD_zero, bc_FD_zero]
  · rw [bc_FD_succ, bc_FD_succ]
    exact bc_move_out (hK.ok k hk) ha s b j fun h => hi (by have := hK.lo k hk; omega)

/-- Paper: cllt:blockcube. The score change of the joint move is the sum of the single score
changes. -/
lemma bc_delta_sum {m : ℕ} (F : (Fin m → ℕ) → ℤ) {W : ℕ} {p : BcPar} {K : Finset ℕ}
    (hK : BcCentres m W p K) {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ} (A : ℕ → Fin 3 → ℤ)
    (hA : ∀ k ∈ K, A k ∈ bcCls p (k - 1) c u) (s : Fin (R + 1)) (b : Bool) :
    bcDelta m F W c u (∑ k ∈ K, A k) s b = ∑ k ∈ K, bcDelta m F W c u (A k) s b := by
  classical
  obtain ⟨h1, h2⟩ := bc_multi_fib hK A hA s b
  unfold bcDelta
  refine bc_score_multi F W K (fun k => k - p.E₁) (fun k => k + p.E₁) _ _ _
    (fun k hk i hi => bc_single_fib hK hk (hA k hk) s b i hi)
    (fun k hk i hi1 hi2 => h2 k hk i hi1 hi2) (fun i hi => h1 i hi)
    (fun k hk k' hk' hne j j' hj1 hj2 hj1' hj2' => ?_)
  rcases hK.sep k hk k' hk' hne with h | h <;> omega

lemma bc_FD_ends {m W : ℕ} {p : BcPar} {K : Finset ℕ} (hK : BcCentres m W p K)
    {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ} (A : ℕ → Fin 3 → ℤ)
    (hA : ∀ k ∈ K, A k ∈ bcCls p (k - 1) c u) (s : Fin (R + 1)) (b : Bool) :
    (∀ i, i < 2 + m → bcFD c (fibShift u (∑ k ∈ K, A k)) s b i = bcFD c u s b i) ∧
    (∀ i, W - m ≤ i → bcFD c (fibShift u (∑ k ∈ K, A k)) s b i = bcFD c u s b i) := by
  obtain ⟨h1, _⟩ := bc_multi_fib hK A hA s b
  refine ⟨fun i hi => h1 i fun k hk h => ?_, fun i hi => h1 i fun k hk h => ?_⟩
  · have := hK.lo k hk; omega
  · have := hK.hi k hk; omega

lemma bc_H_vert {m : ℕ} (F : (Fin m → ℕ) → ℤ) {W : ℕ} {p : BcPar} {K : Finset ℕ}
    (hK : BcCentres m W p K) (θ : Fin (R + 1) → ℝ)
    (bb : Fin (R + 1) → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} (A : ℕ → Fin 3 → ℤ) (hA : ∀ k ∈ K, A k ∈ bcCls p (k - 1) c u)
    (s : Fin (R + 1)) (b : Bool) :
    blockCubeH m F W (θ s) (bb s) (bcVert c (fibShift u (∑ k ∈ K, A k)) s b) =
      blockCubeH m F W (θ s) (bb s) (bcVert c u s b) *
        eR (θ s * ∑ k ∈ K, (bcDelta m F W c u (A k) s b : ℝ)) := by
  obtain ⟨e1, e2⟩ := bc_FD_ends hK A hA s b
  rw [bc_blockCubeH_eq, bc_blockCubeH_eq]
  have := bc_H_change F W (θ s) (bb s) e1 e2
  unfold bcFD at this
  rw [this]
  congr 3
  have h := bc_delta_sum F hK A hA s b
  unfold bcDelta at h
  unfold bcFD at h
  exact_mod_cast h

/-- Paper: cllt:blockcube. The factorization of the order-two integrand over the block moves. -/
theorem bc_G_fact {m : ℕ} (F : (Fin m → ℕ) → ℤ) {W : ℕ} {p : BcPar} {K : Finset ℕ}
    (hK : BcCentres m W p K) (θ : Fin (R + 1) → ℝ)
    (bb : Fin (R + 1) → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} (A : ℕ → Fin 3 → ℤ) (hA : ∀ k ∈ K, A k ∈ bcCls p (k - 1) c u) :
    bcG m F W θ bb c (fibShift u (∑ k ∈ K, A k)) =
      bcG m F W θ bb c u * ∏ k ∈ K, bcBlk m F W θ c u (A k) := by
  set u' := fibShift u (∑ k ∈ K, A k) with hu'
  have hco : ∀ i : Fin 3, i ≠ 2 → u' i = u i := fun i hi => by
    simp only [hu', fibShift, Finset.sum_apply]
    rw [sum_eq_zero fun k hk => bc_cls_coord (hA k hk) i hi]; simp
  have h0 := hco 0 (by decide)
  have h1 := hco 1 (by decide)
  have hBf : bcB m F W θ bb c (u' 2) = bcB m F W θ bb c (u 2) *
      ∏ s, eR (θ s * ∑ k ∈ K, (bcDelta m F W c u (A k) s false : ℝ)) := by
    unfold bcB
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    rw [← bc_vert_false, ← bc_vert_false, hu', bc_H_vert F hK θ bb A hA s false]
  have hBt : bcB m F W θ bb c (u' 2 + u' 0) = bcB m F W θ bb c (u 2 + u 0) *
      ∏ s, eR (θ s * ∑ k ∈ K, (bcDelta m F W c u (A k) s true : ℝ)) := by
    unfold bcB
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    rw [← bc_vert_true, ← bc_vert_true, hu', bc_H_vert F hK θ bb A hA s true]
  unfold bcG
  rw [hBf, hBt, h0, h1, map_mul, map_prod]
  simp only [COst.costk_conj_eR]
  have hprod : (∏ s, eR (-(θ s * ∑ k ∈ K, (bcDelta m F W c u (A k) s false : ℝ)))) *
      ∏ s, eR (θ s * ∑ k ∈ K, (bcDelta m F W c u (A k) s true : ℝ)) =
      ∏ k ∈ K, bcBlk m F W θ c u (A k) := by
    unfold bcBlk
    simp only [← COst.costk_eR_sum, ← COst.costk_eR_add]
    congr 1
    rw [Finset.sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, sum_sub_distrib]; ring
  rw [← hprod]; ring

end GelfondSarnak.LocalLaws
