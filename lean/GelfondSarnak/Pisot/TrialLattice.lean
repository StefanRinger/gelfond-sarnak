import GelfondSarnak.Pisot.TrialFrame
import GelfondSarnak.Pisot.TrialCut

/-!
# Lattice displacements and norm bounds (Appendix E, proof of Lemma `d:pisot-trial`)

"A displacement in `ℤ[β]` with small conjugates moves the physical point by nearly an integer
vector; a displacement of small real size moves it by a small vector."

* `lattice_coords`: for `λ ∈ ℤ[β]` with all nonreal conjugates of size `≤ ε'`, the integer
  coordinates `c'` of `λ` satisfy `|p(λ)_j − c'_j| ≤ E ε'`.
* `conj_pow_small`: `|σ(β)|^G` is uniformly small for large `G` and `σ ≠ id`.
* `conj_valK_le`: the conjugates of digit-word values are uniformly bounded.
* `physPoint_abs_le`, `Amul_iterate_abs_le`: linear bounds.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A displacement in `ℤ[β]` with small nonreal conjugates is nearly an integer vector on the
torus. -/
theorem lattice_coords : ∃ E : ℝ, 0 < E ∧ ∀ (lam : Fld β),
    ((lam : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) → ∀ ε' : ℝ, 0 ≤ ε' →
    (∀ σ : Emb β, σ ≠ realEmb β → ‖σ lam‖ ≤ ε') →
    ∃ c' : Fin (dimP β) → ℤ, ((lam : Fld β) : ℝ) = ∑ k, (c' k : ℝ) * β ^ (k : ℕ) ∧
      ∀ j, |physPoint β (lam : ℝ) j - c' j| ≤ E * ε' := by
  classical
  refine ⟨1 + ∑ j : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β j)‖, by positivity, ?_⟩
  intro lam hlam ε' h0 hε'
  obtain ⟨c', hc'⟩ := exists_int_coords hlam
  refine ⟨c', hc', fun j => ?_⟩
  have hof : ofCoords β c' = lam := by
    apply Subtype.val_injective
    show ((ofCoords β c' : Fld β) : ℝ) = (lam : ℝ)
    rw [coe_ofCoords, ← hc']
  set l : Fin (dimP β) → ℝ := physPoint β (lam : ℝ) + fun k => ((-c' k : ℤ) : ℝ) with hl
  have hlj : l j = physPoint β (lam : ℝ) j - c' j := by
    simp only [hl, Pi.add_apply]; push_cast; ring
  have hconj : ∀ σ : Emb β, conjF β σ l = if σ = realEmb β then 0 else -σ lam := by
    intro σ
    split_ifs with h
    · subst h
      rw [conjF_realEmb, hl, phys_lift, hc']
      push_cast
      simp [Finset.sum_neg_distrib]
    · rw [hl, conjF_lift σ h]
      have : ofCoords β (fun k => -c' k) = -ofCoords β c' := by
        unfold ofCoords; push_cast; simp [Finset.sum_neg_distrib, neg_mul]
      rw [this, map_neg, hof]
  have hsum := coord_eq_sum_conjF l j
  have hbound : ‖((l j : ℝ) : ℂ)‖ ≤ ∑ σ : Emb β, (if σ = realEmb β then 0 else
      ε' * ‖σ (dualB β j)‖) := by
    rw [hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [hconj σ]
    split_ifs with h
    · simp
    · rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hε' σ h) (norm_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, hlj] at hbound
  refine hbound.trans ?_
  have h1 : ∑ σ : Emb β, (if σ = realEmb β then 0 else ε' * ‖σ (dualB β j)‖) ≤
      ε' * ∑ σ : Emb β, ‖σ (dualB β j)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs
    · exact mul_nonneg h0 (norm_nonneg _)
    · exact le_rfl
  have h2 : ∑ σ : Emb β, ‖σ (dualB β j)‖ ≤
      1 + ∑ j : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β j)‖ := by
    have := Finset.single_le_sum (f := fun j : Fin (dimP β) => ∑ σ : Emb β, ‖σ (dualB β j)‖)
      (fun j _ => Finset.sum_nonneg fun σ _ => norm_nonneg _) (Finset.mem_univ j)
    linarith
  calc _ ≤ ε' * ∑ σ : Emb β, ‖σ (dualB β j)‖ := h1
    _ ≤ ε' * (1 + ∑ j : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β j)‖) :=
        mul_le_mul_of_nonneg_left h2 h0
    _ = _ := by ring

/-- Uniform smallness of `|σ(β)|^G` over the nonreal embeddings. -/
theorem conj_pow_small (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) :
    ∃ G₀ : ℕ, ∀ G, G₀ ≤ G → ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (gen β)‖ ^ G ≤ ε := by
  have h : ∀ᶠ G in Filter.atTop, ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (gen β)‖ ^ G ≤ ε := by
    rw [Filter.eventually_all]
    intro σ
    by_cases hσ : σ = realEmb β
    · exact Filter.Eventually.of_forall fun _ h => absurd hσ h
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (norm_emb_gen_lt_one hP σ hσ)
      filter_upwards [ht.eventually (ge_mem_nhds hε)] with G hG _ using hG
  obtain ⟨G₀, hG₀⟩ := Filter.eventually_atTop.1 h
  exact ⟨G₀, hG₀⟩

/-- The conjugates of digit-word values are uniformly bounded. -/
theorem conj_valK_le (hP : IsPisot β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : Emb β, σ ≠ realEmb β →
    ∀ w : List (Dig β), ‖σ (PisotFrame.valK (β := β) w)‖ ≤ C := by
  refine ⟨∑ σ : Emb β, |(⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun σ hσ w => ?_⟩
  have h1 := norm_emb_hornerK_le hP σ hσ (l := (w.map Fin.val).reverse) (by
    intro d hd
    rw [List.mem_reverse, List.mem_map] at hd
    obtain ⟨a, -, rfl⟩ := hd
    exact Nat.lt_succ_iff.1 a.2)
  refine (h1.trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun σ : Emb β => |(⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)

/-- `|p(t)_k| ≤ E|t|`. -/
theorem physPoint_abs_le : ∃ E : ℝ, 0 < E ∧ ∀ (t : ℝ) (k : Fin (dimP β)),
    |physPoint β t k| ≤ E * |t| := by
  refine ⟨1 + ∑ k : Fin (dimP β), |eta β k|, by positivity, fun t k => ?_⟩
  unfold physPoint
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := Finset.single_le_sum (f := fun k : Fin (dimP β) => |eta β k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  linarith

/-- `‖A^n l‖_∞ ≤ A₀^n ‖l‖_∞`. -/
theorem Amul_iterate_abs_le : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (l : Fin (dimP β) → ℝ) (r : ℝ),
    (∀ k, |l k| ≤ r) → ∀ j, |(Amul^[n] l) j| ≤ A₀ ^ n * r := by
  set A₀ : ℝ := 1 + ∑ i : Fin (dimP β), ∑ k : Fin (dimP β), |(compCol k i : ℝ)| with hA₀
  have hS : 0 ≤ ∑ i : Fin (dimP β), ∑ k : Fin (dimP β), |(compCol k i : ℝ)| := by positivity
  refine ⟨A₀, by linarith, ?_⟩
  intro n
  induction n with
  | zero => intro l r hl j; simpa using hl j
  | succ n ih =>
    intro l r hl j
    rw [Function.iterate_succ_apply']
    have hl' := ih l r hl
    have hr : 0 ≤ r := (abs_nonneg _).trans (hl j)
    have hcol : ∑ k : Fin (dimP β), |(compCol k j : ℝ)| ≤ A₀ := by
      have := Finset.single_le_sum
        (f := fun i : Fin (dimP β) => ∑ k : Fin (dimP β), |(compCol k i : ℝ)|)
        (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    unfold Amul
    calc |∑ k, (compCol k j : ℝ) * (Amul^[n] l) k|
        ≤ ∑ k, |(compCol k j : ℝ)| * (A₀ ^ n * r) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hl' k) (abs_nonneg _)
      _ = (∑ k, |(compCol k j : ℝ)|) * (A₀ ^ n * r) := by rw [Finset.sum_mul]
      _ ≤ A₀ * (A₀ ^ n * r) := mul_le_mul_of_nonneg_right hcol (by positivity)
      _ = A₀ ^ (n + 1) * r := by ring

end

end GelfondSarnak.Pisot
