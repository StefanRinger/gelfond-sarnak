import GelfondSarnak.LocalLaws.BlockCentralA
import GelfondSarnak.LocalLaws.BlockSelD

set_option autoImplicit false

/-!
# Paper, Lemma `cllt:blockcentral`, part B: the moment comparison

"By expanding powers into at most `t^j` terms and summing over the finitely many possible word
values at each place, Lemma `cllt:blockselected` gives
`|𝔼_X Z^j - 𝔼_0 (Z_t^*)^j| ≪ (C_F L)^j exp(-c(log L)^3)` `(1 ≤ j ≤ (log L)^2)`."

`bcB_moment_compare` is the finite form: if every word probability of `j` windows differs from
its circle value by at most `ε`, then the `j`-th moments differ by at most `(t 2^m H_F)^j ε`.
-/

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio
open Classical

/-! ### Expanding powers of window sums into word events -/

/-- The word of bits `U` as a word of digits. -/
def bcWord {m : ℕ} (U : Fin m → Fin 2) : Fin m → ℕ := fun s => (U s : ℕ)

lemma bcB_prod_expand {m j : ℕ} (W : Fin j → Fin m → ℕ) (hW : ∀ i s, W i s ≤ 1)
    (h : (Fin m → ℕ) → ℝ) :
    ∏ i, h (W i) = ∑ U : Fin j → Fin m → Fin 2, (∏ i, h (bcWord (U i))) *
      (if ∀ i (s : Fin m), W i s = U i s then 1 else 0) := by
  set U₀ : Fin j → Fin m → Fin 2 := fun i s => ⟨W i s, by have := hW i s; omega⟩ with hU₀
  rw [Finset.sum_eq_single U₀]
  · have h1 : ∀ i (s : Fin m), W i s = U₀ i s := fun i s => rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), mul_one]
    rfl
  · intro U _ hU
    have hn : ¬ ∀ i (s : Fin m), W i s = U i s := by
      intro hc; apply hU; funext i s; exact Fin.ext (hc i s).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- The weight `∏ (F(u_i) - μ)` of a tuple of words. -/
def bcCoef {m j : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (U : Fin j → Fin m → Fin 2) : ℝ :=
  ∏ i, ((F (bcWord (U i)) : ℝ) - μ)

/-- The event that the windows at `p + κ_i` carry the words `U_i`. -/
def BcEvent {m j t : ℕ} (p : ℕ) (κ : Fin j → Fin t) (U : Fin j → Fin m → Fin 2)
    (δ : ℕ → ℕ) : Prop :=
  ∀ i (s : Fin m), δ (p + κ i + s) = U i s

lemma bcB_pow_expand {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (p t j : ℕ) (δ : ℕ → ℕ)
    (hδ : ∀ i, δ i ≤ 1) :
    bcZd m F μ p t δ ^ j = ∑ κ : Fin j → Fin t, ∑ U : Fin j → Fin m → Fin 2,
      bcCoef F μ U * (if BcEvent p κ U δ then 1 else 0) := by
  unfold bcZd
  rw [← Fin.sum_univ_eq_sum_range (fun k => ((F (fun s : Fin m => δ (p + k + s)) : ℝ) - μ)) t,
    Fintype.sum_pow]
  refine sum_congr rfl fun κ _ => ?_
  rw [bcB_prod_expand (fun i (s : Fin m) => δ (p + κ i + s)) (fun i s => hδ _)
    (fun u => (F u : ℝ) - μ)]
  refine sum_congr rfl fun U _ => ?_
  exact congrArg₂ (· * ·) rfl (if_congr Iff.rfl rfl rfl)

/-! ### The two sides -/

lemma bcB_card_eq (ps : Bool) (X : ℝ) :
    ((blockSample ps X).card : ℝ) = (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
  have := blk_card_sample ps X
  exact_mod_cast this

lemma bcB_plawProb_eq (ps : Bool) (X : ℝ) (E : ℕ → Prop) :
    plawProb ps X E = ((blockSample ps X).card : ℝ)⁻¹ *
      ∑ n ∈ blockSample ps X, (if E n then (1 : ℝ) else 0) := by
  have h := blk_weight_sum ps X (fun n => ((if E n then (1 : ℝ) else 0 : ℝ) : ℂ))
  have h' : ∑ n ∈ Icc 1 ⌊X⌋₊, (Targets.mainSamplingWeight ps).value n *
      (if E n then (1 : ℝ) else 0) = ∑ n ∈ blockSample ps X, (if E n then (1 : ℝ) else 0) := by
    apply Complex.ofReal_injective
    push_cast
    convert h using 2
  rw [blk_plawProb_eq, bcB_card_eq, ← h', mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

/-- The sample moment as a combination of word probabilities. -/
lemma bcB_sample_moment {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (P : Polynomial ℚ) (ps : Bool)
    (X : ℝ) (p t j : ℕ) :
    ((blockSample ps X).card : ℝ)⁻¹ * ∑ n ∈ blockSample ps X,
        bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) ^ j =
      ∑ κ : Fin j → Fin t, ∑ U : Fin j → Fin m → Fin 2, bcCoef F μ U *
        plawProb ps X (fun n => ∀ i (s : Fin m),
          blockInputDigit P (fun _ _ => 0) n (p + κ i + s) = U i s) := by
  have hδ : ∀ n i, blockInputDigit P (fun _ _ => 0) n i ≤ 1 := by
    intro n i; unfold blockInputDigit; split_ifs
    · exact fibDigit_le_one _ _
    · simp
  simp only [bcB_pow_expand F μ p t j _ (hδ _), bcB_plawProb_eq, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun U _ => ?_
  refine sum_congr rfl fun n _ => ?_
  unfold BcEvent
  split_ifs <;> ring

lemma bcB_event_meas {m j t : ℕ} (p : ℕ) (κ : Fin j → Fin t) (U : Fin j → Fin m → Fin 2) :
    MeasurableSet {x : ℝ | BcEvent p κ U (fun i => fibCircDigit i x)} := by
  unfold BcEvent
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun s =>
    (fibCircDigit_measurable _) (measurableSet_singleton _)

/-- The model moment as a combination of circle-word probabilities. -/
lemma bcB_model_moment {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (p t j : ℕ) :
    ∫ x in Set.Ico (0 : ℝ) 1, bcY m F μ p t x ^ j =
      ∑ κ : Fin j → Fin t, ∑ U : Fin j → Fin m → Fin 2, bcCoef F μ U *
        (volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i (s : Fin m),
          fibCircDigit (p + κ i + s) x = U i s}).toReal := by
  have hδ : ∀ x i, fibCircDigit i x ≤ 1 := fun x i => fibCircDigit_le_one i x
  unfold bcY
  simp only [bcB_pow_expand F μ p t j _ (hδ _)]
  have hint : ∀ (κ : Fin j → Fin t) (U : Fin j → Fin m → Fin 2),
      Integrable (fun x : ℝ => bcCoef F μ U * (if BcEvent p κ U (fun i => fibCircDigit i x)
        then (1 : ℝ) else 0)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    intro κ U
    refine Integrable.const_mul ?_ _
    have : (fun x : ℝ => if BcEvent p κ U (fun i => fibCircDigit i x) then (1 : ℝ) else 0) =
        {x : ℝ | BcEvent p κ U (fun i => fibCircDigit i x)}.indicator 1 := by
      funext x; simp [Set.indicator]
    rw [this]
    exact (integrable_const 1).indicator (bcB_event_meas p κ U)
  rw [integral_finsetSum _ fun κ _ => integrable_finsetSum _ fun U _ => hint κ U]
  refine sum_congr rfl fun κ _ => ?_
  rw [integral_finsetSum _ fun U _ => hint κ U]
  refine sum_congr rfl fun U _ => ?_
  rw [integral_const_mul]
  congr 1
  have : (fun x : ℝ => if BcEvent p κ U (fun i => fibCircDigit i x) then (1 : ℝ) else 0) =
      {x : ℝ | BcEvent p κ U (fun i => fibCircDigit i x)}.indicator 1 := by
    funext x; simp [Set.indicator]
  rw [this, integral_indicator_one (bcB_event_meas p κ U), Measure.real,
    Measure.restrict_apply (bcB_event_meas p κ U)]
  congr 2
  ext x
  simp only [BcEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- `H_F = 1 + ∑_u |F(u) - μ|` bounds every `|F(u) - μ|` on bit words. -/
def bcHb {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) : ℝ :=
  1 + ∑ u : Fin m → Fin 2, |(F (bcWord u) : ℝ) - μ|

lemma bcHb_ge {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (u : Fin m → Fin 2) :
    |(F (bcWord u) : ℝ) - μ| ≤ bcHb F μ := by
  unfold bcHb
  have := Finset.single_le_sum (f := fun u : Fin m → Fin 2 => |(F (bcWord u) : ℝ) - μ|)
    (fun _ _ => abs_nonneg _) (mem_univ u)
  linarith

lemma bcHb_one {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) : 1 ≤ bcHb F μ := by
  unfold bcHb; have : 0 ≤ ∑ u : Fin m → Fin 2, |(F (bcWord u) : ℝ) - μ| :=
    sum_nonneg fun _ _ => abs_nonneg _
  linarith

lemma bcCoef_abs {m j : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (U : Fin j → Fin m → Fin 2) :
    |bcCoef F μ U| ≤ bcHb F μ ^ j := by
  unfold bcCoef
  rw [Finset.abs_prod]
  calc ∏ i, |(F (bcWord (U i)) : ℝ) - μ| ≤ ∏ _i : Fin j, bcHb F μ :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => bcHb_ge F μ (U i))
    _ = bcHb F μ ^ j := by simp

/-- Paper, proof of `cllt:blockcentral`: "By expanding powers into at most `t^j` terms and
summing over the finitely many possible word values at each place, Lemma `cllt:blockselected`
gives `|𝔼_X Z^j - 𝔼_0 (Z_t^*)^j| ≪ (C_F L)^j exp(-c(log L)^3)`." -/
theorem bcB_moment_compare {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (P : Polynomial ℚ)
    (ps : Bool) (X : ℝ) (p t j : ℕ) {ε : ℝ}
    (hsel : ∀ (κ : Fin j → Fin t) (U : Fin j → Fin m → Fin 2),
      |plawProb ps X (fun n => ∀ i (s : Fin m),
          blockInputDigit P (fun _ _ => 0) n (p + κ i + s) = U i s) -
        (volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i (s : Fin m),
          fibCircDigit (p + κ i + s) x = U i s}).toReal| ≤ ε) :
    |((blockSample ps X).card : ℝ)⁻¹ * ∑ n ∈ blockSample ps X,
        bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) ^ j -
      ∫ x in Set.Ico (0 : ℝ) 1, bcY m F μ p t x ^ j| ≤
      ((t : ℝ) * 2 ^ m * bcHb F μ) ^ j * ε := by
  rw [bcB_sample_moment, bcB_model_moment, ← sum_sub_distrib]
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ κ : Fin j → Fin t, |∑ U : Fin j → Fin m → Fin 2, bcCoef F μ U *
      (plawProb ps X (fun n => ∀ i (s : Fin m),
          blockInputDigit P (fun _ _ => 0) n (p + κ i + s) = U i s) -
        (volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i (s : Fin m),
          fibCircDigit (p + κ i + s) x = U i s}).toReal)| ≤
      ((2 : ℝ) ^ m) ^ j * (bcHb F μ ^ j * ε) := by
    intro κ
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ U : Fin j → Fin m → Fin 2, |bcCoef F μ U * (plawProb ps X (fun n => ∀ i (s : Fin m),
          blockInputDigit P (fun _ _ => 0) n (p + κ i + s) = U i s) -
        (volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i (s : Fin m),
          fibCircDigit (p + κ i + s) x = U i s}).toReal)|
        ≤ ∑ _U : Fin j → Fin m → Fin 2, bcHb F μ ^ j * ε := by
          refine sum_le_sum fun U _ => ?_
          rw [abs_mul]
          exact mul_le_mul (bcCoef_abs F μ U) (hsel κ U) (abs_nonneg _)
            (pow_nonneg (by linarith [bcHb_one F μ]) _)
      _ = ((2 : ℝ) ^ m) ^ j * (bcHb F μ ^ j * ε) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rw [Fintype.card_fin]
  calc ∑ κ : Fin j → Fin t, |∑ U : Fin j → Fin m → Fin 2, bcCoef F μ U *
      (plawProb ps X (fun n => ∀ i (s : Fin m),
          blockInputDigit P (fun _ _ => 0) n (p + κ i + s) = U i s) -
        (volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i (s : Fin m),
          fibCircDigit (p + κ i + s) x = U i s}).toReal)|
      ≤ ∑ _κ : Fin j → Fin t, ((2 : ℝ) ^ m) ^ j * (bcHb F μ ^ j * ε) := sum_le_sum fun κ _ => hb κ
    _ = ((t : ℝ) * 2 ^ m * bcHb F μ) ^ j * ε := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

end GelfondSarnak.LocalLaws
