import GelfondSarnak.PisotNumeration.COstKCirc
import GelfondSarnak.PisotNumeration.COstMarkov
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import GelfondSarnak.PisotNumeration.CCubeCos

/-!
# Marked Ostrowski cube: measurability and Haar counting

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`. The integrands of `𝒜(c)` and
all events of the proof are functions of finitely many cell indices `U_N(x)` of affine images
of the variables, hence measurable; under Haar measure each level-`N` cell has mass in
`[1/(2q_N), 2/q_N]`.

* `costk_cellIndex_measurable`, `costk_circDigit_measurable`, `costk_Z_measurable`;
* `costk_meas_of_cells`: events depending on finitely many cell indices are measurable;
* `costk_eR_add`, `costk_conj_eR`: the additive character;
* `costk_vol_cells_le`, `costk_vol_cells_ge`: Haar mass of a set of level-`N` cells.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Measurability -/

lemma costk_inCell_measurable (h u : ℕ) : MeasurableSet {x : ℝ | inCell a h u x} := by
  have : {x : ℝ | inCell a h u x} =
      ⋃ n : ℤ, (fun x : ℝ => x - alpha a * u - n) ⁻¹' J a h (cflag a h u) := by
    ext x; simp [inCell]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_Ico.preimage (by fun_prop)

lemma costk_cellIndex_measurable (hb : Bounded a A) (h : ℕ) : Measurable (cellIndex a h) := by
  refine measurable_to_countable' fun u => ?_
  by_cases hu : u < q a h
  · have : cellIndex a h ⁻¹' {u} = {x | inCell a h u x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx; rw [← hx]; exact (cost_cellIndex_spec hb h x).2
      · intro hx; exact cost_cellIndex_eq hb hu hx
    rw [this]; exact costk_inCell_measurable h u
  · have : cellIndex a h ⁻¹' {u} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hx; exact hu (hx ▸ (cost_cellIndex_spec hb h x).1)
    rw [this]; exact MeasurableSet.empty

lemma costk_circDigit_measurable (hb : Bounded a A) (i : ℕ) : Measurable (circDigit a i) :=
  measurable_from_top.comp (costk_cellIndex_measurable hb (i + 1))

lemma costk_Z_measurable (hb : Bounded a A) (h : ℕ) :
    Measurable fun x : ℝ => (costcZ a h x : ℝ) := by
  have : Measurable fun x : ℝ => costcZ a h x := by
    unfold costcZ
    exact Finset.measurable_sum _ fun i _ => costk_circDigit_measurable hb i
  exact measurable_from_top.comp this

/-- Events determined by finitely many cell indices of measurable real functions are
measurable. -/
lemma costk_meas_of_cells (hb : Bounded a A) {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    (h : ℕ) {X : M → Ω → ℝ} (hX : ∀ m, Measurable (X m)) (P : (M → ℕ) → Prop) :
    MeasurableSet {ω | P fun m => cellIndex a h (X m ω)} := by
  have hm : Measurable fun ω => fun m => cellIndex a h (X m ω) :=
    measurable_pi_iff.mpr fun m => (costk_cellIndex_measurable hb h).comp (hX m)
  exact hm (Set.to_countable _).measurableSet

/-- Functions of finitely many cell indices are measurable. -/
lemma costk_measurable_of_cells (hb : Bounded a A) {Ω M β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Fintype M] (h : ℕ) {X : M → Ω → ℝ} (hX : ∀ m, Measurable (X m))
    (F : (M → ℕ) → β) : Measurable fun ω => F fun m => cellIndex a h (X m ω) := by
  have hm : Measurable fun ω => fun m => cellIndex a h (X m ω) :=
    measurable_pi_iff.mpr fun m => (costk_cellIndex_measurable hb h).comp (hX m)
  exact (measurable_of_countable F).comp hm

/-! ### The additive character -/

lemma costk_eR_add (s t : ℝ) : eR (s + t) = eR s * eR t := by
  unfold eR; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma costk_conj_eR (t : ℝ) : (starRingEnd ℂ) (eR t) = eR (-t) := by
  unfold eR
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma costk_eR_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eR (∑ i ∈ s, f i) = ∏ i ∈ s, eR (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eR]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, costk_eR_add, ih]

lemma costk_norm_eR (t : ℝ) : ‖eR t‖ = 1 := ccube_norm_eR t

lemma costk_eR_measurable : Measurable eR := by
  unfold eR; fun_prop

/-! ### Haar mass of cells -/

lemma costk_wordEvent_eq_cell (hb : Bounded a A) {N v : ℕ} (hv : v < q a N) :
    wordEvent a N v = {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x = v} := by
  ext x
  simp only [wordEvent, Set.mem_ofPred_eq]
  rw [cost_wordEvent_iff hb hv]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨h0, cost_cellIndex_eq hb hv h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨h0, h1 ▸ (cost_cellIndex_spec hb N x).2⟩

lemma costk_vol_cell_le (hb : Bounded a A) {N v : ℕ} (hv : v < q a N) :
    volume (wordEvent a N v) ≤ ENNReal.ofReal (2 / q a N) := by
  rw [cost_wordEvent_volume hb hv]; exact ENNReal.ofReal_le_ofReal (cost_Jlen_le hb N _)

lemma costk_vol_cell_ge (hb : Bounded a A) {N v : ℕ} (hv : v < q a N) :
    ENNReal.ofReal (1 / (2 * q a N)) ≤ volume (wordEvent a N v) := by
  rw [cost_wordEvent_volume hb hv]
  exact ENNReal.ofReal_le_ofReal (cost_Jlen_ge hb N (cost_cflag_le _ _))

/-- The Haar mass of the points whose level-`N` cell index lies in `𝒱`. -/
lemma costk_vol_cells_eq (hb : Bounded a A) (N : ℕ) (𝒱 : Finset ℕ) :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒱} =
      ∑ v ∈ 𝒱.filter (· < q a N), volume (wordEvent a N v) := by
  have : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒱} =
      ⋃ v ∈ 𝒱.filter (· < q a N), wordEvent a N v := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨_, ⟨h1, (cost_cellIndex_spec hb N x).1⟩, ?_⟩
      rw [costk_wordEvent_eq_cell hb (cost_cellIndex_spec hb N x).1]; exact ⟨h0, rfl⟩
    · rintro ⟨v, ⟨hv, hvq⟩, hx⟩
      rw [costk_wordEvent_eq_cell hb hvq] at hx
      exact ⟨hx.1, hx.2 ▸ hv⟩
  rw [this, measure_biUnion_finset]
  · intro v hv v' hv' hne
    exact cost_wordEvent_disjoint hb (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2 hne
  · intro v hv; exact cost_wordEvent_measurable hb (Finset.mem_filter.mp hv).2

lemma costk_vol_cells_le (hb : Bounded a A) (N : ℕ) (𝒱 : Finset ℕ) :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒱} ≤
      ENNReal.ofReal (2 / q a N * (𝒱.filter (· < q a N)).card) := by
  rw [costk_vol_cells_eq hb]
  calc ∑ v ∈ 𝒱.filter (· < q a N), volume (wordEvent a N v)
      ≤ ∑ v ∈ 𝒱.filter (· < q a N), ENNReal.ofReal (2 / q a N) :=
        sum_le_sum fun v hv => costk_vol_cell_le hb (Finset.mem_filter.mp hv).2
    _ = ENNReal.ofReal (2 / q a N * (𝒱.filter (· < q a N)).card) := by
        rw [sum_const, nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]

lemma costk_vol_cells_ge (hb : Bounded a A) (N : ℕ) (𝒱 : Finset ℕ) :
    ENNReal.ofReal (1 / (2 * q a N) * (𝒱.filter (· < q a N)).card) ≤
      volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒱} := by
  rw [costk_vol_cells_eq hb]
  calc ENNReal.ofReal (1 / (2 * q a N) * (𝒱.filter (· < q a N)).card)
      = ∑ v ∈ 𝒱.filter (· < q a N), ENNReal.ofReal (1 / (2 * q a N)) := by
        rw [sum_const, nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ∑ v ∈ 𝒱.filter (· < q a N), volume (wordEvent a N v) :=
        sum_le_sum fun v hv => costk_vol_cell_ge hb (Finset.mem_filter.mp hv).2

end GelfondSarnak.PisotNumeration.COst
