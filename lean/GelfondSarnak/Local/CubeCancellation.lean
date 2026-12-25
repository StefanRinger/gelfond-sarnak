module

public import GelfondSarnak.Differencing.Cubes
public import GelfondSarnak.Local.WindowProduct

@[expose] public section

/-! # Exact coordinate pairing and quantitative factor cancellation -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Local

theorem conjugatePow_one (n : ℕ) : conjugatePow n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [conjugatePow, ih]

theorem conjugatePow_mul (n : ℕ) (z w : ℂ) :
    conjugatePow n (z * w) = conjugatePow n z * conjugatePow n w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [conjugatePow, ih]

theorem conjugatePow_conj (n : ℕ) (z : ℂ) :
    conjugatePow n (conj z) = conj (conjugatePow n z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [conjugatePow, ih]

theorem norm_conjugatePow (n : ℕ) (z : ℂ) : ‖conjugatePow n z‖ = ‖z‖ := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [conjugatePow] using ih

theorem norm_conjugatePow_sub (n : ℕ) (z w : ℂ) :
    ‖conjugatePow n z - conjugatePow n w‖ = ‖z - w‖ := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [conjugatePow, ← map_sub, Complex.norm_conj] using ih

theorem conjugatePow_prod {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℂ) :
    conjugatePow n (∏ i ∈ s, f i) = ∏ i ∈ s, conjugatePow n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [conjugatePow_one]
  | @insert i s hi ih => simp only [Finset.prod_insert hi, conjugatePow_mul, ih]

/-- Paper: upper and lower elimination in b:local-window.
Multiplicative differencing respects the original factorization exactly. -/
theorem complexCube_mul {a : ℕ} (f g : ℤ → ℂ) (b : Fin a → ℤ) (y : ℤ) :
    complexCube (fun x => f x * g x) b y = complexCube f b y * complexCube g b y := by
  simp only [complexCube, conjugatePow_mul, Finset.prod_mul_distrib]

/-- Paper: upper and lower elimination in b:local-window.
All original factors may be kept separate through a complete cube. -/
theorem complexCube_prod {a : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℤ → ℂ)
    (b : Fin a → ℤ) (y : ℤ) :
    complexCube (fun x => ∏ i ∈ s, f i x) b y = ∏ i ∈ s, complexCube (f i) b y := by
  simp only [complexCube, conjugatePow_prod]
  exact Finset.prod_comm

theorem norm_complexCube_eq_one {a : ℕ} (V : ℤ → ℂ) (hV : ∀ y, ‖V y‖ = 1)
    (b : Fin a → ℤ) (y : ℤ) : ‖complexCube V b y‖ = 1 := by
  simp only [complexCube, norm_prod, norm_conjugatePow, hV, Finset.prod_const_one]

/-- The face opposite one selected coordinate contains each pair once. -/
def cubeFace {a : ℕ} (i : Fin a) : Finset (Finset (Fin a)) :=
  (Finset.univ.erase i).powerset

/-- Paper: upper and lower elimination in b:local-window.
Every selected direction pairs precisely the opposite-conjugation factors. -/
theorem complexCube_pair_coordinate {a : ℕ} (V : ℤ → ℂ) (b : Fin a → ℤ)
    (y : ℤ) (i : Fin a) :
    complexCube V b y = ∏ ω ∈ cubeFace i,
      conjugatePow ω.card (V (y + ∑ j ∈ ω, b j) *
        conj (V (y + ∑ j ∈ ω, b j + b i))) := by
  unfold complexCube
  rw [← Finset.powerset_univ (α := Fin a),
    ← Finset.insert_erase (Finset.mem_univ i),
    Finset.prod_powerset_insert (by simp : i ∉ Finset.univ.erase i),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ω hω
  have hnot : i ∉ ω := by
    have hs := Finset.mem_powerset.mp hω
    exact fun hi => (by simpa using hs hi)
  rw [Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot,
    conjugatePow, conjugatePow_mul, conjugatePow_conj]
  simp only [add_assoc, add_comm, add_left_comm]

theorem cubeFace_card {a : ℕ} (i : Fin a) : (cubeFace i).card = 2 ^ (a - 1) := by
  simp [cubeFace, Finset.card_erase_of_mem]

theorem norm_unit_pair_sub_one {z w : ℂ} (hw : ‖w‖ = 1) :
    ‖z * conj w - 1‖ = ‖z - w‖ := by
  have h := Complex.mul_conj' w
  rw [hw] at h
  norm_num at h
  rw [show z * conj w - 1 = (z - w) * conj w by rw [sub_mul, h]]
  simp [norm_mul, hw]

/-- Paper: upper and lower elimination in b:local-window.
Cancellation error is the sum of the actual paired readout errors. -/
theorem norm_cube_sub_one_le_pairs {a : ℕ} (V : ℤ → ℂ) (hV : ∀ y, ‖V y‖ = 1)
    (b : Fin a → ℤ) (y : ℤ) (i : Fin a) :
    ‖complexCube V b y - 1‖ ≤ ∑ ω ∈ cubeFace i,
      ‖V (y + ∑ j ∈ ω, b j) - V (y + ∑ j ∈ ω, b j + b i)‖ := by
  rw [complexCube_pair_coordinate V b y i]
  have h := norm_prod_sub_prod_le_sum (cubeFace i)
    (fun ω => conjugatePow ω.card (V (y + ∑ j ∈ ω, b j) *
      conj (V (y + ∑ j ∈ ω, b j + b i)))) (fun _ => 1)
    (fun ω _ => by simp [norm_conjugatePow, norm_mul, hV]) (fun _ _ => by simp)
  have hn (n : ℕ) (z : ℂ) : ‖conjugatePow n z - 1‖ = ‖z - 1‖ := by
    simpa only [conjugatePow_one] using norm_conjugatePow_sub n z 1
  simpa only [Finset.prod_const_one, hn, norm_unit_pair_sub_one (hV _)] using h

/-- Paper: upper and lower elimination in b:local-window.
One direction per discarded factor cancels the entire product, with no
independence requirement on the remaining variables. -/
theorem cube_factor_cancellation {a : ℕ} {ι : Type*} (s : Finset ι)
    (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ = 1) (V : ι → ℤ → ℂ)
    (hV : ∀ i ∈ s, ∀ y, ‖V i y‖ = 1) (b : Fin a → ℤ) (y : ℤ)
    (direction : ι → Fin a) :
    ‖complexCube (fun x => R x * ∏ i ∈ s, V i x) b y - complexCube R b y‖ ≤
      ∑ i ∈ s, ∑ ω ∈ cubeFace (direction i),
        ‖V i (y + ∑ j ∈ ω, b j) - V i (y + ∑ j ∈ ω, b j + b (direction i))‖ := by
  rw [complexCube_mul, complexCube_prod,
    show complexCube R b y * (∏ i ∈ s, complexCube (V i) b y) - complexCube R b y =
      complexCube R b y * ((∏ i ∈ s, complexCube (V i) b y) - 1) by ring,
    norm_mul, norm_complexCube_eq_one R hR, one_mul]
  have h := norm_prod_sub_prod_le_sum s (fun i => complexCube (V i) b y) (fun _ => 1)
    (fun i hi => (norm_complexCube_eq_one (V i) (hV i hi) b y).le) (fun _ _ => by simp)
  simp only [Finset.prod_const_one] at h
  exact h.trans (Finset.sum_le_sum (fun i hi => norm_cube_sub_one_le_pairs (V i) (hV i hi) b y (direction i)))

end GelfondSarnak.Local
