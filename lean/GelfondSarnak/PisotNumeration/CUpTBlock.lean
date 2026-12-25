import GelfondSarnak.PisotNumeration.CUpLeafElimination
import GelfondSarnak.Probability.DrawProducts
import GelfondSarnak.Probability.Support
import GelfondSarnak.Probability.Pushforward

/-!
# One leaf block of shifted Cauchy–Schwarz steps with coordinate-indexed laws

Paper: c:upper-tree, "Cancellation and marginal laws". The one-leaf cancellation
`cup_upper_leaf_elimination` is restated with the draw laws indexed by `Fin a` and the
independent pair law `FiniteLaw.independent`, and pushforwards of the laws are pulled back
to their original coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Stability GelfondSarnak.Local
open scoped BigOperators
open Classical

/-- Independent laws of coordinates which are pushforwards along coordinate maps. -/
theorem cupT_independent_pull {α β : Type*} [Fintype α] [Fintype β] :
    ∀ {a : ℕ} (p : Fin a → FiniteLaw α) (q : Fin a → FiniteLaw β) (g : Fin a → α → β)
      (_hq : ∀ j (f : β → ℝ), (q j).real f = (p j).real (fun x => f (g j x)))
      (F : (Fin a → β) → ℝ),
      (FiniteLaw.independent q).real F =
        (FiniteLaw.independent p).real (fun v => F (fun j => g j (v j)))
  | 0, p, q, g, _, F => by
    have h1 : ∀ v : Fin 0 → β, v = Fin.elim0 := fun _ => Subsingleton.elim _ _
    have h2 : ∀ v : Fin 0 → α, (fun j => g j (v j)) = (Fin.elim0 : Fin 0 → β) :=
      fun _ => Subsingleton.elim _ _
    have hF : F = fun _ => F Fin.elim0 := by funext v; rw [h1 v]
    rw [hF]
    simp only [FiniteLaw.real_const]
  | a + 1, p, q, g, hq, F => by
    rw [FiniteLaw.independent_cons_real, FiniteLaw.independent_cons_real, hq 0]
    congr 1
    funext x
    rw [cupT_independent_pull (fun j => p j.succ) (fun j => q j.succ) (fun j => g j.succ)
      (fun j f => hq j.succ f)]
    congr 1
    funext v
    congr 1
    funext j
    refine Fin.cases rfl (fun j => rfl) j

/-- The pair law of a pushforward. -/
theorem cupT_prod_map_real {α β : Type*} [Fintype α] [Fintype β] (p : FiniteLaw α) (g : α → β)
    (f : β × β → ℝ) :
    ((p.map g).prod (p.map g)).real f = (p.prod p).real (fun x => f (g x.1, g x.2)) := by
  rw [FiniteLaw.prod_real, FiniteLaw.map_real, FiniteLaw.prod_real]
  congr 1; funext x
  rw [FiniteLaw.map_real]

/-- Pull back the independent pair law of pushforward laws. -/
theorem cupT_independent_pairs_map {α β : Type*} [Fintype α] [Fintype β] {a : ℕ}
    (μ : Fin a → FiniteLaw α) (g : Fin a → α → β) (F : (Fin a → β × β) → ℝ) :
    (FiniteLaw.independent (fun j => ((μ j).map (g j)).prod ((μ j).map (g j)))).real F =
      (FiniteLaw.independent (fun j => (μ j).prod (μ j))).real
        (fun v => F (fun j => (g j (v j).1, g j (v j).2))) :=
  cupT_independent_pull _ _ (fun j (x : α × α) => (g j x.1, g j x.2))
    (fun j f => cupT_prod_map_real (μ j) (g j) f) F

/-- Support of the independent pair law. -/
theorem cupT_independent_pairs_support {α : Type*} [Fintype α] {a : ℕ}
    (μ : Fin a → FiniteLaw α) (v : Fin a → α × α)
    (hv : (FiniteLaw.independent (fun j => (μ j).prod (μ j))).weight v ≠ 0) (j : Fin a) :
    (μ j).weight (v j).1 ≠ 0 ∧ (μ j).weight (v j).2 ≠ 0 := by
  have h := FiniteLaw.independent_weight_ne_zero _ v hv j
  change (μ j).weight (v j).1 * (μ j).weight (v j).2 ≠ 0 at h
  exact ⟨(mul_ne_zero_iff.mp h).1, (mul_ne_zero_iff.mp h).2⟩

/-- The one-leaf cancellation with the laws of a nonempty list, in independent form, with a
grid denominator for every factor. -/
theorem cupT_block_list {Ω : Type*} [Fintype Ω] {κ : Type*}
    {d B L s : ℕ} (hLpos : 0 < L) (hB : 0 < B) (R : κ → ℕ) (hR : ∀ i, 4 ≤ R i)
    (hL : ∀ i, R i ^ 6 * B ≤ L)
    (hs : 1 ≤ s) (future : FiniteLaw Ω) (ps : List (FiniteLaw (Fin B))) (hps : ps ≠ [])
    (A : ℤ) (hmargin : |(A : ℝ)| + ((ps.length : ℝ) + 1) * B ≤ L)
    (assigned : Finset κ) (Rt : Ω → ℤ → ℂ) (hRt : ∀ ω y, ‖Rt ω y‖ ≤ 1)
    (f : κ → (Fin d → ℝ) → ℂ) (hgrid : ∀ i ∈ assigned, CUpGridFunction d (R i) (f i))
    (hunit : ∀ i ∈ assigned, ∀ y, ‖f i y‖ = 1)
    (phase : κ → Ω → ℤ → Fin d → ℝ) (c v : κ → Ω → Fin d → ℝ)
    (g : κ → Ω → Fin d → Polynomial ℝ) (hgdeg : ∀ i ∈ assigned, ∀ ω m, (g i ω m).natDegree ≤ s)
    (hform : ∀ i ∈ assigned, ∀ ω (y : ℤ), |(y : ℝ)| ≤ 3 * L →
      ∃ n : Fin d → ℤ, ∀ m, phase i ω y m = c i ω m + v i ω m * (y : ℝ) +
        (g i ω m).eval (y : ℝ) + n m)
    (hg : ∀ i ∈ assigned, ∀ ω m (y : ℝ), |y| ≤ 3 * L →
      |(g i ω m).eval y| ≤ 1 / (R i : ℝ) ^ 10)
    (σ : κ → ℝ) (hσ : ∀ i, 1 / (R i : ℝ) ≤ σ i) (hσone : ∀ i, σ i ≤ 1)
    (direction : κ → Fin ps.length)
    (hreturn : ∀ w : Fin ps.length → Fin B × Fin B,
      (∀ j, (ps.get j).weight (w j).1 ≠ 0 ∧ (ps.get j).weight (w j).2 ≠ 0) →
      ∀ i ∈ assigned, ∀ ω m,
      circleNorm ((drawDifference (w (direction i)) : ℝ) * v i ω m) ≤ σ i / R i) :
    letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun y => Rt ω y *
      ∏ i ∈ assigned, f i (phase i ω y)))‖ ^ (2 ^ ps.length) ≤
      (FiniteLaw.independent (fun j : Fin ps.length => (ps.get j).prod (ps.get j))).real
        (fun w => (FiniteLaw.uniform (Fin L)).real (fun n =>
          ‖future.complex (fun ω => complexCube (Rt ω) (fun j => drawDifference (w j))
            (A + n.val))‖)) +
      (∑ i ∈ assigned, (2 : ℝ) ^ (ps.length - 1) *
        (2 * (d * (80 * ((s : ℝ) + 1) * σ i)))) + vdError ps.length B L := by
  letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  cases ps with
  | nil => exact absurd rfl hps
  | cons p ps' =>
    have h : ‖future.complex (fun ω => intervalMean A L (fun y => Rt ω y *
        ∏ i ∈ assigned, f i (phase i ω y)))‖ ^ (2 ^ (p :: ps').length) ≤
        (drawProductLaw (p :: ps')).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
          ‖future.complex (fun ω => complexCube (Rt ω) (drawVector t) (A + n.val))‖)) +
        (∑ i ∈ assigned, (2 : ℝ) ^ ((p :: ps').length - 1) *
          (2 * (d * (80 * ((s : ℝ) + 1) * σ i)))) + vdError (p :: ps').length B L := by
      apply future_vanDerCorput_remove_factors_of_retained_bound hLpos future p ps' A
        assigned Rt hRt (fun i ω y => f i (phase i ω y)) (fun i hi ω y => hunit i hi _)
        direction
      intro t ht ω i hi face hface
      let r : ℤ := A + ∑ j ∈ face, drawVector t j
      have hret : ∀ m, circleNorm ((drawVector t (direction i) : ℝ) * v i ω m) ≤ σ i / R i := by
        intro m
        rw [drawVector_eq_pairVector]
        exact hreturn (drawPairVector t)
          (fun j => drawProductLaw_coordinate_support _ t ht j) i hi ω m
      have hp := cup_grid_value_stability_average (hR i) hB (hL i) hs (hgrid i hi)
        (fun y => (hunit i hi y).le) (phase i ω) (c i ω) (v i ω) (g i ω) (hgdeg i hi ω)
        (hform i hi ω) (hg i hi ω) r (drawVector t (direction i))
        (upper_cube_translation_margin A hmargin t face) (drawVector_abs_le t (direction i))
        (hσ i) (hσone i) hret
      convert hp using 1
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      simp only [r, add_assoc, add_left_comm, add_comm]
    have hconv := drawProductLaw_eq_independent_real (p :: ps')
      (fun w => (FiniteLaw.uniform (Fin L)).real (fun n =>
          ‖future.complex (fun ω => complexCube (Rt ω) (fun j => drawDifference (w j))
            (A + n.val))‖))
    have hvec : (fun t : DrawSamples B (p :: ps').length => (FiniteLaw.uniform (Fin L)).real
        (fun n => ‖future.complex (fun ω => complexCube (Rt ω) (drawVector t) (A + n.val))‖)) =
        (fun t => (fun w : Fin (p :: ps').length → Fin B × Fin B =>
          (FiniteLaw.uniform (Fin L)).real (fun n =>
          ‖future.complex (fun ω => complexCube (Rt ω) (fun j => drawDifference (w j))
            (A + n.val))‖)) (drawPairVector t)) := by
      funext t; rw [drawVector_eq_pairVector]
    rw [hvec, hconv] at h
    exact h

/-- Transport along an equality of lengths. -/
theorem cupT_independent_cast {α : Type*} [Fintype α] {n a : ℕ} (h : n = a)
    (μ' : Fin n → FiniteLaw α) (μ : Fin a → FiniteLaw α)
    (hμ : ∀ j, μ' j = μ (Fin.cast h j)) (F : (Fin a → α) → ℝ) :
    (FiniteLaw.independent μ').real (fun w => F (fun j => w (Fin.cast h.symm j))) =
      (FiniteLaw.independent μ).real F := by
  subst h
  have : μ' = μ := funext hμ
  subst this
  rfl

theorem cupT_complexCube_cast {n a : ℕ} (h : n = a) (V : ℤ → ℂ) (b : Fin n → ℤ) (y : ℤ) :
    complexCube V b y = complexCube V (fun j : Fin a => b (Fin.cast h.symm j)) y := by
  subst h; rfl

/-- Paper: c:upper-tree, one leaf of shifted Cauchy–Schwarz cancellation with `a ≥ 1`
directions whose laws are indexed by `Fin a`, and a grid denominator `R i` for every factor. -/
theorem cupT_block_elimination {Ω : Type*} [Fintype Ω] {κ : Type*}
    {d a B L s : ℕ} (ha : 0 < a) (hLpos : 0 < L) (hB : 0 < B) (R : κ → ℕ) (hR : ∀ i, 4 ≤ R i)
    (hL : ∀ i, R i ^ 6 * B ≤ L) (hs : 1 ≤ s) (future : FiniteLaw Ω)
    (μ : Fin a → FiniteLaw (Fin B))
    (A : ℤ) (hmargin : |(A : ℝ)| + ((a : ℝ) + 1) * B ≤ L)
    (assigned : Finset κ) (Rt : Ω → ℤ → ℂ) (hRt : ∀ ω y, ‖Rt ω y‖ ≤ 1)
    (f : κ → (Fin d → ℝ) → ℂ) (hgrid : ∀ i ∈ assigned, CUpGridFunction d (R i) (f i))
    (hunit : ∀ i ∈ assigned, ∀ y, ‖f i y‖ = 1)
    (phase : κ → Ω → ℤ → Fin d → ℝ) (c v : κ → Ω → Fin d → ℝ)
    (g : κ → Ω → Fin d → Polynomial ℝ) (hgdeg : ∀ i ∈ assigned, ∀ ω m, (g i ω m).natDegree ≤ s)
    (hform : ∀ i ∈ assigned, ∀ ω (y : ℤ), |(y : ℝ)| ≤ 3 * L →
      ∃ n : Fin d → ℤ, ∀ m, phase i ω y m = c i ω m + v i ω m * (y : ℝ) +
        (g i ω m).eval (y : ℝ) + n m)
    (hg : ∀ i ∈ assigned, ∀ ω m (y : ℝ), |y| ≤ 3 * L →
      |(g i ω m).eval y| ≤ 1 / (R i : ℝ) ^ 10)
    (σ : κ → ℝ) (hσ : ∀ i, 1 / (R i : ℝ) ≤ σ i) (hσone : ∀ i, σ i ≤ 1)
    (direction : κ → Fin a)
    (hreturn : ∀ w : Fin a → Fin B × Fin B,
      (∀ j, (μ j).weight (w j).1 ≠ 0 ∧ (μ j).weight (w j).2 ≠ 0) →
      ∀ i ∈ assigned, ∀ ω m,
      circleNorm ((drawDifference (w (direction i)) : ℝ) * v i ω m) ≤ σ i / R i) :
    letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun y => Rt ω y *
      ∏ i ∈ assigned, f i (phase i ω y)))‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun j : Fin a => (μ j).prod (μ j))).real
        (fun w => (FiniteLaw.uniform (Fin L)).real (fun n =>
          ‖future.complex (fun ω => complexCube (Rt ω) (fun j => drawDifference (w j))
            (A + n.val))‖)) +
      (∑ i ∈ assigned, (2 : ℝ) ^ (a - 1) *
        (2 * (d * (80 * ((s : ℝ) + 1) * σ i)))) + vdError a B L := by
  letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  set ps := List.ofFn μ with hps_def
  have hlen : ps.length = a := List.length_ofFn
  have hps : ps ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [hlen] at this; simp at this; omega
  have hget : ∀ j : Fin ps.length, ps.get j = μ (Fin.cast hlen j) := by
    intro j; simp only [ps, List.get_ofFn]
  have h := cupT_block_list hLpos hB R hR hL hs future ps hps A (by rw [hlen]; exact hmargin)
    assigned Rt hRt f hgrid hunit phase c v g hgdeg hform hg σ hσ hσone
    (fun i => Fin.cast hlen.symm (direction i)) (by
      intro w hw i hi ω m
      have := hreturn (fun j => w (Fin.cast hlen.symm j)) (fun j => by
        have h1 := hw (Fin.cast hlen.symm j)
        rw [hget] at h1
        simpa using h1) i hi ω m
      simpa using this)
  have e1 : (2 : ℕ) ^ ps.length = 2 ^ a := by rw [hlen]
  have e2 : vdError ps.length B L = vdError a B L := by rw [hlen]
  have e3 : ps.length - 1 = a - 1 := by rw [hlen]
  rw [e1, e2, e3] at h
  have hcube : ∀ w : Fin ps.length → Fin B × Fin B,
      (FiniteLaw.uniform (Fin L)).real (fun n => ‖future.complex (fun ω =>
        complexCube (Rt ω) (fun j => drawDifference (w j)) (A + n.val))‖) =
      (fun w' : Fin a → Fin B × Fin B => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (Rt ω) (fun j => drawDifference (w' j))
          (A + n.val))‖)) (fun j => w (Fin.cast hlen.symm j)) := by
    intro w
    simp only
    congr 1; funext n; congr 2; funext ω
    exact cupT_complexCube_cast hlen _ _ _
  simp_rw [hcube] at h
  have hfin := cupT_independent_cast hlen (fun j : Fin ps.length => (ps.get j).prod (ps.get j))
    (fun j => (μ j).prod (μ j)) (fun j => by rw [hget])
    (fun w' => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (Rt ω) (fun j => drawDifference (w' j))
          (A + n.val))‖))
  rw [← hfin]
  exact h

end GelfondSarnak.PisotNumeration
