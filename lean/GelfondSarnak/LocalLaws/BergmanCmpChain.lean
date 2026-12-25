import GelfondSarnak.LocalLaws.BergmanCmpBin
import GelfondSarnak.LocalLaws.BergmanProjection

/-!
# The model side of Lemma `cllt:bgcompare`

Paper, `pisot-laws.tex`, Section `cllt:bgmodel` and proof of Lemma `cllt:bgcompare`:

* `bgcPE N u F`: the expectation of `F` over the paths of `N` pair edges from `u` (edge
  probabilities `b_v/(λ b_u)`); `bgcPES`: from the stationary row `π`;
* `bgcc_modelExpect`: `bgModelExpect m f = 𝔼 f(∑ g_k − 2μ_*m)` (re-proved from the forward
  recursion `bgChainMass`, by peeling the last edge);
* `bgcc_extend`: stationarity, the path of `m` edges is the middle of a longer stationary path;
* `bgcc_project`: the digit and sheet law of the stationary path is `Pr_bin/5`
  (`bgModelProjection_holds`);
* `bgcc_rule`: on a path, the cost of the central edge of a successful window is the value of
  the detection rule at the digits and the sheet (`bgc_rule_chain`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ## List sums -/

theorem bgcc_list_ite_filter {α : Type} (L : List α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (L.map fun e => if p e then f e else 0).sum = ((L.filter fun e => decide (p e)).map f).sum := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases he : p e
    · simp [he, ih]
    · simp [he, ih]

theorem bgcc_list_sum_finset {α β : Type} (L : List α) (s : Finset β) (f : α → β → ℝ) :
    (L.map fun e => ∑ b ∈ s, f e b).sum = ∑ b ∈ s, (L.map fun e => f e b).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp [ih, Finset.sum_add_distrib]

theorem bgcc_list_mono {α : Type} (L : List α) {f g : α → ℝ} (h : ∀ e ∈ L, f e ≤ g e) :
    (L.map f).sum ≤ (L.map g).sum := List.sum_le_sum h

theorem bgcc_list_nonneg {α : Type} (L : List α) {f : α → ℝ} (h : ∀ e ∈ L, 0 ≤ f e) :
    0 ≤ (L.map f).sum := by
  have := List.sum_le_sum (f := fun _ => (0 : ℝ)) (g := f) h
  simpa using this

/-! ## Path expectations -/

/-- `𝔼_u F(path)` over the paths of `N` pair edges from the vertex `u`. -/
def bgcPE : ℕ → Fin 19 → (List BgPairEdge → ℝ) → ℝ
  | 0, _, F => F []
  | N + 1, u, F => (bgPairEdges.map fun e =>
      if e.u = u then bgEdgeProb e * bgcPE N e.v (fun l => F (e :: l)) else 0).sum

/-- The stationary path expectation, with an integrand that may depend on the start. -/
def bgcPESu (N : ℕ) (F : Fin 19 → List BgPairEdge → ℝ) : ℝ :=
  ∑ u : Fin 19, bgStat u * bgcPE N u (F u)

/-- The stationary path expectation. -/
def bgcPES (N : ℕ) (F : List BgPairEdge → ℝ) : ℝ := bgcPESu N fun _ => F

theorem bgcc_prob_nonneg (e : BgPairEdge) : 0 ≤ bgEdgeProb e := by
  have h := bgModelChain_holds.1
  unfold bgEdgeProb
  have := h e.u
  have := h e.v
  positivity

theorem bgcc_row_sum (u : Fin 19) :
    (bgPairEdges.map fun e => if e.u = u then bgEdgeProb e else 0).sum = 1 := by
  rw [bgcc_list_ite_filter]
  exact bgModelChain_holds.2.2.1 u

theorem bgcPE_congr {N : ℕ} {u : Fin 19} {F G : List BgPairEdge → ℝ}
    (h : ∀ l, BgcConsec u l → l.length = N → F l = G l) : bgcPE N u F = bgcPE N u G := by
  induction N generalizing u F G with
  | zero => exact h [] trivial rfl
  | succ N ih =>
    simp only [bgcPE]
    congr 1
    refine List.map_congr_left fun e he => ?_
    split_ifs with heu
    · rw [ih fun l hl hlen => h (e :: l) ⟨he, heu, hl⟩ (by simp [hlen])]
    · rfl

theorem bgcPE_mono {N : ℕ} {u : Fin 19} {F G : List BgPairEdge → ℝ}
    (h : ∀ l, BgcConsec u l → l.length = N → F l ≤ G l) : bgcPE N u F ≤ bgcPE N u G := by
  induction N generalizing u F G with
  | zero => exact h [] trivial rfl
  | succ N ih =>
    simp only [bgcPE]
    refine bgcc_list_mono _ fun e he => ?_
    split_ifs with heu
    · exact mul_le_mul_of_nonneg_left (ih fun l hl hlen => h (e :: l) ⟨he, heu, hl⟩
        (by simp [hlen])) (bgcc_prob_nonneg e)
    · exact le_rfl

theorem bgcPE_zero (N : ℕ) (u : Fin 19) : bgcPE N u (fun _ => 0) = 0 := by
  induction N generalizing u with
  | zero => rfl
  | succ N ih => simp [bgcPE, ih]

theorem bgcPE_add (N : ℕ) (u : Fin 19) (F G : List BgPairEdge → ℝ) :
    bgcPE N u (fun l => F l + G l) = bgcPE N u F + bgcPE N u G := by
  induction N generalizing u F G with
  | zero => rfl
  | succ N ih =>
    simp only [bgcPE]
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    split_ifs
    · rw [ih]; ring
    · ring

theorem bgcPE_smul (N : ℕ) (u : Fin 19) (c : ℝ) (F : List BgPairEdge → ℝ) :
    bgcPE N u (fun l => c * F l) = c * bgcPE N u F := by
  induction N generalizing u F with
  | zero => rfl
  | succ N ih =>
    simp only [bgcPE]
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    split_ifs
    · rw [ih]; ring
    · ring

theorem bgcPE_sub (N : ℕ) (u : Fin 19) (F G : List BgPairEdge → ℝ) :
    bgcPE N u (fun l => F l - G l) = bgcPE N u F - bgcPE N u G := by
  have := bgcPE_add N u F (fun l => -1 * G l)
  rw [bgcPE_smul] at this
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  rw [this]

theorem bgcPE_const (N : ℕ) (u : Fin 19) (c : ℝ) : bgcPE N u (fun _ => c) = c := by
  induction N generalizing u with
  | zero => rfl
  | succ N ih =>
    simp only [bgcPE, ih]
    have := bgcc_row_sum u
    calc (bgPairEdges.map fun e => if e.u = u then bgEdgeProb e * c else 0).sum =
        (bgPairEdges.map fun e => c * (if e.u = u then bgEdgeProb e else 0)).sum := by
          congr 1; refine List.map_congr_left fun e _ => ?_; split_ifs <;> ring
      _ = c := by rw [List.sum_map_mul_left, this, mul_one]

theorem bgcPE_finset_sum {β : Type} (N : ℕ) (u : Fin 19) (s : Finset β)
    (F : β → List BgPairEdge → ℝ) :
    bgcPE N u (fun l => ∑ b ∈ s, F b l) = ∑ b ∈ s, bgcPE N u (F b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bgcPE_zero]
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    rw [bgcPE_add, ih]

theorem bgcPE_list_sum {α : Type} (N : ℕ) (u : Fin 19) (L : List α)
    (F : α → List BgPairEdge → ℝ) :
    bgcPE N u (fun l => (L.map fun a => F a l).sum) = (L.map fun a => bgcPE N u (F a)).sum := by
  induction L with
  | nil => simp [bgcPE_zero]
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; rw [bgcPE_add, ih]

theorem bgcPE_abs (N : ℕ) (u : Fin 19) (F : List BgPairEdge → ℝ) :
    |bgcPE N u F| ≤ bgcPE N u (fun l => |F l|) := by
  rw [abs_le]
  constructor
  · have := bgcPE_mono (N := N) (u := u) (F := fun l => -|F l|) (G := F)
      fun l _ _ => neg_abs_le (F l)
    have h2 := bgcPE_smul N u (-1) (fun l => |F l|)
    simp only [neg_one_mul] at h2
    linarith
  · exact bgcPE_mono fun l _ _ => le_abs_self (F l)

theorem bgcPESu_mono {N : ℕ} {F G : Fin 19 → List BgPairEdge → ℝ}
    (h : ∀ u l, BgcConsec u l → l.length = N → F u l ≤ G u l) : bgcPESu N F ≤ bgcPESu N G := by
  unfold bgcPESu
  have hs := bgModelChain_holds.2.2.2.1
  exact Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (bgcPE_mono (h u)) (hs u).le

theorem bgcPESu_const (N : ℕ) (c : ℝ) : bgcPESu N (fun _ _ => c) = c := by
  unfold bgcPESu
  simp only [bgcPE_const, ← Finset.sum_mul, bgModelChain_holds.2.2.2.2.1, one_mul]

theorem bgcPESu_sub (N : ℕ) (F G : Fin 19 → List BgPairEdge → ℝ) :
    bgcPESu N (fun u l => F u l - G u l) = bgcPESu N F - bgcPESu N G := by
  unfold bgcPESu
  simp only [bgcPE_sub, mul_sub, Finset.sum_sub_distrib]

theorem bgcPESu_add (N : ℕ) (F G : Fin 19 → List BgPairEdge → ℝ) :
    bgcPESu N (fun u l => F u l + G u l) = bgcPESu N F + bgcPESu N G := by
  unfold bgcPESu
  simp only [bgcPE_add, mul_add, Finset.sum_add_distrib]

theorem bgcPESu_smul (N : ℕ) (c : ℝ) (F : Fin 19 → List BgPairEdge → ℝ) :
    bgcPESu N (fun u l => c * F u l) = c * bgcPESu N F := by
  unfold bgcPESu
  simp only [bgcPE_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

theorem bgcPESu_finset_sum {β : Type} (N : ℕ) (s : Finset β) (F : β → Fin 19 → List BgPairEdge → ℝ) :
    bgcPESu N (fun u l => ∑ b ∈ s, F b u l) = ∑ b ∈ s, bgcPESu N (F b) := by
  unfold bgcPESu
  simp only [bgcPE_finset_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem bgcPESu_abs (N : ℕ) (F : Fin 19 → List BgPairEdge → ℝ) :
    |bgcPESu N F| ≤ bgcPESu N (fun u l => |F u l|) := by
  unfold bgcPESu
  have hs := bgModelChain_holds.2.2.2.1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_of_pos (hs u)]
  exact mul_le_mul_of_nonneg_left (bgcPE_abs N u (F u)) (hs u).le

/-! ## The last edge and `bgModelExpect` -/

theorem bgcc_endV_append (u : Fin 19) (l : List BgPairEdge) (e : BgPairEdge) :
    bgcEndV u (l ++ [e]) = e.v := by
  induction l generalizing u with
  | nil => rfl
  | cons e' l ih => exact ih e'.v

/-- Peeling the last edge. -/
theorem bgcc_peel_last (N : ℕ) (u : Fin 19) (F : List BgPairEdge → ℝ) :
    bgcPE (N + 1) u F = bgcPE N u (fun l => (bgPairEdges.map fun e =>
      if e.u = bgcEndV u l then bgEdgeProb e * F (l ++ [e]) else 0).sum) := by
  induction N generalizing u F with
  | zero => rfl
  | succ N ih =>
    rw [bgcPE]
    conv_rhs => rw [bgcPE]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    split_ifs
    · rw [ih]; rfl
    · rfl

/-- The total cost of a path. -/
def bgcCost (l : List BgPairEdge) : ℕ := (l.map BgPairEdge.cost).sum

theorem bgcc_edge_cost_le (e : BgPairEdge) : e.cost ≤ 4 := by
  unfold BgPairEdge.cost; split_ifs <;> omega

theorem bgcc_cost_le (l : List BgPairEdge) : bgcCost l ≤ 4 * l.length := by
  induction l with
  | nil => simp [bgcCost]
  | cons e l ih =>
    simp only [bgcCost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := bgcc_edge_cost_le e
    omega

theorem bgcc_cost_append (l : List BgPairEdge) (e : BgPairEdge) :
    bgcCost (l ++ [e]) = bgcCost l + e.cost := by
  simp [bgcCost]

/-- The joint mass of (end vertex, total cost) of the stationary path. -/
def bgcMass (m : ℕ) (v : Fin 19) (c : ℕ) : ℝ :=
  bgcPESu m fun u l => if bgcEndV u l = v ∧ bgcCost l = c then 1 else 0

theorem bgcc_mass_eq (m : ℕ) : ∀ v c, bgcMass m v c = bgChainMass m v c := by
  induction m with
  | zero =>
    intro v c
    unfold bgcMass bgcPESu
    simp only [bgcPE, bgcEndV, bgcCost, List.map_nil, List.sum_nil, bgChainMass]
    by_cases hc : c = 0
    · subst hc
      simp only [and_true, mul_ite, mul_one, mul_zero, if_true]
      rw [Finset.sum_ite_eq']; simp
    · simp only [show ¬ (0 = c) from fun h => hc h.symm, and_false, if_false, mul_zero,
        Finset.sum_const_zero, hc]
  | succ m ih =>
    intro v c
    unfold bgcMass bgcPESu
    simp only [bgChainMass]
    have hinner : ∀ u, bgcPE (m + 1) u (fun l => if bgcEndV u l = v ∧ bgcCost l = c then 1 else 0) =
        (bgPairEdges.map fun e => if e.v = v ∧ e.cost ≤ c then bgEdgeProb e *
          bgcPE m u (fun l => if bgcEndV u l = e.u ∧ bgcCost l = c - e.cost then 1 else 0)
          else 0).sum := by
      intro u
      rw [bgcc_peel_last]
      rw [show (bgPairEdges.map fun e => if e.v = v ∧ e.cost ≤ c then bgEdgeProb e *
          bgcPE m u (fun l => if bgcEndV u l = e.u ∧ bgcCost l = c - e.cost then 1 else 0) else 0) =
          bgPairEdges.map fun e => bgcPE m u (fun l => if e.v = v ∧ e.cost ≤ c then bgEdgeProb e *
            (if bgcEndV u l = e.u ∧ bgcCost l = c - e.cost then 1 else 0) else 0) from
        List.map_congr_left fun e _ => by
          split_ifs
          · rw [bgcPE_smul]
          · rw [bgcPE_zero]]
      rw [← bgcPE_list_sum]
      refine bgcPE_congr fun l _ _ => ?_
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rw [bgcc_endV_append, bgcc_cost_append]
      by_cases h1 : e.v = v ∧ e.cost ≤ c
      · rw [if_pos h1]
        by_cases h2 : e.u = bgcEndV u l
        · rw [if_pos h2]
          by_cases h3 : bgcCost l + e.cost = c
          · rw [if_pos ⟨h1.1, h3⟩, if_pos ⟨h2.symm, by omega⟩]
          · rw [if_neg (fun h => h3 h.2),
              if_neg (fun h => h3 (by have := h.2; have := h1.2; omega))]
        · rw [if_neg h2, if_neg (fun h => h2 h.1.symm)]; ring
      · rw [if_neg h1]
        split_ifs with h2 h3
        · exact absurd ⟨h3.1, by omega⟩ h1
        · ring
        · rfl
    simp only [hinner]
    rw [show (∑ u : Fin 19, bgStat u * (bgPairEdges.map fun e => if e.v = v ∧ e.cost ≤ c then
        bgEdgeProb e * bgcPE m u (fun l => if bgcEndV u l = e.u ∧ bgcCost l = c - e.cost then 1
          else 0) else 0).sum) =
        (bgPairEdges.map fun e => ∑ u : Fin 19, bgStat u * (if e.v = v ∧ e.cost ≤ c then
          bgEdgeProb e * bgcPE m u (fun l => if bgcEndV u l = e.u ∧ bgcCost l = c - e.cost then 1
            else 0) else 0)).sum by
      rw [bgcc_list_sum_finset]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← List.sum_map_mul_left]]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    split_ifs with h1
    · rw [← ih e.u (c - e.cost)]
      unfold bgcMass bgcPESu
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    · simp

/-- `bgModelExpect m f = 𝔼 f(∑_{k<m} g_k − 2μ_*m)` over the stationary path of `m` edges. -/
theorem bgcc_modelExpect (m : ℕ) (f : ℝ → ℝ) :
    bgModelExpect m f = bgcPES m (fun l => f ((bgcCost l : ℝ) - 2 * bgMu * m)) := by
  unfold bgModelExpect
  have h1 : ∀ v c, bgChainMass m v c * f ((c : ℝ) - 2 * bgMu * m) =
      bgcPESu m (fun u l => f ((c : ℝ) - 2 * bgMu * m) *
        (if bgcEndV u l = v ∧ bgcCost l = c then 1 else 0)) := by
    intro v c
    rw [← bgcc_mass_eq, bgcPESu_smul]; unfold bgcMass; ring
  simp_rw [h1]
  rw [show (∑ v : Fin 19, ∑ c ∈ Finset.range (4 * m + 1), bgcPESu m (fun u l =>
      f ((c : ℝ) - 2 * bgMu * m) * (if bgcEndV u l = v ∧ bgcCost l = c then 1 else 0))) =
      bgcPESu m (fun u l => ∑ v : Fin 19, ∑ c ∈ Finset.range (4 * m + 1),
        f ((c : ℝ) - 2 * bgMu * m) * (if bgcEndV u l = v ∧ bgcCost l = c then 1 else 0)) by
    rw [bgcPESu_finset_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [bgcPESu_finset_sum]]
  unfold bgcPES bgcPESu
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  refine bgcPE_congr fun l _ hlen => ?_
  dsimp only
  rw [Finset.sum_eq_single (bgcEndV u l)]
  · rw [Finset.sum_eq_single (bgcCost l)]
    · simp
    · intro c _ hc; rw [if_neg (fun h => hc h.2.symm)]; ring
    · intro hc
      exfalso; apply hc
      rw [Finset.mem_range]
      have := bgcc_cost_le l
      omega
  · intro v _ hv
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg (fun h => hv h.1.symm)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Stationary extension -/

/-- One stationary step: `∑_u π_u ∑_{e : u → v} p(e) H(v) = ∑_v π_v H(v)`. -/
theorem bgcc_stat_step (H : Fin 19 → ℝ) :
    ∑ u : Fin 19, bgStat u * (bgPairEdges.map fun e =>
      if e.u = u then bgEdgeProb e * H e.v else 0).sum = ∑ v : Fin 19, bgStat v * H v := by
  have h1 : ∀ u : Fin 19, bgStat u * (bgPairEdges.map fun e =>
      if e.u = u then bgEdgeProb e * H e.v else 0).sum =
      (bgPairEdges.map fun e => if e.u = u then bgStat e.u * bgEdgeProb e * H e.v else 0).sum := by
    intro u
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    split_ifs with h
    · rw [h]; ring
    · ring
  simp only [h1]
  rw [← bgcc_list_sum_finset]
  have h2 : ∀ e : BgPairEdge, (∑ u : Fin 19, if e.u = u then bgStat e.u * bgEdgeProb e * H e.v
      else 0) = ∑ v : Fin 19, if e.v = v then bgStat e.u * bgEdgeProb e * H v else 0 := by
    intro e
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  simp only [h2]
  rw [bgcc_list_sum_finset]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hst := bgModelChain_holds.2.2.2.2.2 v
  rw [← bgcc_list_ite_filter] at hst
  rw [← hst, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  split_ifs with h
  · rfl
  · ring

theorem bgcc_extend_left (a N : ℕ) (F : List BgPairEdge → ℝ) :
    bgcPES (a + N) (fun l => F (l.drop a)) = bgcPES N F := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + N = (a + N) + 1 by omega]
    unfold bgcPES bgcPESu at ih ⊢
    simp only [bgcPE, List.drop_succ_cons]
    rw [bgcc_stat_step (fun v => bgcPE (a + N) v (fun l => F (l.drop a))), ih]

theorem bgcc_extend_right (N b : ℕ) (u : Fin 19) (F : List BgPairEdge → ℝ) :
    bgcPE (N + b) u (fun l => F (l.take N)) = bgcPE N u F := by
  induction N generalizing u F with
  | zero => simp [bgcPE_const, bgcPE]
  | succ N ih =>
    rw [show N + 1 + b = (N + b) + 1 by omega]
    simp only [bgcPE, List.take_succ_cons]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    split_ifs
    · rw [ih e.v (fun l => F (e :: l))]
    · rfl

/-- Paper: `cllt:bgmodel`, stationarity: the path of `m` edges is the middle part of a
stationary path of `a + m + b` edges. -/
theorem bgcc_extend (a m b : ℕ) (F : List BgPairEdge → ℝ) :
    bgcPES m F = bgcPES (a + m + b) (fun l => F ((l.drop a).take m)) := by
  rw [add_assoc, bgcc_extend_left a (m + b) (fun l => F (l.take m))]
  unfold bgcPES bgcPESu
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [bgcc_extend_right]

/-! ## Projection to the digits and the sheet -/

/-- The digit word of a word of digit pairs. -/
def bgcFlat (w : List (Bool × Bool)) : List Bool := w.flatMap fun zz => [zz.1, zz.2]

theorem bgcc_edgeZ_cons (e : BgPairEdge) (l : List BgPairEdge) :
    bgcEdgeZ (e :: l) = e.z₁ :: e.z₂ :: bgcEdgeZ l := by
  simp [bgcEdgeZ]

theorem bgcc_flat_cons (zz : Bool × Bool) (w : List (Bool × Bool)) :
    bgcFlat (zz :: w) = zz.1 :: zz.2 :: bgcFlat w := by
  simp [bgcFlat]

theorem bgcc_proj_pe (N : ℕ) (u : Fin 19) (H : List Bool → ℝ) :
    bgcPE N u (fun l => H (bgcEdgeZ l)) =
      ∑ w ∈ bgcLen N, bgPairPathWeight u w * H (bgcFlat w) := by
  induction N generalizing u H with
  | zero => simp [bgcPE, bgcLen_sum_zero, bgPairPathWeight, bgcFlat, bgcEdgeZ]
  | succ N ih =>
    have hPW : ∀ (z z' : Bool) (w : List (Bool × Bool)), bgPairPathWeight u ((z, z') :: w) =
        (bgPairEdges.map fun e => if e.u = u ∧ e.z₁ = z ∧ e.z₂ = z' then
          bgEdgeProb e * bgPairPathWeight e.v w else 0).sum := by
      intro z z' w
      rw [bgcc_list_ite_filter]; rfl
    have hL : bgcPE (N + 1) u (fun l => H (bgcEdgeZ l)) =
        (bgPairEdges.map fun e => if e.u = u then bgEdgeProb e *
          ∑ w ∈ bgcLen N, bgPairPathWeight e.v w * H (e.z₁ :: e.z₂ :: bgcFlat w) else 0).sum := by
      simp only [bgcPE, bgcc_edgeZ_cons]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rw [ih e.v (fun ws => H (e.z₁ :: e.z₂ :: ws))]
    have hR : ∑ w ∈ bgcLen (N + 1), bgPairPathWeight u w * H (bgcFlat w) =
        ∑ z : Bool, ∑ z' : Bool, ∑ w ∈ bgcLen N, (bgPairEdges.map fun e =>
          if e.u = u ∧ e.z₁ = z ∧ e.z₂ = z' then
            bgEdgeProb e * bgPairPathWeight e.v w * H (z :: z' :: bgcFlat w) else 0).sum := by
      rw [bgcLen_sum_succ, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ =>
        Finset.sum_congr rfl fun w _ => ?_
      rw [hPW, bgcc_flat_cons, ← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      split_ifs <;> ring
    rw [hL, hR]
    simp only [← bgcc_list_sum_finset]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    by_cases heu : e.u = u
    · rw [if_pos heu, Finset.sum_eq_single e.z₁, Finset.sum_eq_single e.z₂]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [if_pos ⟨heu, rfl, rfl⟩]; ring
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg (fun h => hz' h.2.2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg (fun h => hz h.2.1.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg heu]
      symm
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ =>
        Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg (fun h => heu h.1)]

theorem bgcc_flat_sum (N : ℕ) (G : List Bool → ℝ) :
    ∑ w ∈ bgcLen N, G (bgcFlat w) = ∑ ws ∈ bgcLen (2 * N), G ws := by
  induction N generalizing G with
  | zero => simp [bgcLen_sum_zero, bgcFlat]
  | succ N ih =>
    rw [bgcLen_sum_succ, Fintype.sum_prod_type, show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
      bgcLen_sum_succ]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [bgcLen_sum_succ]
    refine Finset.sum_congr rfl fun z' _ => ?_
    simp only [bgcc_flat_cons]
    exact ih (fun ws => G (z :: z' :: ws))

/-- Paper: `cllt:bgmodel`, "Projection of the chain": the stationary path of `N` pair edges,
read through its digits and its initial sheet, has the law `Pr_bin/5`
(`bgModelProjection_holds`). -/
theorem bgcc_project (N : ℕ) (Ψ : List Bool → ZMod 5 → ℝ) :
    bgcPESu N (fun u l => Ψ (bgcEdgeZ l) (bgSheet (bgPairState u))) =
      ∑ ws ∈ bgcLen (2 * N), ∑ σ : ZMod 5, bgcPB ws / 5 * Ψ ws σ := by
  unfold bgcPESu
  have e1 : ∀ u : Fin 19, bgStat u * bgcPE N u (fun l => Ψ (bgcEdgeZ l) (bgSheet (bgPairState u))) =
      ∑ w ∈ bgcLen N, bgStat u * (bgPairPathWeight u w * Ψ (bgcFlat w) (bgSheet (bgPairState u))) := by
    intro u
    rw [bgcc_proj_pe N u (fun ws => Ψ ws (bgSheet (bgPairState u))), Finset.mul_sum]
  simp only [e1]
  rw [Finset.sum_comm]
  have key : ∀ w : List (Bool × Bool), (∑ u : Fin 19, bgStat u * (bgPairPathWeight u w *
      Ψ (bgcFlat w) (bgSheet (bgPairState u)))) =
      ∑ σ : ZMod 5, bgcPB (bgcFlat w) / 5 * Ψ (bgcFlat w) σ := by
    intro w
    have hproj : ∀ σ : ZMod 5, (∑ u : Fin 19, if bgSheet (bgPairState u) = σ then
        bgStat u * bgPairPathWeight u w else 0) = bgcPB (bgcFlat w) / 5 := by
      intro σ
      have h0 := bgModelProjection_holds false σ w
      have h1 := bgModelProjection_holds true σ w
      unfold bgcPB bgcFlat
      rw [add_div, ← h0, ← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hs : bgSheet (bgPairState u) = σ
      · rw [if_pos hs]
        cases hx : (bgPairState u).i0
        · simp [hs]
        · simp [hs]
      · simp [hs]
    have hr : ∑ σ : ZMod 5, bgcPB (bgcFlat w) / 5 * Ψ (bgcFlat w) σ =
        ∑ σ : ZMod 5, ∑ u : Fin 19, (if bgSheet (bgPairState u) = σ then
          bgStat u * bgPairPathWeight u w else 0) * Ψ (bgcFlat w) σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← hproj σ, Finset.sum_mul]
    rw [hr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (bgSheet (bgPairState u))]
    · rw [if_pos rfl]; ring
    · intro σ _ hσ; rw [if_neg (fun h => hσ h.symm)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [key]
  exact bgcc_flat_sum N (fun ws => ∑ σ : ZMod 5, bgcPB ws / 5 * Ψ ws σ)

/-! ## The detection rule along a path -/

theorem bgcc_consec_append (u : Fin 19) (l1 l2 : List BgPairEdge) :
    BgcConsec u (l1 ++ l2) ↔ BgcConsec u l1 ∧ BgcConsec (bgcEndV u l1) l2 := by
  induction l1 generalizing u with
  | nil => simp [BgcConsec, bgcEndV]
  | cons e l1 ih =>
    simp only [List.cons_append, BgcConsec, bgcEndV, ih]
    tauto

theorem bgcc_edgeZ_append (l1 l2 : List BgPairEdge) :
    bgcEdgeZ (l1 ++ l2) = bgcEdgeZ l1 ++ bgcEdgeZ l2 := by
  simp [bgcEdgeZ]

theorem bgcc_edgeZ_take (l : List BgPairEdge) (k : ℕ) :
    bgcEdgeZ (l.take k) = (bgcEdgeZ l).take (2 * k) := by
  induction l generalizing k with
  | nil => simp [bgcEdgeZ]
  | cons e l ih =>
    cases k with
    | zero => simp [bgcEdgeZ]
    | succ k =>
      rw [List.take_succ_cons, bgcc_edgeZ_cons, bgcc_edgeZ_cons, ih,
        show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.take_succ_cons, List.take_succ_cons]

theorem bgcc_edgeZ_drop (l : List BgPairEdge) (k : ℕ) :
    bgcEdgeZ (l.drop k) = (bgcEdgeZ l).drop (2 * k) := by
  induction l generalizing k with
  | nil => simp [bgcEdgeZ]
  | cons e l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.drop_succ_cons, bgcc_edgeZ_cons, ih,
        show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.drop_succ_cons, List.drop_succ_cons]

/-- The value of the detection rule for the window of `2R` digits starting at the pair `k`,
with the sheet obtained from `σ` and the digits above the window. -/
def bgcRW (R : ℕ) (ws : List Bool) (σ : ZMod 5) (k : ℕ) : ℕ :=
  bgcRule R ((ws.drop (2 * k)).take (2 * R)) (bgSheetRec σ (ws.take (2 * k)))

/-- Paper: `cllt:bgcompare`, proof, on the model chain: on success of the window of the edges
`k, …, k + R − 1` of a stationary path, the cost of its central edge `k + R/2` is the value of
the rule at the digits and the initial sheet. -/
theorem bgcc_rule {R : ℕ} (hR : Even R) (hR2 : 2 ≤ R) {u : Fin 19} {l : List BgPairEdge}
    (hl : BgcConsec u l) {k : ℕ} (hk : k + R ≤ l.length)
    (hsucc : BgcSucc R (((bgcEdgeZ l).drop (2 * k)).take (2 * R))) :
    (l.getD (k + R / 2) bgcDefEdge).cost = bgcRW R (bgcEdgeZ l) (bgSheet (bgPairState u)) k := by
  have hsplit := List.take_append_drop k l
  rw [← hsplit] at hl
  obtain ⟨hl1, hl2⟩ := (bgcc_consec_append u _ _).mp hl
  have hsplit2 := List.take_append_drop R (l.drop k)
  rw [← hsplit2] at hl2
  obtain ⟨hlw, -⟩ := (bgcc_consec_append _ _ _).mp hl2
  have hlen : ((l.drop k).take R).length = R := by simp; omega
  have hzw : bgcEdgeZ ((l.drop k).take R) = ((bgcEdgeZ l).drop (2 * k)).take (2 * R) := by
    rw [bgcc_edgeZ_take, bgcc_edgeZ_drop]
  rw [← hzw] at hsucc
  have hrule := bgc_rule_chain hR hlw hlen hsucc
  have hsheet : bgSheet (bgPairState (bgcEndV u (l.take k))) =
      bgSheetRec (bgSheet (bgPairState u)) ((bgcEdgeZ l).take (2 * k)) := by
    have hrun := bgc_consec_run (l.take k) u hl1
    rw [bgc_sheet_dRun _ _ _ hrun, bgc_map_fst_zip _ _ (by rw [bgcEdgeZ_length, bgcEdgePR_length]),
      bgcc_edgeZ_take]
  rw [hsheet, hzw] at hrule
  unfold bgcRW
  rw [hrule, bgc_getD_drop_take _ _ _ _ _ (by omega)]

/-! ## The per-tuple comparison on the model side -/

/-- The normalized centred cost `(g − 2μ_*)/3`. -/
def bgcG3 (x : ℝ) : ℝ := (x - 2 * bgMu) / 3

theorem bgcc_mu_bounds : 1 ≤ 2 * bgMu ∧ 2 * bgMu ≤ 3 := by
  unfold bgMu
  have h5 : √5 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5' : 0 ≤ √5 := Real.sqrt_nonneg 5
  constructor <;> linarith

theorem bgcG3_abs {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) : |bgcG3 x| ≤ 1 := by
  unfold bgcG3
  have := bgcc_mu_bounds
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num), abs_le]
  constructor <;> linarith

theorem bgcc_rule_le (R : ℕ) (ws : List Bool) (σ : ZMod 5) (k : ℕ) : bgcRW R ws σ k ≤ 4 := by
  unfold bgcRW bgcRule
  split_ifs
  · unfold bgcPairCost bgcBit; split_ifs <;> omega
  · omega

theorem bgcc_prod_abs_le {j : ℕ} (x : Fin j → ℝ) (hx : ∀ i, |x i| ≤ 1) : |∏ i, x i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hx i)

/-- Paper: `cllt:bgcompare`, proof, model side: for a tuple `t` of pair indices of the model
chain, the product of the normalized costs has the expectation of the rule function under the
law `Pr_bin/5` of digits and sheet, up to twice the failure probabilities of the windows. -/
theorem bgcc_tuple {R m j : ℕ} (hR : Even R) (hR2 : 2 ≤ R) (t : Fin j → ℕ) (ht : ∀ i, t i < m) :
    |bgcPES m (fun l => ∏ i, bgcG3 ((l.getD (t i) bgcDefEdge).cost)) -
        ∑ ws ∈ bgcLen (2 * (R / 2 + m + (R / 2 - 1))), ∑ σ : ZMod 5,
          bgcPB ws / 5 * ∏ i, bgcG3 (bgcRW R ws σ (t i))| ≤
      2 * j * (2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1)) := by
  set a := R / 2
  set N := a + m + (a - 1)
  have hN : ∀ i, t i + R ≤ N := by
    intro i; have := ht i; obtain ⟨r, hr⟩ := hR; simp only [N, a]; omega
  rw [bgcc_extend a m (a - 1)]
  have hget : ∀ (l : List BgPairEdge) (i : Fin j),
      ((l.drop a).take m).getD (t i) bgcDefEdge = l.getD (a + t i) bgcDefEdge :=
    fun l i => bgc_getD_drop_take _ _ _ _ _ (ht i)
  simp only [hget]
  rw [← bgcc_project N (fun ws σ => ∏ i, bgcG3 (bgcRW R ws σ (t i)))]
  unfold bgcPES
  rw [← bgcPESu_sub]
  refine (bgcPESu_abs _ _).trans ?_
  have hfail : ∀ i, bgcPESu N (fun _ l => bgcFailInd R (((bgcEdgeZ l).drop (2 * t i)).take (2 * R))) ≤
      2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1) := by
    intro i
    have := bgcc_project N (fun ws _ => bgcFailInd R ((ws.drop (2 * t i)).take (2 * R)))
    rw [this]
    have hs : ∀ ws : List Bool, ∑ σ : ZMod 5, bgcPB ws / 5 *
        bgcFailInd R ((ws.drop (2 * t i)).take (2 * R)) =
        bgcPB ws * bgcFailInd R ((ws.drop (2 * t i)).take (2 * R)) := by
      intro ws
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
    simp only [hs]
    exact bgcb_fail_stat hR (by have := hN i; omega)
  calc bgcPESu N (fun u l => |∏ i, bgcG3 ((l.getD (a + t i) bgcDefEdge).cost) -
        ∏ i, bgcG3 (bgcRW R (bgcEdgeZ l) (bgSheet (bgPairState u)) (t i))|) ≤
      bgcPESu N (fun _ l => ∑ i, 2 * bgcFailInd R (((bgcEdgeZ l).drop (2 * t i)).take (2 * R))) := by
        refine bgcPESu_mono fun u l hl hlen => ?_
        by_cases hall : ∀ i, BgcSucc R (((bgcEdgeZ l).drop (2 * t i)).take (2 * R))
        · have : ∀ i, (l.getD (a + t i) bgcDefEdge).cost =
              bgcRW R (bgcEdgeZ l) (bgSheet (bgPairState u)) (t i) := by
            intro i
            rw [add_comm]
            exact bgcc_rule hR hR2 hl (by rw [hlen]; exact hN i) (hall i)
          simp only [this, sub_self, abs_zero]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (bgcFailInd_nonneg _ _)
        · push_neg at hall
          obtain ⟨i0, hi0⟩ := hall
          have h1 : |∏ i, bgcG3 ((l.getD (a + t i) bgcDefEdge).cost)| ≤ 1 :=
            bgcc_prod_abs_le _ fun i => bgcG3_abs (Nat.cast_nonneg _)
              (by exact_mod_cast bgcc_edge_cost_le _)
          have h2 : |∏ i, bgcG3 (bgcRW R (bgcEdgeZ l) (bgSheet (bgPairState u)) (t i))| ≤ 1 :=
            bgcc_prod_abs_le _ fun i => bgcG3_abs (Nat.cast_nonneg _)
              (by exact_mod_cast bgcc_rule_le _ _ _ _)
          have h3 : 2 ≤ ∑ i, 2 * bgcFailInd R (((bgcEdgeZ l).drop (2 * t i)).take (2 * R)) := by
            have : 2 * bgcFailInd R (((bgcEdgeZ l).drop (2 * t i0)).take (2 * R)) = 2 := by
              unfold bgcFailInd; rw [if_neg hi0]; norm_num
            calc (2 : ℝ) = 2 * bgcFailInd R (((bgcEdgeZ l).drop (2 * t i0)).take (2 * R)) :=
                  this.symm
              _ ≤ _ := Finset.single_le_sum (f := fun i =>
                  2 * bgcFailInd R (((bgcEdgeZ l).drop (2 * t i)).take (2 * R)))
                  (fun i _ => mul_nonneg (by norm_num) (bgcFailInd_nonneg _ _)) (Finset.mem_univ i0)
          calc _ ≤ |∏ i, bgcG3 ((l.getD (a + t i) bgcDefEdge).cost)| +
                |∏ i, bgcG3 (bgcRW R (bgcEdgeZ l) (bgSheet (bgPairState u)) (t i))| :=
                abs_sub _ _
            _ ≤ 2 := by linarith
            _ ≤ _ := h3
    _ = ∑ i, 2 * bgcPESu N (fun _ l => bgcFailInd R (((bgcEdgeZ l).drop (2 * t i)).take (2 * R))) := by
        rw [bgcPESu_finset_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bgcPESu_smul]
    _ ≤ ∑ _i : Fin j, 2 * (2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1)) :=
        Finset.sum_le_sum fun i _ => by linarith [hfail i]
    _ = 2 * j * (2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end GelfondSarnak.LocalLaws
