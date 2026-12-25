import GelfondSarnak.Morphic.TileMeans

/-!
# Contraction of the active tile means

Paper, d:tile-frequencies: "The normalized tile means therefore have a common limit." For
a window predicate `Q` of length `K ≥ 1` let `q_m(c)` be the number of `Q`-windows inside
the tile `U_m(c)` divided by `L_m(c)`. Every active letter occurs in `σ(a)` for every active
`a`, and active tiles have comparable lengths, so `q_{m+1}(a)` is an average of the
`q_m(c)` in which the smallest and the largest value both carry weight at least
`θ = G^{-2}`, up to the passive children and crossing windows (`ε_m(a)`). Hence the
oscillation of the active means contracts, and it tends to zero once the passive ratio
does (`tendsto_activeOsc`).
-/

set_option autoImplicit false

open Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-- A recursive inequality with a contraction factor below one forces convergence to zero. -/
theorem tendsto_zero_of_contraction {x e : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx0 : ∀ m, 0 ≤ x m) (hx1 : ∀ m, x m ≤ 1) (hstep : ∀ m, x (m + 1) ≤ r * x m + e m)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * (1 - r) / 2 := by
    have : 0 < 1 - r := by linarith
    positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp he _ hδ
  have hind : ∀ k, x (M + k) ≤ r ^ k + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero]
      linarith [hx1 M]
    | succ k ih =>
      have h1 := hstep (M + k)
      have h2 : e (M + k) ≤ ε * (1 - r) / 2 := by
        have := hM (M + k) (by omega)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le
      rw [show M + (k + 1) = M + k + 1 by omega]
      calc x (M + k + 1) ≤ r * x (M + k) + e (M + k) := h1
        _ ≤ r * (r ^ k + ε / 2) + ε * (1 - r) / 2 := by gcongr
        _ = r ^ (k + 1) + ε / 2 := by ring
  obtain ⟨k₀, hk₀⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).eventually
    (gt_mem_nhds (half_pos hε)) |>.exists_forall_of_atTop
  refine ⟨M + k₀, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := hind (k₀ + k)
  have h2 := hk₀ (k₀ + k) (by omega)
  rw [← add_assoc] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx0 _)]
  linarith

/-- The term at one member bounds a sum of nonnegative terms from below. -/
theorem list_term_le_sum {α : Type*} (l : List α) (g : α → ℝ) (hg : ∀ c ∈ l, 0 ≤ g c) {c : α}
    (hc : c ∈ l) : g c ≤ (l.map g).sum := by
  refine List.single_le_sum (fun y hy => ?_) _ (List.mem_map_of_mem hc)
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hy
  exact hg c' hc'

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The mean of the `Q`-windows in the tile `U_m(c)`. -/
def tileMean (K : ℕ) (Q : (Fin K → ℂ) → Prop) (m : ℕ) (c : D.Letter) : ℝ :=
  (windowCount K Q (D.tile m c) : ℝ) / (D.tile m c).length

theorem tileMean_nonneg (K : ℕ) (Q : (Fin K → ℂ) → Prop) (m : ℕ) (c : D.Letter) :
    0 ≤ D.tileMean K Q m c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem tileMean_le_one (hne : D.Nonerasing) (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop)
    (m : ℕ) (c : D.Letter) : D.tileMean K Q m c ≤ 1 := by
  have hpos : (0 : ℝ) < (D.tile m c).length := by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne m c)
  rw [tileMean, div_le_one hpos]
  exact_mod_cast windowCount_le_length K hK Q _

theorem windowCount_eq_mul_tileMean (hne : D.Nonerasing) (K : ℕ) (Q : (Fin K → ℂ) → Prop)
    (m : ℕ) (c : D.Letter) :
    (windowCount K Q (D.tile m c) : ℝ) = (D.tile m c).length * D.tileMean K Q m c := by
  have hpos : (0 : ℝ) < (D.tile m c).length := by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne m c)
  rw [tileMean]
  field_simp

open Classical in
/-- The active letters of `a₀`. -/
def activeSet (a₀ : D.Letter) : Finset D.Letter := Finset.univ.filter (D.Active a₀)

theorem mem_activeSet {a₀ c : D.Letter} : c ∈ D.activeSet a₀ ↔ D.Active a₀ c := by
  classical
  simp [activeSet]

/-- Largest and smallest active tile mean. -/
def meanMax (a₀ : D.Letter) (ha₀ : D.Active a₀ a₀) (K : ℕ) (Q : (Fin K → ℂ) → Prop) (m : ℕ) :
    ℝ := (D.activeSet a₀).sup' ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean K Q m)

def meanMin (a₀ : D.Letter) (ha₀ : D.Active a₀ a₀) (K : ℕ) (Q : (Fin K → ℂ) → Prop) (m : ℕ) :
    ℝ := (D.activeSet a₀).inf' ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean K Q m)

open Classical in
/-- The error of one level: crossing windows and passive children, relative to the tile. -/
def levelError (a₀ : D.Letter) (K : ℕ) (m : ℕ) (a : D.Letter) : ℝ :=
  (((K - 1) * (D.subst a).length : ℕ) +
    (((D.subst a).map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum : ℕ)) /
    ((D.tile (m + 1) a).length : ℝ)

/-- The positive weight of every active child. -/
def theta : ℝ := 1 / (D.growthBound : ℝ) ^ 2

theorem growthBound_pos (hne : D.Nonerasing) : 0 < D.growthBound := by
  obtain ⟨a⟩ : Nonempty D.Letter := ⟨D.start⟩
  exact lt_of_lt_of_le (List.length_pos_of_ne_nil (D.tile_ne_nil hne 1 a))
    (Finset.single_le_sum (f := fun c => (D.tile 1 c).length) (fun c _ => Nat.zero_le _)
      (Finset.mem_univ a))

theorem theta_le_ratio (hD : D.Nonerasing ∧ D.OccurrenceClosed) {a₀ a c : D.Letter} (ha : D.Active a₀ a)
    (hc : D.Active a₀ c) (m : ℕ) :
    D.theta ≤ ((D.tile m c).length : ℝ) / (D.tile (m + 1) a).length := by
  have hG : (0 : ℝ) < D.growthBound := by exact_mod_cast D.growthBound_pos hD.1
  have hL : (0 : ℝ) < (D.tile (m + 1) a).length := by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hD.1 (m + 1) a)
  have h1 : ((D.tile (m + 1) a).length : ℝ) ≤ D.growthBound * (D.tile m a).length := by
    exact_mod_cast D.tile_length_succ_le hD.1 m a
  have h2 : ((D.tile m a).length : ℝ) ≤ D.growthBound * (D.tile m c).length := by
    exact_mod_cast D.active_tile_length_le_of hD ha hc m
  rw [theta, le_div_iff₀ hL]
  have h3 : ((D.tile (m + 1) a).length : ℝ) ≤
      (D.growthBound : ℝ) ^ 2 * (D.tile m c).length := by
    calc ((D.tile (m + 1) a).length : ℝ) ≤ D.growthBound * (D.tile m a).length := h1
      _ ≤ D.growthBound * (D.growthBound * (D.tile m c).length) :=
          mul_le_mul_of_nonneg_left h2 hG.le
      _ = (D.growthBound : ℝ) ^ 2 * (D.tile m c).length := by ring
  have h4 : 1 / (D.growthBound : ℝ) ^ 2 * (D.tile (m + 1) a).length ≤
      1 / (D.growthBound : ℝ) ^ 2 * ((D.growthBound : ℝ) ^ 2 * (D.tile m c).length) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  refine h4.trans (le_of_eq ?_)
  field_simp

open Classical in
/-- One level of the recursion, from above. -/
theorem tileMean_succ_le (hD : D.Nonerasing ∧ D.OccurrenceClosed) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (m : ℕ) {a : D.Letter} (ha : D.Active a₀ a) :
    D.tileMean K Q (m + 1) a ≤ D.meanMax a₀ ha₀ K Q m -
      D.theta * (D.meanMax a₀ ha₀ K Q m - D.meanMin a₀ ha₀ K Q m) + D.levelError a₀ K m a := by
  set l := D.subst a with hl
  set qM := D.meanMax a₀ ha₀ K Q m with hqM
  set qm := D.meanMin a₀ ha₀ K Q m with hqm
  have hne := hD.1
  have hLpos : ∀ c, (0 : ℝ) < (D.tile m c).length := fun c => by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne m c)
  have hL' : (0 : ℝ) < (D.tile (m + 1) a).length := by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne (m + 1) a)
  -- the minimizing active letter
  obtain ⟨cs, hcs, hcsq⟩ := (D.activeSet a₀).exists_mem_eq_inf'
    ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean K Q m)
  have hcsA : D.Active a₀ cs := D.mem_activeSet.mp hcs
  have hcsl : cs ∈ l := D.active_mem_subst hD.2 hcsA ha
  have hqle : ∀ c, D.Active a₀ c → D.tileMean K Q m c ≤ qM := fun c hc =>
    Finset.le_sup' (D.tileMean K Q m) (D.mem_activeSet.mpr hc)
  have hqMnn : 0 ≤ qM := (D.tileMean_nonneg K Q m a₀).trans (hqle a₀ ha₀)
  -- the sums
  set W := (l.map fun c => if D.Active a₀ c then ((D.tile m c).length : ℝ) else 0).sum with hW
  set P := (l.map fun c => if D.Active a₀ c then (0 : ℝ) else (D.tile m c).length).sum with hP
  set Sa := (l.map fun c => if D.Active a₀ c then
    (windowCount K Q (D.tile m c) : ℝ) else 0).sum with hSa
  have hlen : ((D.tile (m + 1) a).length : ℝ) = W + P := by
    rw [D.tile_succ m a, List.length_flatMap, Nat.cast_list_sum, hW, hP, ← List.sum_map_add,
      List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  have hup : (windowCount K Q (D.tile (m + 1) a) : ℝ) ≤
      Sa + ((K - 1) * l.length : ℕ) + P := by
    have h := windowCount_flatMap_le K hK Q (D.tile m) (D.Active a₀) l
    rw [← D.tile_succ m a] at h
    have h' : (windowCount K Q (D.tile (m + 1) a) : ℝ) ≤ (l.map fun c => if D.Active a₀ c then
        ((windowCount K Q (D.tile m c) : ℝ) + (K - 1 : ℕ)) else ((D.tile m c).length : ℝ)).sum := by
      have := (Nat.cast_le (α := ℝ)).mpr h
      rw [Nat.cast_list_sum, List.map_map] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp_apply]
      split_ifs <;> push_cast <;> rfl
    refine h'.trans ?_
    have hsplit : (l.map fun c => if D.Active a₀ c then
        ((windowCount K Q (D.tile m c) : ℝ) + (K - 1 : ℕ)) else ((D.tile m c).length : ℝ)).sum ≤
        Sa + (l.map fun _ => ((K - 1 : ℕ) : ℝ)).sum + P := by
      rw [hSa, hP, ← List.sum_map_add, ← List.sum_map_add]
      refine List.sum_le_sum fun c _ => ?_
      split_ifs <;> simp
    refine hsplit.trans (le_of_eq ?_)
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    push_cast
    ring
  -- the active part from above
  have hSa_le : Sa ≤ qM * W - (qM - qm) * (D.tile m cs).length := by
    set T := (l.map fun c => if D.Active a₀ c then
        ((D.tile m c).length : ℝ) * (qM - D.tileMean K Q m c) else 0).sum with hT
    have hdiff : qM * W = Sa + T := by
      rw [hW, hSa, hT, ← List.sum_map_mul_left, ← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      split_ifs
      · rw [D.windowCount_eq_mul_tileMean hne]; ring
      · ring
    have hterm := list_term_le_sum l (fun c => if D.Active a₀ c then
        ((D.tile m c).length : ℝ) * (qM - D.tileMean K Q m c) else 0) (fun c _ => by
          split_ifs with hc
          · exact mul_nonneg (hLpos c).le (by linarith [hqle c hc])
          · exact le_rfl) hcsl
    have hqmcs : qm = D.tileMean K Q m cs := hcsq
    simp only [hcsA, ite_true] at hterm
    rw [← hT, ← hqmcs] at hterm
    linarith
  -- assemble
  have hθ := D.theta_le_ratio hD ha hcsA m
  have hosc : 0 ≤ qM - qm := by
    have := hqle a₀ ha₀
    have h2 : qm ≤ D.tileMean K Q m a₀ := Finset.inf'_le _ (D.mem_activeSet.mpr ha₀)
    linarith
  have hWle : W ≤ (D.tile (m + 1) a).length := by
    have : 0 ≤ P := List.sum_nonneg fun y hy => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
      split_ifs <;> simp
    linarith
  have hErr : ((((K - 1) * l.length : ℕ) : ℝ) + P) / (D.tile (m + 1) a).length =
      D.levelError a₀ K m a := by
    rw [levelError, hP]
    congr 1
    push_cast
    congr 1
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  rw [tileMean, div_le_iff₀ hL', ← hErr]
  rw [le_div_iff₀ hL'] at hθ
  have key : (windowCount K Q (D.tile (m + 1) a) : ℝ) ≤
      qM * W - (qM - qm) * (D.tile m cs).length + ((K - 1) * l.length : ℕ) + P := by linarith
  calc (windowCount K Q (D.tile (m + 1) a) : ℝ)
      ≤ qM * W - (qM - qm) * (D.tile m cs).length + ((K - 1) * l.length : ℕ) + P := key
    _ ≤ qM * (D.tile (m + 1) a).length - (qM - qm) * (D.theta * (D.tile (m + 1) a).length) +
          ((K - 1) * l.length : ℕ) + P := by
        have h1 : qM * W ≤ qM * (D.tile (m + 1) a).length := mul_le_mul_of_nonneg_left hWle hqMnn
        have h2 : (qM - qm) * (D.theta * (D.tile (m + 1) a).length) ≤
            (qM - qm) * (D.tile m cs).length := mul_le_mul_of_nonneg_left hθ hosc
        linarith
    _ = (qM - D.theta * (qM - qm) + ((((K - 1) * l.length : ℕ) : ℝ) + P) /
          (D.tile (m + 1) a).length) * (D.tile (m + 1) a).length := by
        field_simp
        ring

open Classical in
/-- One level of the recursion, from below. -/
theorem tileMean_succ_ge (hD : D.Nonerasing ∧ D.OccurrenceClosed) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (m : ℕ) {a : D.Letter} (ha : D.Active a₀ a) :
    D.meanMin a₀ ha₀ K Q m +
      D.theta * (D.meanMax a₀ ha₀ K Q m - D.meanMin a₀ ha₀ K Q m) - D.levelError a₀ K m a ≤
      D.tileMean K Q (m + 1) a := by
  set l := D.subst a with hl
  set qM := D.meanMax a₀ ha₀ K Q m with hqM
  set qm := D.meanMin a₀ ha₀ K Q m with hqm
  have hne := hD.1
  have hLpos : ∀ c, (0 : ℝ) < (D.tile m c).length := fun c => by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne m c)
  have hL' : (0 : ℝ) < (D.tile (m + 1) a).length := by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne (m + 1) a)
  -- the maximizing active letter
  obtain ⟨cs, hcs, hcsq⟩ := (D.activeSet a₀).exists_mem_eq_sup'
    ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean K Q m)
  have hcsA : D.Active a₀ cs := D.mem_activeSet.mp hcs
  have hcsl : cs ∈ l := D.active_mem_subst hD.2 hcsA ha
  have hqge : ∀ c, D.Active a₀ c → qm ≤ D.tileMean K Q m c := fun c hc =>
    Finset.inf'_le (D.tileMean K Q m) (D.mem_activeSet.mpr hc)
  have hqm1 : qm ≤ 1 := (hqge a₀ ha₀).trans (D.tileMean_le_one hne K hK Q m a₀)
  have hqmnn : 0 ≤ qm := by
    obtain ⟨c, hc, hcq⟩ := (D.activeSet a₀).exists_mem_eq_inf'
      ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean K Q m)
    rw [hqm, meanMin, hcq]
    exact D.tileMean_nonneg K Q m c
  set W := (l.map fun c => if D.Active a₀ c then ((D.tile m c).length : ℝ) else 0).sum with hW
  set P := (l.map fun c => if D.Active a₀ c then (0 : ℝ) else (D.tile m c).length).sum with hP
  set Sa := (l.map fun c => if D.Active a₀ c then
    (windowCount K Q (D.tile m c) : ℝ) else 0).sum with hSa
  have hlen : ((D.tile (m + 1) a).length : ℝ) = W + P := by
    rw [D.tile_succ m a, List.length_flatMap, Nat.cast_list_sum, hW, hP, ← List.sum_map_add,
      List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  have hlow : Sa ≤ (windowCount K Q (D.tile (m + 1) a) : ℝ) := by
    have h := windowCount_flatMap_ge' K hK Q (D.tile m) (D.Active a₀) l
    rw [← D.tile_succ m a] at h
    have := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_list_sum, List.map_map] at this
    refine le_trans (le_of_eq ?_) this
    rw [hSa]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  have hSa_ge : qm * W + (qM - qm) * (D.tile m cs).length ≤ Sa := by
    set T := (l.map fun c => if D.Active a₀ c then
        ((D.tile m c).length : ℝ) * (D.tileMean K Q m c - qm) else 0).sum with hT
    have hdiff : Sa = qm * W + T := by
      rw [hW, hSa, hT, ← List.sum_map_mul_left, ← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      split_ifs
      · rw [D.windowCount_eq_mul_tileMean hne]; ring
      · ring
    have hterm := list_term_le_sum l (fun c => if D.Active a₀ c then
        ((D.tile m c).length : ℝ) * (D.tileMean K Q m c - qm) else 0) (fun c _ => by
          split_ifs with hc
          · exact mul_nonneg (hLpos c).le (by linarith [hqge c hc])
          · exact le_rfl) hcsl
    have hqMcs : qM = D.tileMean K Q m cs := hcsq
    simp only [hcsA, ite_true] at hterm
    rw [← hT, ← hqMcs] at hterm
    nlinarith
  have hθ := D.theta_le_ratio hD ha hcsA m
  rw [le_div_iff₀ hL'] at hθ
  have hosc : 0 ≤ qM - qm := by
    have h1 : D.tileMean K Q m a₀ ≤ qM := Finset.le_sup' _ (D.mem_activeSet.mpr ha₀)
    linarith [hqge a₀ ha₀]
  have hPnn : 0 ≤ P := List.sum_nonneg fun y hy => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
    split_ifs <;> simp
  have hErr : P / (D.tile (m + 1) a).length ≤ D.levelError a₀ K m a := by
    rw [levelError]
    apply div_le_div_of_nonneg_right _ hL'.le
    have hcast : (((D.subst a).map fun c => if D.Active a₀ c then 0
        else (D.tile m c).length).sum : ℕ) = P := by
      rw [hP, Nat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp_apply]
      split_ifs <;> simp
    push_cast at hcast ⊢
    rw [hcast]
    have hK' : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * (D.subst a).length := by positivity
    linarith
  have key : qm * (D.tile (m + 1) a).length + D.theta * (qM - qm) * (D.tile (m + 1) a).length
      - P ≤ (windowCount K Q (D.tile (m + 1) a) : ℝ) := by
    have h1 : (qM - qm) * (D.theta * (D.tile (m + 1) a).length) ≤
        (qM - qm) * (D.tile m cs).length := mul_le_mul_of_nonneg_left hθ hosc
    have h2 : qm * P ≤ P := by nlinarith
    rw [hlen] at h1 ⊢
    nlinarith
  rw [tileMean, le_div_iff₀ hL']
  have h3 : D.levelError a₀ K m a * (D.tile (m + 1) a).length ≥ P := by
    rw [div_le_iff₀ hL'] at hErr
    linarith
  nlinarith

/-- The oscillation of the active tile means. -/
def activeOsc (a₀ : D.Letter) (ha₀ : D.Active a₀ a₀) (K : ℕ) (Q : (Fin K → ℂ) → Prop) (m : ℕ) :
    ℝ := D.meanMax a₀ ha₀ K Q m - D.meanMin a₀ ha₀ K Q m

/-- The largest level error over the active letters. -/
def maxError (a₀ : D.Letter) (ha₀ : D.Active a₀ a₀) (K : ℕ) (m : ℕ) : ℝ :=
  (D.activeSet a₀).sup' ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.levelError a₀ K m)

theorem tileMean_le_meanMax {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (Q : (Fin K → ℂ) → Prop) (m : ℕ) {c : D.Letter} (hc : D.Active a₀ c) :
    D.tileMean K Q m c ≤ D.meanMax a₀ ha₀ K Q m :=
  Finset.le_sup' (D.tileMean K Q m) (D.mem_activeSet.mpr hc)

theorem meanMin_le_tileMean {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (Q : (Fin K → ℂ) → Prop) (m : ℕ) {c : D.Letter} (hc : D.Active a₀ c) :
    D.meanMin a₀ ha₀ K Q m ≤ D.tileMean K Q m c :=
  Finset.inf'_le (D.tileMean K Q m) (D.mem_activeSet.mpr hc)

theorem activeOsc_nonneg {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (Q : (Fin K → ℂ) → Prop) (m : ℕ) : 0 ≤ D.activeOsc a₀ ha₀ K Q m := by
  have h1 := D.tileMean_le_meanMax ha₀ K Q m ha₀
  have h2 := D.meanMin_le_tileMean ha₀ K Q m ha₀
  rw [activeOsc]; linarith

theorem activeOsc_le_one (hne : D.Nonerasing) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (m : ℕ) : D.activeOsc a₀ ha₀ K Q m ≤ 1 := by
  obtain ⟨c, hc, hcq⟩ := (D.activeSet a₀).exists_mem_eq_sup'
    ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean K Q m)
  obtain ⟨c', hc', hcq'⟩ := (D.activeSet a₀).exists_mem_eq_inf'
    ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean K Q m)
  rw [activeOsc, meanMax, meanMin, hcq, hcq']
  linarith [D.tileMean_le_one hne K hK Q m c, D.tileMean_nonneg K Q m c']

/-- Paper, proof of d:tile-frequencies: the oscillation of the active tile means contracts. -/
theorem activeOsc_succ_le (hD : D.Nonerasing ∧ D.OccurrenceClosed) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (m : ℕ) :
    D.activeOsc a₀ ha₀ K Q (m + 1) ≤
      (1 - 2 * D.theta) * D.activeOsc a₀ ha₀ K Q m + 2 * D.maxError a₀ ha₀ K m := by
  have hup : D.meanMax a₀ ha₀ K Q (m + 1) ≤ D.meanMax a₀ ha₀ K Q m -
      D.theta * D.activeOsc a₀ ha₀ K Q m + D.maxError a₀ ha₀ K m := by
    refine Finset.sup'_le _ _ fun a ha => ?_
    have h1 := D.tileMean_succ_le hD ha₀ K hK Q m (D.mem_activeSet.mp ha)
    have h2 : D.levelError a₀ K m a ≤ D.maxError a₀ ha₀ K m := Finset.le_sup' _ ha
    rw [activeOsc]; linarith
  have hlow : D.meanMin a₀ ha₀ K Q m + D.theta * D.activeOsc a₀ ha₀ K Q m -
      D.maxError a₀ ha₀ K m ≤ D.meanMin a₀ ha₀ K Q (m + 1) := by
    refine Finset.le_inf' _ _ fun a ha => ?_
    have h1 := D.tileMean_succ_ge hD ha₀ K hK Q m (D.mem_activeSet.mp ha)
    have h2 : D.levelError a₀ K m a ≤ D.maxError a₀ ha₀ K m := Finset.le_sup' _ ha
    rw [activeOsc]; linarith
  rw [activeOsc] at hup hlow ⊢
  rw [activeOsc]
  linarith

/-- A bound for the substitution lengths. -/
def substBound : ℕ := ∑ c, (D.subst c).length

theorem length_subst_le (a : D.Letter) : (D.subst a).length ≤ D.substBound :=
  Finset.single_le_sum (f := fun c => (D.subst c).length) (fun c _ => Nat.zero_le _)
    (Finset.mem_univ a)

open Classical in
theorem passiveChildren_le {a₀ a : D.Letter} (ha : D.Active a₀ a)
    (m : ℕ) : ((D.subst a).map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum ≤
      (D.subst a).length * D.passiveLength a₀ m := by
  have h : ∀ c ∈ D.subst a, (if D.Active a₀ c then 0 else (D.tile m c).length) ≤
      D.passiveLength a₀ m := by
    intro c hc
    split_ifs with hca
    · exact Nat.zero_le _
    · unfold passiveLength
      exact Finset.single_le_sum (f := fun c => (D.tile m c).length) (fun c _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c, D.passive_of_mem_subst ha hc hca⟩)
  calc ((D.subst a).map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum
      ≤ ((D.subst a).map fun _ => D.passiveLength a₀ m).sum := List.sum_le_sum h
    _ = (D.subst a).length * D.passiveLength a₀ m := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul]

theorem levelError_le (hD : D.Nonerasing ∧ D.OccurrenceClosed) {a₀ a : D.Letter} (ha₀ : D.Active a₀ a₀)
    (ha : D.Active a₀ a) (K : ℕ) (m : ℕ) :
    D.levelError a₀ K m a ≤ D.growthBound * D.substBound *
      (((K - 1 : ℕ) : ℝ) + D.passiveLength a₀ m) / (D.tile (m + 1) a₀).length := by
  classical
  have hne := hD.1
  have hL : (0 : ℝ) < (D.tile (m + 1) a).length := by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne (m + 1) a)
  have hL₀ : (0 : ℝ) < (D.tile (m + 1) a₀).length := by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne (m + 1) a₀)
  have hcmp : ((D.tile (m + 1) a₀).length : ℝ) ≤ D.growthBound * (D.tile (m + 1) a).length := by
    exact_mod_cast D.active_tile_length_le_of hD ha₀ ha (m + 1)
  have hnum : (((K - 1) * (D.subst a).length : ℕ) : ℝ) +
      (((D.subst a).map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum : ℕ) ≤
      D.substBound * (((K - 1 : ℕ) : ℝ) + D.passiveLength a₀ m) := by
    have h1 : ((D.subst a).length : ℝ) ≤ D.substBound := by exact_mod_cast D.length_subst_le a
    have h2 : ((((D.subst a).map fun c => if D.Active a₀ c then 0
        else (D.tile m c).length).sum : ℕ) : ℝ) ≤ (D.subst a).length * D.passiveLength a₀ m := by
      exact_mod_cast D.passiveChildren_le ha m
    have h3 : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (D.passiveLength a₀ m : ℝ) := Nat.cast_nonneg _
    push_cast [Nat.cast_mul] at h2 ⊢
    nlinarith
  rw [levelError, div_le_div_iff₀ hL hL₀]
  have hnn : (0 : ℝ) ≤ D.substBound * (((K - 1 : ℕ) : ℝ) + D.passiveLength a₀ m) := by positivity
  calc ((((K - 1) * (D.subst a).length : ℕ) : ℝ) +
        (((D.subst a).map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum : ℕ)) *
        (D.tile (m + 1) a₀).length
      ≤ (D.substBound * (((K - 1 : ℕ) : ℝ) + D.passiveLength a₀ m)) *
          (D.growthBound * (D.tile (m + 1) a).length) := by
        apply mul_le_mul hnum hcmp hL₀.le hnn
    _ = D.growthBound * D.substBound * (((K - 1 : ℕ) : ℝ) + D.passiveLength a₀ m) *
          (D.tile (m + 1) a).length := by ring

/-- Paper, proof of d:tile-frequencies: the active tile means have a common limit behaviour,
their oscillation tends to zero. -/
theorem tendsto_activeOsc (hD : D.Nonerasing ∧ D.OccurrenceClosed) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop)
    (hL : Tendsto (fun m => ((D.tile m a₀).length : ℝ)) atTop atTop)
    (hpass : Tendsto (fun i => (D.passiveLength a₀ i : ℝ) / (D.tile (i + 1) a₀).length) atTop
      (𝓝 0)) :
    Tendsto (D.activeOsc a₀ ha₀ K Q) atTop (𝓝 0) := by
  have hne := hD.1
  have hθ : 0 < D.theta := by
    have : (0 : ℝ) < D.growthBound := by exact_mod_cast D.growthBound_pos hne
    unfold theta; positivity
  set r := max (1 - 2 * D.theta) 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : r < 1 := max_lt (by linarith) one_pos
  set e : ℕ → ℝ := fun m => 2 * (D.growthBound * D.substBound *
      (((K - 1 : ℕ) : ℝ) + D.passiveLength a₀ m) / (D.tile (m + 1) a₀).length) with he
  refine tendsto_zero_of_contraction hr0 hr1 (D.activeOsc_nonneg ha₀ K Q)
    (D.activeOsc_le_one hne ha₀ K hK Q) (e := e) (fun m => ?_) ?_
  · have h1 := D.activeOsc_succ_le hD ha₀ K hK Q m
    have h2 : D.maxError a₀ ha₀ K m ≤ D.growthBound * D.substBound *
        (((K - 1 : ℕ) : ℝ) + D.passiveLength a₀ m) / (D.tile (m + 1) a₀).length :=
      Finset.sup'_le _ _ fun a ha => D.levelError_le hD ha₀ (D.mem_activeSet.mp ha) K m
    have h3 : (1 - 2 * D.theta) * D.activeOsc a₀ ha₀ K Q m ≤ r * D.activeOsc a₀ ha₀ K Q m :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (D.activeOsc_nonneg ha₀ K Q m)
    simp only [he]
    linarith
  · have hinv : Tendsto (fun m => 1 / ((D.tile (m + 1) a₀).length : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hL.comp (tendsto_add_atTop_nat 1))
    have hsum : Tendsto (fun m => 2 * (D.growthBound * D.substBound *
        (((K - 1 : ℕ) : ℝ) * (1 / ((D.tile (m + 1) a₀).length : ℝ)) +
          (D.passiveLength a₀ m : ℝ) / (D.tile (m + 1) a₀).length))) atTop (𝓝 0) := by
      have := ((hinv.const_mul (((K - 1 : ℕ) : ℝ))).add hpass).const_mul
        ((D.growthBound : ℝ) * D.substBound) |>.const_mul 2
      simpa using this
    refine hsum.congr fun m => ?_
    simp only [he]
    ring

end MorphicPresentation

end

end GelfondSarnak.Morphic
