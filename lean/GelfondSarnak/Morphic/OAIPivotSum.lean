import GelfondSarnak.Morphic.OAIPivot

/-!
# Sequential pivot elimination (OAI Lemma 16.5, abstract form)

OAI, Lemma 16.5: "Fix the topology, token shapes, tagged/list groupings and untagged
multiplicities. For every non-skipped good origin `u ∉ U` choose deterministically one named core
slot whose token has top `u`. When summing prime assignments, the bin conditions on these edges
give an extra factor `O(B^{−1+η})` for each chosen slot, while retaining the unrestricted harmonic
factor `v_a` for every prime variable. ..."

OAI, proof of Lemma 16.5: "Choose one eligible type at each origin using any fixed order, and then
choose its first named slot. Distinct origins choose different slots. Because `s(u) = 1`, a
nontrivial subtree with top `u` contains the edge leaving `u`.
Fix all other prime values and order the selected slots ancestor-first by their tops. If the token
of a selected slot occurs on the edge leaving `u`, its top is `u` or an ancestor of `u`. Thus that
edge's product contains its selected prime and only earlier selected primes. The bin requirement
has the form `H < p_i D_i(p_1, ..., p_{i−1}) ≤ τH`, where `D_i` is positive and all its other
factors have been fixed. The harmonic sum of a core prime in such an interval is `O(B^{−1+η})`,
uniformly in its position. [...]
Eliminate the selected variables in reverse ancestor order. Each bound is uniform in the remaining
earlier values, so induction gives one such factor per selected slot. Since `v_C ≥ 1` for large
`B`, each bound is also `O(B^{−1+η}) v_C`. All unselected variables keep their unrestricted
harmonic sums."

## Lean form

Our version replaces OAI's named slots and factorials by a product over primes `p ∈ P` of option
sums: an assignment is a vector `o : P → Finset ℕ` choosing for each prime `p` the set `o p ⊆ E`
of edges it occupies, with weight `∏_p W p (o p)` (and `W p ∅ = 1`). The label of an edge `e` is
`∏_p (if e ∈ o p then p else 1)`. Each pivot `u ∈ Piv` has a pivot edge `edge u` and a family
`Conn u` of admissible occupation sets (all containing `edge u`); the pivot condition requires
some core prime `p ∈ PC` with `o p ∈ Conn u`, and the bin condition `H < label ≤ τH` on
`edge u`. The families are pairwise disjoint (distinct origins choose different slots), and an
occupation set of `u'` containing the edge of another pivot `u` forces `dep u' < dep u`
(ancestor order). With the pivot saving `W p Q ≤ wu u Q / p` for `Q ∈ Conn u` and the window
bound `∑_{p ∈ PC, H < pX ≤ τH} 1/p ≤ cw` for `X ≥ 1`, `pivot_sum_le` gives

`∑_{o valid} ∏_p W p (o p) ≤ (∏_{u ∈ Piv} cw ∑_{Q ∈ Conn u} wu u Q) · ∏_p ∑_{Q ⊆ E} W p Q`.

The proof eliminates a pivot `u₀` of maximal depth: a union bound over the witness `(p₀, Q₀)`,
the reindexing `o ↦ update o p₀ ∅` (`pvs_sum_filter_update`), the factorisation of the label of
`edge u₀` as `p₀ · X` with `X ≥ 1`, the invariance of the other pivot conditions, and the window
bound in `p₀` for fixed remaining coordinates (`pvs_window`); induction over `Piv` is
`Finset.induction_on_max_value`.

In `hwin` the filter binder is written `fun p : ℕ => ...`: without the annotation the ascription
`(p : ℝ)` makes Lean elaborate `p : ℝ`, and `PC.filter` then fails to typecheck.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-- Changing one coordinate of a product: new product times old factor equals new factor times
old product. -/
theorem pvs_prod_update {ι α : Type*} [Fintype ι] [DecidableEq ι] (h : ι → α → ℝ)
    (o : ι → α) (i₀ : ι) (b : α) :
    (∏ i, h i (Function.update o i₀ b i)) * h i₀ (o i₀) = h i₀ b * ∏ i, h i (o i) := by
  have e1 := Finset.mul_prod_erase Finset.univ (fun i => h i (Function.update o i₀ b i))
    (Finset.mem_univ i₀)
  have e2 := Finset.mul_prod_erase Finset.univ (fun i => h i (o i)) (Finset.mem_univ i₀)
  have e3 : ∏ i ∈ Finset.univ.erase i₀, h i (Function.update o i₀ b i) =
      ∏ i ∈ Finset.univ.erase i₀, h i (o i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self] at e1
  rw [← e1, ← e2, e3]
  ring

/-- Reindexing a sum over vectors with a prescribed coordinate `o i₀ = b` by the vectors with
`o i₀ = a`, via `o ↦ update o i₀ b`. -/
theorem pvs_sum_filter_update {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (i₀ : ι) {a b : α} (ha : a ∈ S i₀) (hb : b ∈ S i₀)
    (F : (ι → α) → ℝ) :
    ∑ o ∈ (Fintype.piFinset S).filter (fun o => o i₀ = b), F o =
      ∑ o ∈ (Fintype.piFinset S).filter (fun o => o i₀ = a), F (Function.update o i₀ b) := by
  have hmem : ∀ (o : ι → α) (c : α), c ∈ S i₀ → o ∈ Fintype.piFinset S →
      Function.update o i₀ c ∈ Fintype.piFinset S := by
    intro o c hc ho
    rw [Fintype.mem_piFinset] at ho ⊢
    intro i
    by_cases hi : i = i₀
    · subst hi; simpa using hc
    · rw [Function.update_of_ne hi]; exact ho i
  refine Finset.sum_nbij' (fun o => Function.update o i₀ a) (fun o => Function.update o i₀ b)
    ?_ ?_ ?_ ?_ ?_
  · intro o ho
    rw [Finset.mem_filter] at ho ⊢
    exact ⟨hmem o a ha ho.1, Function.update_self _ _ _⟩
  · intro o ho
    rw [Finset.mem_filter] at ho ⊢
    exact ⟨hmem o b hb ho.1, Function.update_self _ _ _⟩
  · intro o ho
    rw [Finset.mem_filter] at ho
    simp only [Function.update_idem]
    rw [← ho.2, Function.update_eq_self]
  · intro o ho
    rw [Finset.mem_filter] at ho
    simp only [Function.update_idem]
    rw [← ho.2, Function.update_eq_self]
  · intro o ho
    rw [Finset.mem_filter] at ho
    simp only [Function.update_idem]
    rw [← ho.2, Function.update_eq_self]

/-- The label of the edge `e` under the option vector `o`: the product of the primes whose
option contains `e`. -/
def pvsLab {P : Finset ℕ} (e : ℕ) (o : P → Finset ℕ) : ℝ :=
  ∏ p : P, if e ∈ o p then ((p : ℕ) : ℝ) else 1

/-- Replacing an empty coordinate `o p₀ = ∅` by `Q` multiplies the label of `e` by `p₀` if
`e ∈ Q` and leaves it unchanged otherwise. -/
theorem pvsLab_update {P : Finset ℕ} (e : ℕ) (o : P → Finset ℕ) (p₀ : P) (Q : Finset ℕ)
    (h : o p₀ = ∅) :
    pvsLab e (Function.update o p₀ Q) = (if e ∈ Q then ((p₀ : ℕ) : ℝ) else 1) * pvsLab e o := by
  have := pvs_prod_update (fun (p : P) (R : Finset ℕ) => if e ∈ R then ((p : ℕ) : ℝ) else 1)
    o p₀ Q
  simp only [h, Finset.notMem_empty, ↓reduceIte, mul_one] at this
  exact this

/-- Labels are at least `1` when all primes are positive. -/
theorem pvsLab_one_le {P : Finset ℕ} (hP0 : ∀ p ∈ P, 0 < p) (e : ℕ) (o : P → Finset ℕ) :
    1 ≤ pvsLab e o := by
  unfold pvsLab
  refine Finset.one_le_prod₀ fun p _ => ?_
  split_ifs
  · exact Nat.one_le_cast.mpr (hP0 p p.2)
  · exact le_rfl

/-- The pivot conditions for the pivot set `Piv` at the option vector `o`. -/
def pvsCond (P PC : Finset ℕ) (edge : ℕ → ℕ) (Conn : ℕ → Finset (Finset ℕ)) (H τ : ℝ)
    (Piv : Finset ℕ) (o : P → Finset ℕ) : Prop :=
  ∀ u ∈ Piv, (∃ p : P, (p : ℕ) ∈ PC ∧ o p ∈ Conn u) ∧ H < pvsLab (edge u) o ∧
    pvsLab (edge u) o ≤ τ * H

/-- The weighted sum over option vectors satisfying the pivot conditions for `Piv`. -/
def pvsSum (P E PC : Finset ℕ) (W : ℕ → Finset ℕ → ℝ) (edge : ℕ → ℕ)
    (Conn : ℕ → Finset (Finset ℕ)) (H τ : ℝ) (Piv : Finset ℕ) : ℝ :=
  ∑ o ∈ (Fintype.piFinset fun _ : P => E.powerset).filter (pvsCond P PC edge Conn H τ Piv),
    ∏ p : P, W p (o p)

/-- The window bound in one prime variable: if `g p ≤ c/p` on `PC`, then the sum of `g p` over
the core primes `p` with `H < pX ≤ τH` is at most `c · cw`. -/
theorem pvs_window {P PC : Finset ℕ} (hPC : PC ⊆ P) {H τ cw : ℝ}
    (hwin : ∀ X : ℝ, 1 ≤ X →
      ∑ p ∈ PC.filter (fun p : ℕ => H < (p : ℝ) * X ∧ (p : ℝ) * X ≤ τ * H), ((p : ℝ))⁻¹ ≤ cw)
    (g : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ p ∈ PC, g p ≤ c / p) {X : ℝ} (hX : 1 ≤ X) :
    ∑ p ∈ Finset.univ.filter (fun p : P => (p : ℕ) ∈ PC),
      (if H < ((p : ℕ) : ℝ) * X ∧ ((p : ℕ) : ℝ) * X ≤ τ * H then g p else 0) ≤ c * cw := by
  rw [Finset.sum_filter]
  have e1 := Finset.sum_coe_sort (s := P)
    (f := fun x : ℕ => if x ∈ PC then
      (if H < (x : ℝ) * X ∧ (x : ℝ) * X ≤ τ * H then g x else 0) else 0)
  rw [e1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hPC, ← Finset.sum_filter]
  set F := PC.filter (fun p : ℕ => H < (p : ℝ) * X ∧ (p : ℝ) * X ≤ τ * H) with hF
  calc ∑ p ∈ F, g p ≤ ∑ p ∈ F, c * ((p : ℝ))⁻¹ :=
        Finset.sum_le_sum fun p hp => by
          rw [← div_eq_mul_inv]; exact hg p (Finset.mem_filter.1 hp).1
    _ = c * ∑ p ∈ F, ((p : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ c * cw := mul_le_mul_of_nonneg_left (hwin X hX) hc


/-- The weight factorises when one coordinate equal to `∅` is replaced by `Q`. -/
theorem pvs_weight_update {P : Finset ℕ} (W : ℕ → Finset ℕ → ℝ) (hWe : ∀ p, W p ∅ = 1)
    (o : P → Finset ℕ) (p₀ : P) (Q : Finset ℕ) (h : o p₀ = ∅) :
    ∏ p : P, W p (Function.update o p₀ Q p) = W p₀ Q * ∏ p : P, W p (o p) := by
  have := pvs_prod_update (fun (p : P) (R : Finset ℕ) => W p R) o p₀ Q
  simp only [h, hWe, mul_one] at this
  exact this

/-- One elimination step: removing a pivot `u₀` of maximal depth costs the factor
`cw · ∑_{Q ∈ Conn u₀} wu u₀ Q`. -/
theorem pvs_step {P E PC Piv : Finset ℕ} (W : ℕ → Finset ℕ → ℝ)
    (hW0 : ∀ p Q, 0 ≤ W p Q) (hWe : ∀ p, W p ∅ = 1)
    (edge : ℕ → ℕ) (Conn : ℕ → Finset (Finset ℕ)) (wu : ℕ → Finset ℕ → ℝ) (dep : ℕ → ℕ)
    (hwu : ∀ u Q, 0 ≤ wu u Q)
    (hConn : ∀ u ∈ Piv, ∀ Q ∈ Conn u, edge u ∈ Q ∧ Q ⊆ E)
    (hdisj : ∀ u ∈ Piv, ∀ u' ∈ Piv, u ≠ u' → Disjoint (Conn u) (Conn u'))
    (hdep : ∀ u ∈ Piv, ∀ u' ∈ Piv, u' ≠ u → ∀ Q ∈ Conn u', edge u ∈ Q → dep u' < dep u)
    (hWu : ∀ u ∈ Piv, ∀ p ∈ PC, ∀ Q ∈ Conn u, W p Q ≤ wu u Q / p)
    (hPC : PC ⊆ P) (hP0 : ∀ p ∈ P, 0 < p)
    (H τ cw : ℝ)
    (hwin : ∀ X : ℝ, 1 ≤ X →
      ∑ p ∈ PC.filter (fun p : ℕ => H < (p : ℝ) * X ∧ (p : ℝ) * X ≤ τ * H), ((p : ℝ))⁻¹ ≤ cw)
    {u₀ : ℕ} (hu₀ : u₀ ∈ Piv) (hmax : ∀ u ∈ Piv, dep u ≤ dep u₀) :
    pvsSum P E PC W edge Conn H τ Piv ≤
      (cw * ∑ Q ∈ Conn u₀, wu u₀ Q) * pvsSum P E PC W edge Conn H τ (Piv.erase u₀) := by
  set A := Fintype.piFinset fun _ : P => E.powerset with hA
  set C := pvsCond P PC edge Conn H τ Piv with hC
  set C' := pvsCond P PC edge Conn H τ (Piv.erase u₀) with hC'
  set Pc := Finset.univ.filter (fun p : P => (p : ℕ) ∈ PC) with hPc
  have hΦ0 : ∀ o : P → Finset ℕ, 0 ≤ ∏ p : P, W p (o p) :=
    fun o => Finset.prod_nonneg fun p _ => hW0 _ _
  -- the pointwise transfer of the pivot conditions
  have key : ∀ p₀ ∈ Pc, ∀ Q₀ ∈ Conn u₀, ∀ o' : P → Finset ℕ, o' p₀ = ∅ →
      (if C (Function.update o' p₀ Q₀) then ∏ p : P, W p (Function.update o' p₀ Q₀ p) else 0)
        ≤ if C' o' then
          (if H < ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ∧
              ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ≤ τ * H
            then W p₀ Q₀ * ∏ p : P, W p (o' p) else 0) else 0 := by
    intro p₀ hp₀ Q₀ hQ₀ o' ho'
    have hK0 : 0 ≤ if C' o' then
          (if H < ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ∧
              ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ≤ τ * H
            then W p₀ Q₀ * ∏ p : P, W p (o' p) else 0) else 0 := by
      have := mul_nonneg (hW0 p₀ Q₀) (hΦ0 o')
      split_ifs <;> first | exact this | exact le_rfl
    by_cases hCu : C (Function.update o' p₀ Q₀)
    · rw [ite_eq_left hCu]
      have hCu' : C' o' := by
        intro u hu
        have hu' : u ∈ Piv := Finset.mem_of_mem_erase hu
        have hne : u ≠ u₀ := Finset.ne_of_mem_erase hu
        obtain ⟨⟨p, hp, hpQ⟩, h1, h2⟩ := hCu u hu'
        have hpne : p ≠ p₀ := by
          rintro rfl
          rw [Function.update_self] at hpQ
          exact Finset.disjoint_left.1 (hdisj u hu' u₀ hu₀ hne) hpQ hQ₀
        have hnot : edge u ∉ Q₀ := fun h =>
          absurd (hdep u hu' u₀ hu₀ hne.symm Q₀ hQ₀ h) (not_lt.2 (hmax u hu'))
        have hlab : pvsLab (edge u) (Function.update o' p₀ Q₀) = pvsLab (edge u) o' := by
          rw [pvsLab_update _ _ _ _ ho', ite_eq_right hnot, one_mul]
        refine ⟨⟨p, hp, ?_⟩, ?_, ?_⟩
        · rwa [Function.update_of_ne hpne] at hpQ
        · rwa [hlab] at h1
        · rwa [hlab] at h2
      have hwin' : H < ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ∧
          ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ≤ τ * H := by
        obtain ⟨-, h1, h2⟩ := hCu u₀ hu₀
        rw [pvsLab_update _ _ _ _ ho', ite_eq_left (hConn u₀ hu₀ Q₀ hQ₀).1] at h1 h2
        exact ⟨h1, h2⟩
      rw [ite_eq_left hCu', ite_eq_left hwin', pvs_weight_update W hWe o' p₀ Q₀ ho']
    · rw [ite_eq_right hCu]
      exact hK0
  -- step (c): for fixed `p₀, Q₀`, reindex and enlarge
  have stepc : ∀ p₀ ∈ Pc, ∀ Q₀ ∈ Conn u₀,
      ∑ o ∈ A.filter C, (if o p₀ = Q₀ then ∏ p : P, W p (o p) else 0) ≤
        ∑ o' ∈ A.filter C',
          (if H < ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ∧
              ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ≤ τ * H
            then W p₀ Q₀ * ∏ p : P, W p (o' p) else 0) := by
    intro p₀ hp₀ Q₀ hQ₀
    have hQE : Q₀ ∈ E.powerset := Finset.mem_powerset.2 (hConn u₀ hu₀ Q₀ hQ₀).2
    have e1 : ∑ o ∈ A.filter C, (if o p₀ = Q₀ then ∏ p : P, W p (o p) else 0) =
        ∑ o ∈ A.filter (fun o => o p₀ = Q₀), (if C o then ∏ p : P, W p (o p) else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun o _ => ?_
      split_ifs <;> rfl
    rw [e1, hA, pvs_sum_filter_update (fun _ : P => E.powerset) p₀
      (Finset.empty_mem_powerset E) hQE, ← hA, Finset.sum_filter (s := A) (p := C')]
    calc _ ≤ ∑ o' ∈ A.filter (fun o => o p₀ = ∅), (if C' o' then
          (if H < ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ∧
              ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ≤ τ * H
            then W p₀ Q₀ * ∏ p : P, W p (o' p) else 0) else 0) :=
          Finset.sum_le_sum fun o' ho' => key p₀ hp₀ Q₀ hQ₀ o' (Finset.mem_filter.1 ho').2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun o' _ _ => by
            have := mul_nonneg (hW0 p₀ Q₀) (hΦ0 o')
            split_ifs <;> first | exact this | exact le_rfl
  -- step (a): the union bound over the witness `(p₀, Q₀)` of `u₀`
  have stepa : ∀ o ∈ A.filter C, ∏ p : P, W p (o p) ≤
      ∑ p₀ ∈ Pc, ∑ Q₀ ∈ Conn u₀, (if o p₀ = Q₀ then ∏ p : P, W p (o p) else 0) := by
    intro o ho
    obtain ⟨⟨p₀, hp₀, hQ⟩, -, -⟩ := (Finset.mem_filter.1 ho).2 u₀ hu₀
    have hp₀' : p₀ ∈ Pc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₀⟩
    have hin : ∑ Q₀ ∈ Conn u₀, (if o p₀ = Q₀ then ∏ p : P, W p (o p) else 0) =
        ∏ p : P, W p (o p) := by
      rw [Finset.sum_ite_eq, ite_eq_left hQ]
    refine le_trans (le_of_eq hin.symm) ?_
    exact Finset.single_le_sum
      (f := fun p₁ => ∑ Q₀ ∈ Conn u₀, (if o p₁ = Q₀ then ∏ p : P, W p (o p) else 0))
      (fun p₁ _ => Finset.sum_nonneg fun Q₀ _ => by
        split_ifs
        · exact hΦ0 o
        · exact le_rfl) hp₀'
  have hS : pvsSum P E PC W edge Conn H τ Piv = ∑ o ∈ A.filter C, ∏ p : P, W p (o p) := rfl
  have hS' : pvsSum P E PC W edge Conn H τ (Piv.erase u₀) =
      ∑ o ∈ A.filter C', ∏ p : P, W p (o p) := rfl
  rw [hS, hS']
  calc ∑ o ∈ A.filter C, ∏ p : P, W p (o p)
      ≤ ∑ o ∈ A.filter C, ∑ p₀ ∈ Pc, ∑ Q₀ ∈ Conn u₀,
          (if o p₀ = Q₀ then ∏ p : P, W p (o p) else 0) := Finset.sum_le_sum stepa
    _ = ∑ p₀ ∈ Pc, ∑ Q₀ ∈ Conn u₀, ∑ o ∈ A.filter C,
          (if o p₀ = Q₀ then ∏ p : P, W p (o p) else 0) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ p₀ ∈ Pc, ∑ Q₀ ∈ Conn u₀, ∑ o' ∈ A.filter C',
          (if H < ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ∧
              ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ≤ τ * H
            then W p₀ Q₀ * ∏ p : P, W p (o' p) else 0) :=
        Finset.sum_le_sum fun p₀ hp₀ => Finset.sum_le_sum fun Q₀ hQ₀ => stepc p₀ hp₀ Q₀ hQ₀
    _ = ∑ o' ∈ A.filter C', ∑ Q₀ ∈ Conn u₀, ∑ p₀ ∈ Pc,
          (if H < ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ∧
              ((p₀ : ℕ) : ℝ) * pvsLab (edge u₀) o' ≤ τ * H
            then W p₀ Q₀ * ∏ p : P, W p (o' p) else 0) :=
        Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
          Finset.sum_comm)
    _ ≤ ∑ o' ∈ A.filter C', ∑ Q₀ ∈ Conn u₀, (wu u₀ Q₀ * cw) * ∏ p : P, W p (o' p) := by
        refine Finset.sum_le_sum fun o' _ => Finset.sum_le_sum fun Q₀ hQ₀ => ?_
        simp only [← ite_zero_mul]
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (pvs_window hPC hwin (fun p => W p Q₀) (hwu u₀ Q₀)
          (fun p hp => hWu u₀ hu₀ p hp Q₀ hQ₀) (pvsLab_one_le hP0 _ o')) (hΦ0 o')
    _ = (cw * ∑ Q ∈ Conn u₀, wu u₀ Q) * ∑ o ∈ A.filter C', ∏ p : P, W p (o p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o' _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring

/-- The pivot elimination by induction over the pivot set, in terms of `pvsSum`. -/
theorem pvs_main {P E PC : Finset ℕ} (W : ℕ → Finset ℕ → ℝ)
    (hW0 : ∀ p Q, 0 ≤ W p Q) (hWe : ∀ p, W p ∅ = 1)
    (edge : ℕ → ℕ) (Conn : ℕ → Finset (Finset ℕ)) (wu : ℕ → Finset ℕ → ℝ) (dep : ℕ → ℕ)
    (hwu : ∀ u Q, 0 ≤ wu u Q) (hPC : PC ⊆ P) (hP0 : ∀ p ∈ P, 0 < p) (H τ cw : ℝ)
    (hwin : ∀ X : ℝ, 1 ≤ X →
      ∑ p ∈ PC.filter (fun p : ℕ => H < (p : ℝ) * X ∧ (p : ℝ) * X ≤ τ * H), ((p : ℝ))⁻¹ ≤ cw)
    (Piv : Finset ℕ)
    (hConn : ∀ u ∈ Piv, ∀ Q ∈ Conn u, edge u ∈ Q ∧ Q ⊆ E)
    (hdisj : ∀ u ∈ Piv, ∀ u' ∈ Piv, u ≠ u' → Disjoint (Conn u) (Conn u'))
    (hdep : ∀ u ∈ Piv, ∀ u' ∈ Piv, u' ≠ u → ∀ Q ∈ Conn u', edge u ∈ Q → dep u' < dep u)
    (hWu : ∀ u ∈ Piv, ∀ p ∈ PC, ∀ Q ∈ Conn u, W p Q ≤ wu u Q / p) :
    pvsSum P E PC W edge Conn H τ Piv ≤
      (∏ u ∈ Piv, (cw * ∑ Q ∈ Conn u, wu u Q)) * ∏ p : P, ∑ Q ∈ E.powerset, W p Q := by
  have hcw : 0 ≤ cw := le_trans (Finset.sum_nonneg fun p _ => by positivity) (hwin 1 le_rfl)
  induction Piv using Finset.induction_on_max_value dep with
  | empty =>
    rw [Finset.prod_empty, one_mul, pvsSum,
      Finset.filter_true_of_mem fun o _ u hu => absurd hu (Finset.notMem_empty u)]
    exact le_of_eq (Finset.sum_prod_piFinset _ _)
  | insert a s ha hmax ih =>
    have hmax' : ∀ u ∈ insert a s, dep u ≤ dep a := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact le_rfl
      · exact hmax u hu
    have hstep := pvs_step W hW0 hWe edge Conn wu dep hwu hConn hdisj hdep hWu hPC hP0 H τ cw
      hwin (Finset.mem_insert_self a s) hmax'
    rw [Finset.erase_insert ha] at hstep
    have ih' := ih (fun u hu => hConn u (Finset.mem_insert_of_mem hu))
      (fun u hu u' hu' => hdisj u (Finset.mem_insert_of_mem hu) u' (Finset.mem_insert_of_mem hu'))
      (fun u hu u' hu' => hdep u (Finset.mem_insert_of_mem hu) u' (Finset.mem_insert_of_mem hu'))
      (fun u hu => hWu u (Finset.mem_insert_of_mem hu))
    rw [Finset.prod_insert ha, mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih'
      (mul_nonneg hcw (Finset.sum_nonneg fun Q _ => hwu a Q)))


/-- OAI Lemma 16.5 (sequential pivot elimination, abstract form). Summing the option weights
`∏_p W p (o p)` over all option vectors satisfying, for every pivot `u`, the pivot condition
(some core prime `p ∈ PC` has `o p ∈ Conn u`) and the bin condition `H < label(edge u) ≤ τH`
costs one factor `cw · ∑_{Q ∈ Conn u} wu u Q` per pivot, times the unrestricted option sums. -/
theorem pivot_sum_le {P E PC Piv : Finset ℕ} (W : ℕ → Finset ℕ → ℝ)
    (hW0 : ∀ p Q, 0 ≤ W p Q) (hWe : ∀ p, W p ∅ = 1)
    (edge : ℕ → ℕ) (Conn : ℕ → Finset (Finset ℕ)) (wu : ℕ → Finset ℕ → ℝ) (dep : ℕ → ℕ)
    (hwu : ∀ u Q, 0 ≤ wu u Q)
    (hConn : ∀ u ∈ Piv, ∀ Q ∈ Conn u, edge u ∈ Q ∧ Q ⊆ E)
    (hdisj : ∀ u ∈ Piv, ∀ u' ∈ Piv, u ≠ u' → Disjoint (Conn u) (Conn u'))
    (hdep : ∀ u ∈ Piv, ∀ u' ∈ Piv, u' ≠ u → ∀ Q ∈ Conn u', edge u ∈ Q → dep u' < dep u)
    (hWu : ∀ u ∈ Piv, ∀ p ∈ PC, ∀ Q ∈ Conn u, W p Q ≤ wu u Q / p)
    (hPC : PC ⊆ P) (hP0 : ∀ p ∈ P, 0 < p)
    (H τ cw : ℝ)
    (hwin : ∀ X : ℝ, 1 ≤ X →
      ∑ p ∈ PC.filter (fun p : ℕ => H < (p : ℝ) * X ∧ (p : ℝ) * X ≤ τ * H), ((p : ℝ))⁻¹ ≤ cw) :
    ∑ o ∈ (Fintype.piFinset fun _ : P => E.powerset).filter (fun o =>
        ∀ u ∈ Piv, (∃ p : P, (p : ℕ) ∈ PC ∧ o p ∈ Conn u) ∧
          H < ∏ p : P, (if edge u ∈ o p then ((p : ℕ) : ℝ) else 1) ∧
          ∏ p : P, (if edge u ∈ o p then ((p : ℕ) : ℝ) else 1) ≤ τ * H),
      ∏ p : P, W p (o p) ≤
    (∏ u ∈ Piv, (cw * ∑ Q ∈ Conn u, wu u Q)) * ∏ p : P, ∑ Q ∈ E.powerset, W p Q := by
  have h := pvs_main W hW0 hWe edge Conn wu dep hwu hPC hP0 H τ cw hwin Piv hConn hdisj hdep hWu
  unfold pvsSum pvsCond pvsLab at h
  convert h using 3

end

end GelfondSarnak.Morphic
