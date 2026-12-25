import GelfondSarnak.PisotNumeration.CCubeLData

/-!
# Forward centres (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "For an external offset `c_j`, goodness
means that the reference point plus `c_j` belongs to the successful external boxes. … the
independent directions and the Haar variables meet the reference product boxes … At a center
define the forward domain by these finite reference prescriptions and by a common admissible
external word at every vertex of each external offset."

`ccubeL_fw`: if at the chart depth `b v` the base is near the reference point `ξ`, every
direction is near the step `υ`, and for every external offset the point `A^{b v + h} c_j` plus the
reference point at the external level lies in the success set `O` of the external windows, then
the base lies in the forward domain of the centre `v`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ccubeL_has_take {o n' : ℕ} {P l : List ℕ} (h : CCubeHas o P (l.take n'))
    (ho : o + P.length ≤ n') : CCubeHas o P l := by
  unfold CCubeHas at h ⊢
  rw [List.drop_take, List.take_take, min_eq_left (by omega)] at h
  exact h

/-- Windows of the codings of `A^m q` are windows of the codings of `q`. -/
theorem ccubeL_has_of_restrict (hP : IsPisot β) {q : CTorV β} {m n n' o : ℕ} {P : List ℕ}
    (hm : m + n' ≤ n) (ho : o + P.length ≤ n')
    (hw : ∀ w' ∈ ccubeWords n' ((ctorA β)^[m] q), CCubeHas o P w') :
    ∀ w ∈ ccubeWords n q, CCubeHas (m + o) P w := by
  rintro w ⟨κ, rfl⟩
  obtain ⟨κ₀, -, hκ₀w⟩ := ccubeL_trunc hP hm κ
  obtain ⟨κ₁, -, hκ₁w⟩ := CTorCoding.restrict' hP (j := m) (k := n') rfl κ₀
  have h := hw _ ⟨κ₁, rfl⟩
  rw [hκ₁w, hκ₀w, List.drop_take, Nat.add_sub_cancel_left] at h
  have h2 := ccubeL_has_take h ho
  unfold CCubeHas at h2 ⊢
  rw [List.drop_drop] at h2
  exact h2

theorem ccubeL_dist_proj (p : CTorV β) (z : Fin (dimP β) → ℝ) (i : Fin (dimP β)) :
    dist ((p + ctorProj z) i) (p i) ≤ |z i| := by
  rw [dist_eq_norm, Pi.add_apply, add_sub_cancel_left]
  simp only [ctorProj]
  rw [UnitAddCircle.norm_eq]
  have h0 := round_le (z i) 0
  simpa using h0

/-- `A^m` as an additive map. -/
def ccubeLIter (m : ℕ) : CTorV β →+ CTorV β where
  toFun := (ctorA β)^[m]
  map_zero' := by unfold ctorA; rw [ctorEndo_iterate, ctorEndo_zero]
  map_add' x z := by unfold ctorA; rw [ctorEndo_iterate, ctorEndo_add]

theorem ccubeL_iter_vertex {J : ℕ} (m : ℕ) (x : CTorV β) (y : Fin J → CTorV β)
    (ω : Fin J → Bool) :
    (ctorA β)^[m] (ccubeVertex x y ω) =
      (ctorA β)^[m] x + ∑ i, if ω i then (ctorA β)^[m] (y i) else 0 := by
  have h := map_sum (ccubeLIter (β := β) m) (fun i => if ω i then y i else 0) Finset.univ
  unfold ccubeVertex
  change ccubeLIter m (x + ∑ i, if ω i then y i else 0) = _
  rw [map_add, h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

/-- `ctorProj` as an additive map. -/
def ccubeLProjHom : (Fin (dimP β) → ℝ) →+ CTorV β where
  toFun := ctorProj
  map_zero' := ctorProj_zero
  map_add' := ctorProj_add

theorem ccubeL_sum_ite_proj {J : ℕ} (ω : Fin J → Bool) (z : Fin J → Fin (dimP β) → ℝ) :
    (∑ i, if ω i then ctorProj (z i) else (0 : CTorV β)) =
      ctorProj (∑ i, if ω i then z i else 0) := by
  have h := map_sum (ccubeLProjHom (β := β)) (fun i => if ω i then z i else 0) Finset.univ
  change ctorProj _ = ∑ i, ctorProj _ at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact ctorProj_zero.symm

theorem ccubeL_sum_ite_const {J : ℕ} (ω : Fin J → Bool) (u : Fin (dimP β) → ℝ) :
    (∑ i, if ω i then u else 0) = ccubeWeight ω • u := by
  rw [← Finset.sum_filter, Finset.sum_const]
  rfl

/-- Paper: c:cube (hits are forward centres). -/
theorem ccubeL_fw (hP : IsPisot β) {W N J r : ℕ} {L : CCubeLLoc J} {b : Fin N → ℕ} (v : Fin N)
    {ξ υ : Fin (dimP β) → ℝ} {r₀ σ : ℝ} {h n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)}
    {O : Set (CTorV β)} (hext : L.ext = E₀.image (ccubeLSh h))
    (hO : ∀ p ∈ O, ∃ e ∈ E₀, ∀ p' : CTorV β, (∀ i, dist (p' i) (p i) < σ) →
      ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w)
    (hE₀ : ∀ e ∈ E₀, e.1 + e.2.1.length ≤ n₀) (hn₀ : b v + h + n₀ ≤ 2 * W)
    (href : ∀ i : Fin (J + 1), ∀ (q : CTorV β) (m n : ℕ) (yy : Fin (dimP β) → ℝ),
      (∀ k, |yy k - (ξ k + ((i : ℕ) • υ) k)| < (J + 1) * r₀) →
      (ctorA β)^[m] q = ctorProj yy → m + L.len ≤ n →
      ∀ w ∈ ccubeWords n q, CCubeHas (m + (L.ref i).1) (L.ref i).2.1 w)
    (hlen : b v + L.len ≤ 2 * W)
    (hmargin : ∀ e : Fin (dimP β) → ℝ, (∀ k, |e k| < (J + 1) * r₀) → ∀ n : ℕ, n ≤ J →
      ∀ k, |(Amul^[h] (e + n • υ)) k| < σ)
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β)
    (hc0 : ∀ j : Fin r, j.val = 0 → c j = 0)
    (ex : Fin (dimP β) → ℝ) (hex : ∀ k, |ex k| < r₀) (hx : (ctorA β)^[b v] x = ctorProj (ξ + ex))
    (ey : Fin J → Fin (dimP β) → ℝ) (hey : ∀ i k, |ey i k| < r₀)
    (hy : ∀ i, (ctorA β)^[b v] (y i) = ctorProj (υ + ey i))
    (hcj : ∀ j : Fin r, j.val ≠ 0 → (ctorA β)^[b v + h] (c j) + ctorProj (Amul^[h] ξ) ∈ O) :
    x ∈ ccubeKFw W (ccubeLData β L N b) c y v := by
  classical
  -- the chart coordinate of a vertex
  set Y : (Fin J → Bool) → Fin (dimP β) → ℝ := fun ω => ex + ∑ i, if ω i then ey i else 0 with hY
  have hYb : ∀ ω k, |Y ω k| < (J + 1) * r₀ := by
    intro ω k
    simp only [hY, Pi.add_apply, Finset.sum_apply]
    have h1 : |∑ i, (if ω i then ey i else 0) k| ≤ ∑ _i : Fin J, r₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      split_ifs
      · exact (hey i k).le
      · simp only [Pi.zero_apply, abs_zero]; exact (abs_nonneg _).trans (hex k).le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have := abs_add_le (ex k) (∑ i, (if ω i then ey i else 0) k)
    have h2 := hex k
    have : |ex k + ∑ i, (if ω i then ey i else 0) k| < (J + 1) * r₀ := by linarith
    convert this using 2
  have hvtx : ∀ ω, (ctorA β)^[b v] (ccubeVertex x y ω) =
      ctorProj (ξ + ccubeWeight ω • υ + Y ω) := by
    intro ω
    rw [ccubeL_iter_vertex, hx]
    have : (∑ i, if ω i then (ctorA β)^[b v] (y i) else 0) =
        ∑ i, if ω i then ctorProj (υ + ey i) else (0 : CTorV β) := by
      refine Finset.sum_congr rfl fun i _ => ?_; rw [hy i]
    rw [this, ccubeL_sum_ite_proj, ← ctorProj_add]
    congr 1
    have e2 : (∑ i, if ω i then υ + ey i else 0) =
        (∑ i, if ω i then υ else 0) + ∑ i, if ω i then ey i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
    rw [e2, ccubeL_sum_ite_const]
    show _ = ξ + ccubeWeight ω • υ + (ex + ∑ i, if ω i then ey i else 0)
    abel
  have hwt : ∀ ω : Fin J → Bool, ccubeWeight ω ≤ J := fun ω =>
    Nat.lt_succ_iff.1 (ccubeLWt ω).2
  refine ⟨fun j hj ω w hw => ?_, fun j hj => ?_⟩
  · -- the reference vertices
    have hcj0 : c j = 0 := hc0 j hj
    have hq : ccubeKVtx c y x ω j = ccubeVertex x y ω := by
      unfold ccubeKVtx; rw [hcj0, add_zero]
    rw [hq] at hw
    have hr := href (ccubeLWt ω) (ccubeVertex x y ω) (b v) (2 * W)
      (ξ + ccubeWeight ω • υ + Y ω) (fun k => by
        have := hYb ω k
        simp only [ccubeLWt, Pi.add_apply]
        rwa [show ξ k + (ccubeWeight ω • υ) k + Y ω k - (ξ k + (ccubeWeight ω • υ) k) = Y ω k
          by ring]) (hvtx ω) hlen w hw
    simp only [ccubeLData, ccubeLSh, ite_true]
    exact hr
  · -- the external vertices
    obtain ⟨e₀, he₀, hmar⟩ := hO _ (hcj j hj)
    refine ⟨ccubeLSh (b v) (ccubeLSh h e₀), ?_, fun ω w hw => ?_⟩
    · simp only [ccubeLData, hext, Finset.mem_image]
      exact ⟨ccubeLSh h e₀, ⟨e₀, he₀, rfl⟩, rfl⟩
    · simp only [ccubeLSh, ite_true]
      have hpt : (ctorA β)^[h] ((ctorA β)^[b v] (ccubeKVtx c y x ω j)) =
          ((ctorA β)^[b v + h] (c j) + ctorProj (Amul^[h] ξ)) +
            ctorProj (Amul^[h] (Y ω + ccubeWeight ω • υ)) := by
        unfold ccubeKVtx
        rw [show (ctorA β)^[b v] (ccubeVertex x y ω + c j) =
          (ctorA β)^[b v] (ccubeVertex x y ω) + (ctorA β)^[b v] (c j) from
          map_add (ccubeLIter (β := β) (b v)) _ _, hvtx ω]
        rw [show (ctorA β)^[h] (ctorProj (ξ + ccubeWeight ω • υ + Y ω) +
            (ctorA β)^[b v] (c j)) = (ctorA β)^[h] (ctorProj (ξ + ccubeWeight ω • υ + Y ω)) +
            (ctorA β)^[h] ((ctorA β)^[b v] (c j)) from map_add (ccubeLIter (β := β) h) _ _]
        rw [ctorA_iterate_proj, ← Function.iterate_add_apply, Nat.add_comm h (b v),
          show ξ + ccubeWeight ω • υ + Y ω = ξ + (Y ω + ccubeWeight ω • υ) by abel,
          ctorTor_Amul_iter_add, ctorProj_add]
        abel
      have hw' : ∀ w' ∈ ccubeWords n₀ ((ctorA β)^[b v + h] (ccubeKVtx c y x ω j)),
          CCubeHas e₀.1 e₀.2.1 w' := by
        refine hmar _ (fun i => ?_)
        have e3 : (ctorA β)^[b v + h] (ccubeKVtx c y x ω j) =
            (ctorA β)^[h] ((ctorA β)^[b v] (ccubeKVtx c y x ω j)) := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        rw [e3, hpt]
        exact (ccubeL_dist_proj _ _ i).trans_lt (hmargin _ (hYb ω) _ (hwt ω) i)
      have := ccubeL_has_of_restrict hP hn₀ (hE₀ e₀ he₀) hw' w hw
      rwa [Nat.add_assoc] at this

end GelfondSarnak.PisotNumeration
