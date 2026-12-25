import GelfondSarnak.PisotNumeration.CMatKInt
import GelfondSarnak.PisotNumeration.CCubeLFw

/-!
# Measurability of the positions and the forward reading (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: the position of a centre is a
measurable function of the base point, and a centre is active when the reference factor sees
the reference box and every other factor sees the success set of each of its conditions.

* `cmatK_pos_meas`: measurability of `{x | pos v x = o}`.
* `cmatK_fw_ext`, `cmatK_fw_dom`: the forward reading of the base state.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

section Meas

variable {ι St : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] {N n : ℕ}
  {pt : CTorV β → ι → CTorV β} {C : (i : ι) → κ i → CMatKCnd St} {b : Fin N → ℕ}

omit [Fintype ι] in
theorem cmatK_has_meas (hpt : ∀ x t i, pt (x + t) i = pt x i + t) (i : ι) (P : List ℕ → Prop) :
    MeasurableSet {x : CTorV β | ∀ w ∈ ccubeWords n (pt x i), P w} := by
  have he : (fun x => pt x i) = fun x => x + pt 0 i := by
    funext x
    have := hpt 0 x i
    rw [zero_add] at this
    rw [this, add_comm]
  have : {x : CTorV β | ∀ w ∈ ccubeWords n (pt x i), P w} =
      (fun x => x + pt 0 i) ⁻¹' {q | ∀ w ∈ ccubeWords n q, P w} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [show pt x i = x + pt 0 i from congrFun he x]
  rw [this]
  exact (measurable_add_const _) (ccube_measurableSet_forall n P)

theorem cmatK_dom_meas (hpt : ∀ x t i, pt (x + t) i = pt x i + t) (bv : ℕ) (s : St) :
    MeasurableSet {x : CTorV β | CMatKDom n (pt x) C bv s} := by
  classical
  have : {x : CTorV β | CMatKDom n (pt x) C bv s} =
      ⋂ i, ⋂ k, ⋃ a ∈ (C i k).alts,
        {x | ∀ w ∈ ccubeWords n (pt x i), CCubeHas (bv + a.1) (a.2 s) w} := by
    ext x
    simp [CMatKDom]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
    Finset.measurableSet_biUnion _ fun a _ => cmatK_has_meas hpt i _

/-- Paper: c:matrix-cube (the positions are measurable). -/
theorem cmatK_pos_meas [Fintype St] [DecidableEq St]
    (hpt : ∀ x t i, pt (x + t) i = pt x i + t)
    (huniq : ∀ q v s s', CMatKDom n (pt q) C (b v) s → CMatKDom n (pt q) C (b v) s' → s = s')
    (v : Fin N) (o : Option (Fin (Fintype.card St))) :
    MeasurableSet {x : CTorV β | cmatKPos n pt C b v x = o} := by
  classical
  rcases o with _ | k
  · have : {x : CTorV β | cmatKPos n pt C b v x = none} =
        ⋂ s, {x | CMatKDom n (pt x) C (b v) s}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro h s hs
        exact (cmatK_pos_ne_none.2 ⟨s, hs⟩) h
      · intro h
        exact cmatK_pos_none h
    rw [this]
    exact MeasurableSet.iInter fun s => (cmatK_dom_meas hpt _ s).compl
  · have : {x : CTorV β | cmatKPos n pt C b v x = some k} =
        {x | CMatKDom n (pt x) C (b v) ((Fintype.equivFin St).symm k)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        have hne : cmatKPos n pt C b v x ≠ none := by rw [h]; simp
        obtain ⟨s, hs⟩ := cmatK_pos_ne_none.1 hne
        rw [cmatK_pos_of_dom huniq hs] at h
        have : Fintype.equivFin St s = k := Option.some_injective _ h
        rw [← this, Equiv.symm_apply_apply]
        exact hs
      · intro h
        rw [cmatK_pos_of_dom huniq h, Equiv.apply_symm_apply]
    rw [this]
    exact cmatK_dom_meas hpt _ _

end Meas

/-! ### The forward reading -/

variable {ne : ℕ}

/-- The base state. -/
def cmatKS0 (ne : ℕ) : CMatKSt ne := fun _ => (false, false)

/-- Paper: c:matrix-cube (a nonreference condition is read at a point of its success set). -/
theorem cmatK_fw_ext (hP : IsPisot β) {L : CMatKLoc ne} {k : Option (Fin ne × Fin 3)}
    {h n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)} {O : Set (CTorV β)} {σ d : ℝ}
    (hR : CMatKRob β n₀ E₀ O σ d) (hlen : h + n₀ ≤ L.len)
    (halt : ∀ e ∈ E₀, ∃ a ∈ (cmatKExtC L k).alts, a.1 = h + e.1 ∧ a.2 (cmatKS0 ne) = e.2.1)
    {q : CTorV β} {bv n : ℕ} (hq : (ctorA β)^[bv + h] q ∈ O) (hn : bv + L.len ≤ n) :
    ∃ a ∈ (cmatKExtC L k).alts, ∀ w ∈ ccubeWords n q,
      CCubeHas (bv + a.1) (a.2 (cmatKS0 ne)) w := by
  obtain ⟨e, he, hhas⟩ := cmatK_rob_has hP hR hq (m := bv + h) (n := n) (by omega)
    (fun i => by rw [dist_self]; exact hR.1)
  obtain ⟨a, ha, ha1, ha2⟩ := halt e he
  refine ⟨a, ha, fun w hw => ?_⟩
  rw [ha1, ha2, ← Nat.add_assoc]
  exact hhas w hw

/-- Paper: c:matrix-cube (the base state is read at an active centre). -/
theorem cmatK_fw_dom {L : CMatKLoc ne} {ι' : Type} {pt : CTorV β → Unit ⊕ ι' → CTorV β}
    {x : CTorV β} {bv n : ℕ}
    (href : ∀ w ∈ ccubeWords n (pt x (Sum.inl ())),
      CCubeHas (bv + L.rpos) (L.rword (cmatKS0 ne)) w)
    (hext : ∀ (i : ι') (k : Option (Fin ne × Fin 3)), ∃ a ∈ (cmatKExtC L k).alts,
      ∀ w ∈ ccubeWords n (pt x (Sum.inr i)), CCubeHas (bv + a.1) (a.2 (cmatKS0 ne)) w) :
    CMatKDom n (pt x) (cmatKC L) bv (cmatKS0 ne) := by
  rintro (_ | i) k
  · exact ⟨(L.rpos, L.rword), Finset.mem_singleton_self _, href⟩
  · exact hext i k

end GelfondSarnak.PisotNumeration

/-!
# Active centres from chart boxes (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: if at the depth `b_v` the base
point lies in the box `box(ξ, r₀)` inside the reference box and every direction lies in
`box(υ, r₀)`, where the points `ξ + nυ` (`1 ≤ n ≤ J`) and the shifted offsets lie in the success
sets of all conditions with margin, then the base state is read at the centre `v`.

* `cmatK_fw_close`: a robust condition read at a point close to its success set.
* `cmatK_fw_vertex`: the base state at a centre.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {ne : ℕ}

/-- Paper: c:matrix-cube (a nonreference condition is read close to its success set). -/
theorem cmatK_fw_close (hP : IsPisot β) {L : CMatKLoc ne} {k : Option (Fin ne × Fin 3)}
    {h n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)} {O : Set (CTorV β)} {σ d : ℝ}
    (hR : CMatKRob β n₀ E₀ O σ d) (hlen : h + n₀ ≤ L.len)
    (halt : ∀ e ∈ E₀, ∃ a ∈ (cmatKExtC L k).alts, a.1 = h + e.1 ∧ a.2 (cmatKS0 ne) = e.2.1)
    {p q : CTorV β} (hp : p ∈ O) {bv n : ℕ}
    (hq : ∀ i, dist (((ctorA β)^[bv + h] q) i) (p i) < σ) (hn : bv + L.len ≤ n) :
    ∃ a ∈ (cmatKExtC L k).alts, ∀ w ∈ ccubeWords n q,
      CCubeHas (bv + a.1) (a.2 (cmatKS0 ne)) w := by
  obtain ⟨e, he, hhas⟩ := cmatK_rob_has hP hR hp (m := bv + h) (n := n) (by omega) hq
  obtain ⟨a, ha, ha1, ha2⟩ := halt e he
  refine ⟨a, ha, fun w hw => ?_⟩
  rw [ha1, ha2, ← Nat.add_assoc]
  exact hhas w hw

theorem cmatK_vtx_chart {J : ℕ} (x : CTorV β) (y : Fin J → CTorV β) {ξ υ : Fin (dimP β) → ℝ}
    {r₀ : ℝ} {bv : ℕ} (ex : Fin (dimP β) → ℝ) (hex : ∀ i, |ex i| < r₀)
    (hx : (ctorA β)^[bv] x = ctorProj (ξ + ex)) (ey : Fin J → Fin (dimP β) → ℝ)
    (hey : ∀ j i, |ey j i| < r₀) (hy : ∀ j, (ctorA β)^[bv] (y j) = ctorProj (υ + ey j))
    (ω : Fin J → Bool) :
    ∃ Y : Fin (dimP β) → ℝ, (∀ i, |Y i| < (J + 1) * r₀) ∧
      (ctorA β)^[bv] (ccubeVertex x y ω) = ctorProj (ξ + ccubeWeight ω • υ + Y) := by
  classical
  set Y : Fin (dimP β) → ℝ := ex + ∑ i, if ω i then ey i else 0 with hY
  refine ⟨Y, fun k => ?_, ?_⟩
  · simp only [hY, Pi.add_apply, Finset.sum_apply]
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
  · rw [ccubeL_iter_vertex, hx]
    have : (∑ i, if ω i then (ctorA β)^[bv] (y i) else 0) =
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

theorem cmatK_iter_chart (h : ℕ) (p : CTorV β) (z Y : Fin (dimP β) → ℝ) :
    (ctorA β)^[h] (ctorProj (z + Y) + p) =
      (ctorA β)^[h] (p + ctorProj z) + ctorProj (Amul^[h] Y) := by
  rw [show (ctorA β)^[h] (ctorProj (z + Y) + p) =
      (ctorA β)^[h] (ctorProj (z + Y)) + (ctorA β)^[h] p from map_add (ccubeLIter (β := β) h) _ _,
    show (ctorA β)^[h] (p + ctorProj z) =
      (ctorA β)^[h] p + (ctorA β)^[h] (ctorProj z) from map_add (ccubeLIter (β := β) h) _ _,
    ctorA_iterate_proj, ctorA_iterate_proj, ctorTor_Amul_iter_add, ctorProj_add]
  abel

theorem cmatK_weight_pos {J : ℕ} {ω : Fin J → Bool} (hω : ω ≠ fun _ => false) :
    1 ≤ ccubeWeight ω := by
  classical
  unfold ccubeWeight
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro h
  exact hω (funext fun i => by simpa using h (Finset.mem_univ i))


/-- Paper: c:matrix-cube (the base state is read at a centre seen in the chart boxes). -/
theorem cmatK_fw_vertex (hP : IsPisot β) {L : CMatKLoc ne}
    (hk nk : Option (Fin ne × Fin 3) → ℕ) (Ek : Option (Fin ne × Fin 3) → Finset (ℕ × List ℕ × List ℕ))
    (Ok : Option (Fin ne × Fin 3) → Set (CTorV β)) (σk dk : Option (Fin ne × Fin 3) → ℝ)
    (hRk : ∀ k, CMatKRob β (nk k) (Ek k) (Ok k) (σk k) (dk k))
    (hlenk : ∀ k, hk k + nk k ≤ L.len)
    (haltk : ∀ k, ∀ e ∈ Ek k, ∃ a ∈ (cmatKExtC L k).alts, a.1 = hk k + e.1 ∧
      a.2 (cmatKS0 ne) = e.2.1)
    {ξr : Fin (dimP β) → ℝ} {rr : ℝ}
    (hbox : ∀ (q : CTorV β) (m n : ℕ), (ctorA β)^[m] q ∈ ctorProj '' ctorBox ξr rr →
      m + L.len ≤ n → ∀ w ∈ ccubeWords n q, CCubeHas (m + L.rpos) (L.rword (cmatKS0 ne)) w)
    {J : ℕ} {υ : Fin (dimP β) → ℝ} {r₀ : ℝ} (hr₀ : r₀ ≤ rr)
    (hυ : ∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ k, (ctorA β)^[hk k] (ctorProj (ξr + n • υ)) ∈ Ok k)
    (hmargin : ∀ e : Fin (dimP β) → ℝ, (∀ i, |e i| < (J + 1) * r₀) →
      ∀ k i, |(Amul^[hk k] e) i| < σk k)
    {r : ℕ} {hr : 1 ≤ r} {S : Finset (Fin r)}
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β) (hc0 : c ⟨0, hr⟩ = 0)
    {bv n : ℕ} (hn : bv + L.len ≤ n)
    (ex : Fin (dimP β) → ℝ) (hex : ∀ i, |ex i| < r₀) (hx : (ctorA β)^[bv] x = ctorProj (ξr + ex))
    (ey : Fin J → Fin (dimP β) → ℝ) (hey : ∀ j i, |ey j i| < r₀)
    (hy : ∀ j, (ctorA β)^[bv] (y j) = ctorProj (υ + ey j))
    (hcj : ∀ j : Fin r, j ≠ ⟨0, hr⟩ → ∀ n : ℕ, n ≤ J → ∀ k,
      (ctorA β)^[hk k] ((ctorA β)^[bv] (c j) + ctorProj (ξr + n • υ)) ∈ Ok k) :
    CMatKDom n (cmatKPt (hr := hr) (S := S) c y x) (cmatKC L) bv (cmatKS0 ne) := by
  classical
  refine cmatK_fw_dom ?_ ?_
  · rw [cmatK_pt_inl hc0]
    refine hbox x bv n ⟨ξr + ex, fun i => ?_, hx.symm⟩ hn
    simp only [Pi.add_apply, add_sub_cancel_left]
    exact (hex i).trans_le hr₀
  · rintro ⟨⟨ω, j⟩, hp, -⟩ k
    obtain ⟨Y, hYb, hvtx⟩ := cmatK_vtx_chart x y ex hex hx ey hey hy ω
    have hwt : ccubeWeight ω ≤ J := Nat.lt_succ_iff.1 (ccubeLWt ω).2
    change ∃ a ∈ (cmatKExtC L k).alts, ∀ w ∈ ccubeWords n (ccubeVertex x y ω + c j),
      CCubeHas (bv + a.1) (a.2 (cmatKS0 ne)) w
    have hit : (ctorA β)^[bv + hk k] (ccubeVertex x y ω + c j) =
        (ctorA β)^[hk k] ((ctorA β)^[bv] (c j) + ctorProj (ξr + ccubeWeight ω • υ)) +
          ctorProj (Amul^[hk k] Y) := by
      rw [Nat.add_comm, Function.iterate_add_apply,
        show (ctorA β)^[bv] (ccubeVertex x y ω + c j) =
          (ctorA β)^[bv] (ccubeVertex x y ω) + (ctorA β)^[bv] (c j) from
          map_add (ccubeLIter (β := β) bv) _ _, hvtx]
      exact cmatK_iter_chart _ _ _ _
    by_cases hj : j = ⟨0, hr⟩
    · subst hj
      have hω : ω ≠ fun _ => false := fun h' => hp (by rw [h'])
      have hmem := hυ _ (cmatK_weight_pos hω) hwt k
      refine cmatK_fw_close hP (hRk k) (hlenk k) (haltk k) hmem (fun i => ?_) hn
      rw [hit, hc0, show (ctorA β)^[bv] (0 : CTorV β) = 0 from map_zero (ccubeLIter (β := β) bv),
        zero_add]
      exact (ccubeL_dist_proj _ _ i).trans_lt (hmargin Y hYb k i)
    · have hmem := hcj j hj _ hwt k
      refine cmatK_fw_close hP (hRk k) (hlenk k) (haltk k) hmem (fun i => ?_) hn
      rw [hit]
      exact (ccubeL_dist_proj _ _ i).trans_lt (hmargin Y hYb k i)

end GelfondSarnak.PisotNumeration
