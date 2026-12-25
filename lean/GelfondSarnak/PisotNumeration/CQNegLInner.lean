import GelfondSarnak.PisotNumeration.CQNegInner
import GelfondSarnak.PisotNumeration.CCubeLInner
import GelfondSarnak.PisotNumeration.CCarryChain
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Paired forward centres from joint hits (`c:quadratic-cube`)

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "Place the base near `z_j`
and every direction near the progression step. Reference vertices of weight `i` have cost
`C_{j+i}`, while every external stream has one common word and change, by the margin. Fixed
product boxes force this finite list."

The second reading is read in its own chart: there is an additive map `ψ` of lift vectors with
`A^{b₂ v} Φ z = π(ψ l)` whenever `A^{b v} z = π(l)` (`ψ = ε𝓡A^δ`, by `cqn_comm`), which maps the
chart box of radius `r₀` into the second chart box of radius `r₂`, the chart point `ξ` to `ξ₂`
and the direction step `υ` to `υ₂` modulo the lattice.

* `cqn_ref_robust`: a change that is robust (all codings of all points within `σ` carry it) at
  the point `π(A^h ξ)` gives reference windows on a box of radius `(J+1) r` around every
  `ξ + iυ`, under the margin condition.
* `cqn_L_inner`: at every joint hit (base and directions in their boxes, all external offsets
  in their success sets in both readings) the base is a paired forward point; hence
  `|∫G| ≤ exp(−2N₀‖θ₀m‖²) + vol(E) + vol{fewer than N₀ joint hits}`.

The chart of the second reading ("Translation by `u_k = (−β^k, 0)` changes the second reading
by `𝓡u_k = (0, β^k) = (−β^{−k}, 0) (mod Γ)`. In centre coordinates `z = M^{−k}y`, both
readings `z, 𝓡z` therefore receive the displacement `u = (−1, 0) (mod Γ)`.") and the span
step are also here.

In the formalization the second reading of the level-`T` point `x` is `Z(Φx)`,
`Φ = s M^{−(3W+1)} 𝓡` (`cqnPhi`). This file provides the interface between the two readings
needed by `cqn_L_inner`:

* `cqn_chart`: if `A^b z = π(l)` and `b + δ + b₂ = 3W + 1`, then
  `A^{b₂} Φ z = π(ε 𝓡 A^δ l)` with `ε = s(−1)^{b+δ}`: the second chart is the image of the first
  chart under the real linear map `cqnPsi = ε𝓡A^δ`, additive (`cqnPsi_add`);
* `cqn_sign_const`: the sign `ε` is the same at all centres of one parity;
* `cqn_trans_compat`: the translations of two placed structures with relative shifts `β^{−K₁}`,
  `β^{−K₂}` correspond under `Φ` when `b v + K₁ + b₂ v + K₂ = 3W + 1` and `s = (−1)^{b v + K₁}`;
* `cqn_valid`: validity of placed data whose depths are separated in either order (the second
  reading's depths decrease with the centre).

* `cqn_span_endpoint`: "Modulo the integer span of the `L_j`, their recurrence and the first
  `b` equal costs force every cost to agree. The endpoint difference `a` therefore belongs to
  that span" (by `ccarry_propagate` in `ℤ ⧸ span{L_j}`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:quadratic-cube (the reference windows of the second reading). -/
theorem cqn_ref_robust (hP : IsPisot β) {J : ℕ} {ξ υ : Fin (dimP β) → ℝ} {r σ : ℝ} {h n₀ : ℕ}
    {e : ℕ × List ℕ × List ℕ} (he : e.1 + e.2.1.length ≤ n₀)
    (hrob : ∀ p' : CTorV β, (∀ i, dist (p' i) (ctorProj (Amul^[h] ξ) i) < σ) →
      ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w)
    (hmargin : ∀ e' : Fin (dimP β) → ℝ, (∀ k, |e' k| < (J + 1) * r) → ∀ n : ℕ, n ≤ J →
      ∀ k, |(Amul^[h] (e' + n • υ)) k| < σ) {len : ℕ} (hlen : h + n₀ ≤ len) :
    ∀ i : Fin (J + 1), ∀ (q : CTorV β) (m n : ℕ) (yy : Fin (dimP β) → ℝ),
      (∀ k, |yy k - (ξ k + ((i : ℕ) • υ) k)| < (J + 1) * r) →
      (ctorA β)^[m] q = ctorProj yy → m + len ≤ n →
      ∀ w ∈ ccubeWords n q, CCubeHas (m + (ccubeLSh h e).1) (ccubeLSh h e).2.1 w := by
  intro i q m n yy hyy hq hmn w hw
  set e' : Fin (dimP β) → ℝ := yy - ξ - (i : ℕ) • υ with he'
  have he'b : ∀ k, |e' k| < (J + 1) * r := fun k => by
    simp only [he', Pi.sub_apply]; rw [sub_sub]; exact hyy k
  have hi : (i : ℕ) ≤ J := Nat.lt_succ_iff.1 i.2
  have hpt : (ctorA β)^[m + h] q = ctorProj (Amul^[h] ξ) + ctorProj (Amul^[h] (e' + (i : ℕ) • υ)) := by
    rw [Nat.add_comm, Function.iterate_add_apply, hq, ctorA_iterate_proj, ← ctorProj_add,
      ← ctorTor_Amul_iter_add]
    congr 2
    simp only [he']; abel
  have hw' : ∀ w' ∈ ccubeWords n₀ ((ctorA β)^[m + h] q), CCubeHas e.1 e.2.1 w' := by
    refine hrob _ fun k => ?_
    rw [hpt]
    exact (ccubeL_dist_proj _ _ k).trans_lt (hmargin e' he'b _ hi k)
  have := ccubeL_has_of_restrict hP (show m + h + n₀ ≤ n by omega) he hw' w hw
  simpa [ccubeLSh, Nat.add_assoc] using this

variable {q : CQuadData}

set_option maxHeartbeats 800000 in
/-- Paper: c:quadratic-cube (the paired bound at fixed offsets and directions). -/
theorem cqn_L_inner {J₀ : ℕ} {a : Fin (dimP q.β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP q.β) → ℤ} (hmark : CCubeKMarker q.β J₀ a ε c₀) {W N J r : ℕ} {s : ℤ}
    {L₁ L₂ : CCubeLLoc J} {b b₂ : Fin N → ℕ}
    (hD₁ : CCubeKValid q.β W (ccubeLData q.β L₁ N b))
    (hD₂ : CCubeKValid q.β W (ccubeLData q.β L₂ N b₂))
    (htr : ∀ v, cqnPhi q W s (ccubeKTrans (ccubeLData q.β L₁ N b) v) =
      ccubeKTrans (ccubeLData q.β L₂ N b₂) v)
    (hr : 0 < r) (hJ : 1 ≤ J) (θ : Fin r → ℝ) (mph : ℝ)
    (hm : ∀ v, ccubeKPh (θ ⟨0, hr⟩) (ccubeLData q.β L₁ N b) v +
      ccubeKPh (θ ⟨0, hr⟩) (ccubeLData q.β L₂ N b₂) v = θ ⟨0, hr⟩ * mph)
    -- the first reading
    {ξ υ : Fin (dimP q.β) → ℝ} {r₀ σ : ℝ} {h n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)}
    {O : Set (CTorV q.β)} (hext : L₁.ext = E₀.image (ccubeLSh h))
    (hO : ∀ p ∈ O, ∃ e ∈ E₀, ∀ p' : CTorV q.β, (∀ i, dist (p' i) (p i) < σ) →
      ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w)
    (hE₀ : ∀ e ∈ E₀, e.1 + e.2.1.length ≤ n₀) (hn₀ : ∀ v, b v + h + n₀ ≤ 2 * W)
    (href : ∀ i : Fin (J + 1), ∀ (p : CTorV q.β) (m n : ℕ) (yy : Fin (dimP q.β) → ℝ),
      (∀ k, |yy k - (ξ k + ((i : ℕ) • υ) k)| < (J + 1) * r₀) →
      (ctorA q.β)^[m] p = ctorProj yy → m + L₁.len ≤ n →
      ∀ w ∈ ccubeWords n p, CCubeHas (m + (L₁.ref i).1) (L₁.ref i).2.1 w)
    (hlen : ∀ v, b v + L₁.len ≤ 2 * W)
    (hmargin : ∀ e : Fin (dimP q.β) → ℝ, (∀ k, |e k| < (J + 1) * r₀) → ∀ n : ℕ, n ≤ J →
      ∀ k, |(Amul^[h] (e + n • υ)) k| < σ)
    -- the second reading
    {ξ₂ υ₂ : Fin (dimP q.β) → ℝ} {r₂ σ₂ : ℝ} {h₂ n₂ : ℕ} {E₂ : Finset (ℕ × List ℕ × List ℕ)}
    {O₂ : Set (CTorV q.β)} (hext₂ : L₂.ext = E₂.image (ccubeLSh h₂))
    (hO₂ : ∀ p ∈ O₂, ∃ e ∈ E₂, ∀ p' : CTorV q.β, (∀ i, dist (p' i) (p i) < σ₂) →
      ∀ w ∈ ccubeWords n₂ p', CCubeHas e.1 e.2.1 w)
    (hE₂ : ∀ e ∈ E₂, e.1 + e.2.1.length ≤ n₂) (hn₂ : ∀ v, b₂ v + h₂ + n₂ ≤ 2 * W)
    (href₂ : ∀ i : Fin (J + 1), ∀ (p : CTorV q.β) (m n : ℕ) (yy : Fin (dimP q.β) → ℝ),
      (∀ k, |yy k - (ξ₂ k + ((i : ℕ) • υ₂) k)| < (J + 1) * r₂) →
      (ctorA q.β)^[m] p = ctorProj yy → m + L₂.len ≤ n →
      ∀ w ∈ ccubeWords n p, CCubeHas (m + (L₂.ref i).1) (L₂.ref i).2.1 w)
    (hlen₂ : ∀ v, b₂ v + L₂.len ≤ 2 * W)
    (hmargin₂ : ∀ e : Fin (dimP q.β) → ℝ, (∀ k, |e k| < (J + 1) * r₂) → ∀ n : ℕ, n ≤ J →
      ∀ k, |(Amul^[h₂] (e + n • υ₂)) k| < σ₂)
    -- the chart of the second reading
    (ψ : (Fin (dimP q.β) → ℝ) → (Fin (dimP q.β) → ℝ))
    (hψ : ∀ v (z : CTorV q.β) (l : Fin (dimP q.β) → ℝ), (ctorA q.β)^[b v] z = ctorProj l →
      (ctorA q.β)^[b₂ v] (cqnPhi q W s z) = ctorProj (ψ l))
    (hψadd : ∀ l l', ψ (l + l') = ψ l + ψ l') (hξ₂ : ψ ξ = ξ₂)
    (hυ₂ : ∀ l, ctorProj (ψ υ + l) = ctorProj (υ₂ + l))
    (hψr : ∀ e : Fin (dimP q.β) → ℝ, (∀ k, |e k| < r₀) → ∀ k, |ψ e k| < r₂)
    -- offsets, directions, regularity
    (c : Fin r → CTorV q.β) (y : Fin J → CTorV q.β) (hc0 : ∀ j : Fin r, j.val = 0 → c j = 0)
    (E : Set (CTorV q.β)) (hE : MeasurableSet E)
    (hreg : ∀ x ∉ E, CCubeKReg q.β J₀ a ε c₀ W (ccubeLData q.β L₁ N b) c y x ∧
      CCubeKReg q.β J₀ a ε c₀ W (ccubeLData q.β L₂ N b₂) (fun j => cqnPhi q W s (c j))
        (fun i => cqnPhi q W s (y i)) (cqnPhi q W s x))
    {Lt : ℕ} (f : Fin Lt → Fin N) (hf : Function.Injective f)
    (hS : ∀ j, ∀ j' : Fin r, j'.val ≠ 0 →
      (ctorA q.β)^[b (f j) + h] (c j') + ctorProj (Amul^[h] ξ) ∈ O ∧
      (ctorA q.β)^[b₂ (f j) + h₂] (cqnPhi q W s (c j')) + ctorProj (Amul^[h₂] ξ₂) ∈ O₂)
    (m₀ : ℕ) (e : Fin Lt → ℕ) (hme : ∀ j, m₀ + e j = b (f j)) {δ : ℝ} (N₀ : ℕ)
    (hN₀ : (N₀ : ℝ) ≤ δ * Lt) :
    ‖∫ x, ccubeProd (cqnPair q W s (ccubeZs W)) θ c y x‖ ≤
      Real.exp (-2 * N₀ * distZ (θ ⟨0, hr⟩ * mph) ^ 2) + (volume E).toReal +
        (volume (Prod.mk y ⁻¹' ccubeLJointBad q.β ξ υ r₀ δ m₀ e)).toReal := by
  classical
  have hP := q.isPisot
  refine (cqn_inner_bound hmark hD₁ hD₂ htr hr hJ θ mph hm c y E hE hreg N₀).trans ?_
  gcongr
  · exact measure_ne_top _ _
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_preimage, ccubeLJointBad, Set.mem_ofPred_eq]
    by_contra hge
    push Not at hge
    have hcnt : N₀ ≤ cqnCount W s (ccubeLData q.β L₁ N b) (ccubeLData q.β L₂ N b₂) c y x := by
      have h1 : (N₀ : ℝ) ≤ ((Finset.univ.filter fun j : Fin Lt =>
          (ctorA q.β)^[m₀ + e j] x ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA q.β)^[m₀ + e j] (y i) ∈ ctorProj '' ctorBox υ r₀).card : ℝ) :=
        hN₀.trans hge
      have h2 : N₀ ≤ (Finset.univ.filter fun j : Fin Lt =>
          (ctorA q.β)^[m₀ + e j] x ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA q.β)^[m₀ + e j] (y i) ∈ ctorProj '' ctorBox υ r₀).card := by
        exact_mod_cast h1
      refine h2.trans ?_
      unfold cqnCount
      refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun i _ j _ hij => hf hij)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨⟨X, hX, hXe⟩, hyj⟩ := hj
      choose Y hY hYe using hyj
      rw [hme j] at hXe hYe
      have hx1 : (ctorA q.β)^[b (f j)] x = ctorProj (ξ + (X - ξ)) := by
        rw [← hXe]; congr 1; abel
      have hy1 : ∀ i, (ctorA q.β)^[b (f j)] (y i) = ctorProj (υ + (Y i - υ)) := fun i => by
        rw [← hYe i]; congr 1; abel
      refine ⟨?_, ?_⟩
      · exact ccubeL_fw hP (f j) hext hO hE₀ (hn₀ _) href (hlen _) hmargin c y x hc0
          (X - ξ) (fun k => by simpa using hX k) hx1 (fun i => Y i - υ)
          (fun i k => by simpa using hY i k) hy1 (fun j' hj' => (hS j j' hj').1)
      · have hx2 : (ctorA q.β)^[b₂ (f j)] (cqnPhi q W s x) = ctorProj (ξ₂ + ψ (X - ξ)) := by
          rw [hψ (f j) x _ hx1, hψadd, hξ₂]
        have hy2 : ∀ i, (ctorA q.β)^[b₂ (f j)] (cqnPhi q W s (y i)) =
            ctorProj (υ₂ + ψ (Y i - υ)) := fun i => by
          rw [hψ (f j) (y i) _ (hy1 i), hψadd, hυ₂]
        have hc02 : ∀ j' : Fin r, j'.val = 0 → cqnPhi q W s (c j') = 0 := by
          intro j' hj'
          rw [hc0 j' hj', ← cqnPhiHom_apply, map_zero]
        exact ccubeL_fw hP (f j) hext₂ hO₂ hE₂ (hn₂ _) href₂ (hlen₂ _) hmargin₂
          (fun j' => cqnPhi q W s (c j')) (fun i => cqnPhi q W s (y i)) (cqnPhi q W s x) hc02
          (ψ (X - ξ)) (hψr _ fun k => by simpa using hX k) hx2 (fun i => ψ (Y i - υ))
          (fun i => hψr _ fun k => by simpa using hY i k) hy2 (fun j' hj' => (hS j j' hj').2)
    omega

/-! ### The chart of the second reading -/

/-- The chart map `ε 𝓡 A^δ` of lift vectors. -/
def cqnPsi (q : CQuadData) (ε : ℤ) (δ : ℕ) (l : Fin (dimP q.β) → ℝ) : Fin (dimP q.β) → ℝ :=
  cqnAct q (ε • cqnRefl q) (Amul^[δ] l)

theorem cqnPsi_add (ε : ℤ) (δ : ℕ) (l l' : Fin (dimP q.β) → ℝ) :
    cqnPsi q ε δ (l + l') = cqnPsi q ε δ l + cqnPsi q ε δ l' := by
  unfold cqnPsi cqnAct
  rw [ctorTor_Amul_iter_add, Matrix.mulVec_add]

/-- Paper: c:quadratic-cube (the second chart). -/
theorem cqn_chart (hq : q.σ = -1) (W : ℕ) (s : ℤ) {b b₂ δ : ℕ} (hb : b + δ + b₂ = 3 * W + 1)
    (z : CTorV q.β) (l : Fin (dimP q.β) → ℝ) (hz : (ctorA q.β)^[b] z = ctorProj l) :
    (ctorA q.β)^[b₂] (cqnPhi q W s z) = ctorProj (cqnPsi q (s * (-1) ^ (b + δ)) δ l) := by
  rw [cqn_comm hq W s (n := b₂) (m := b + δ) (by omega) z, Nat.add_comm b δ,
    Function.iterate_add_apply, hz, ctorA_iterate_proj, cqn_endo_proj]
  rw [Nat.add_comm δ b]
  rfl

/-- The sign of the chart is the same at centres of one parity. -/
theorem cqn_sign_const (s : ℤ) {b b' δ : ℕ} (h : b % 2 = b' % 2) :
    s * (-1 : ℤ) ^ (b + δ) = s * (-1) ^ (b' + δ) := by
  congr 1
  rw [← Nat.mod_add_div b 2, ← Nat.mod_add_div b' 2, h]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The relative shift `β^{−K}` placed at the depth `b`. -/
theorem cqn_shift_place (K b : ℕ) :
    (1 / q.β ^ K) / q.β ^ b = 1 / q.β ^ (b + K) := by
  rw [div_div, ← pow_add, Nat.add_comm K b]

/-- Paper: c:quadratic-cube (the paired translation). -/
theorem cqn_trans_compat (hq : q.σ = -1) {J N W : ℕ} {L₁ L₂ : CCubeLLoc J} {K₁ K₂ : ℕ}
    (hs₁ : L₁.s = 1 / q.β ^ K₁) (hs₂ : L₂.s = 1 / q.β ^ K₂) {b b₂ : Fin N → ℕ}
    (hb : ∀ v, b v + K₁ + (b₂ v + K₂) = 3 * W + 1) {s : ℤ}
    (hsv : ∀ v, s = (-1) ^ (b v + K₁)) (v : Fin N) :
    cqnPhi q W s (ccubeKTrans (ccubeLData q.β L₁ N b) v) =
      ccubeKTrans (ccubeLData q.β L₂ N b₂) v := by
  unfold ccubeKTrans
  simp only [ccubeLData, hs₁, hs₂, cqn_shift_place]
  rw [hsv v]
  exact cqn_phi_trans hq W (hb v)

/-- Validity of placed data with depths separated in either order. -/
theorem cqn_valid {J N W : ℕ} {L : CCubeLLoc J} (hL : CCubeLLocValid q.β L)
    {b : Fin N → ℕ} (hb : ∀ v, W ≤ b v ∧ b v + L.len ≤ 2 * W)
    (hsep : ∀ v v' : Fin N, v ≠ v' → b v + L.len ≤ b v' ∨ b v' + L.len ≤ b v) :
    CCubeKValid q.β W (ccubeLData q.β L N b) := by
  have hβ : 0 < q.β := by linarith [q.isPisot.2.1]
  obtain ⟨hs, href, hext⟩ := hL
  refine ⟨fun v ω => ccubeL_band_sh hβ (href _) (hb v).2, ?_, ?_, ?_, ?_⟩
  · intro v e he
    simp only [ccubeLData, Finset.mem_image] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ccubeL_band_sh hβ (hext e' he') (hb v).2
  · intro v; exact div_pos hs (pow_pos hβ _)
  · intro v; exact hb v
  · intro v v' hvv'
    simp only [ccubeLData]
    exact hsep v v' hvv'

/-! ### The span of the order-`b` cost differences -/

/-- The order-`b` difference `L_j` of a cost sequence. -/
def cqnOrderDiff (b : ℕ) (C : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (b + 1), (-1) ^ i * (b.choose i : ℤ) * C (j + i)

/-- The set of the order-`b` differences `L_j`, `j + b ≤ N`. -/
def cqnDiffSet (b N : ℕ) (C : ℕ → ℤ) : Set ℤ :=
  {m | ∃ j : ℕ, j + b ≤ N ∧ m = cqnOrderDiff b C j}

/-- Paper: c:quadratic-cube (the endpoint difference lies in the span of the `L_j`). -/
theorem cqn_span_endpoint {b N : ℕ} (hb : 1 ≤ b) (C : ℕ → ℤ)
    (hfirst : ∀ i : ℕ, i < b → C i = C 0) :
    C N - C 0 ∈ Ideal.span (cqnDiffSet b N C) := by
  set I : Ideal ℤ := Ideal.span (cqnDiffSet b N C) with hI
  set R' : ℕ → ℤ ⧸ I := fun k => Ideal.Quotient.mk I (C k) with hR'
  have hwin : ∀ j : ℕ, j + b ≤ N →
      ∑ i ∈ Finset.range (b + 1), (-1 : ℤ ⧸ I) ^ i * (b.choose i : ℤ ⧸ I) * R' (j + i) = 0 := by
    intro j hj
    have hmem : cqnOrderDiff b C j ∈ I := Ideal.subset_span ⟨j, hj, rfl⟩
    have h0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
    rw [← h0]
    simp only [cqnOrderDiff, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, hR']
  have hfirst' : ∀ i : ℕ, i < b → R' i = R' 0 := fun i hi => by
    simp only [hR', hfirst i hi]
  have := ccarry_propagate hb R' (R' 0) hwin hfirst' N le_rfl
  have h2 : Ideal.Quotient.mk I (C N - C 0) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 this
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

/-- Paper: c:quadratic-cube (a prescribed endpoint difference lies in the span). -/
theorem cqn_span_endpoint_of_diff {b N : ℕ} (hb : 1 ≤ b) (C : ℕ → ℤ) {d : ℤ}
    (hfirst : ∀ i : ℕ, i < b → C i = C 0) (hd : C N - C 0 = d) :
    d ∈ Ideal.span (cqnDiffSet b N C) :=
  hd ▸ cqn_span_endpoint hb C hfirst

/-- The set of order-`b` differences is finite. -/
theorem cqn_diffSet_finite (b N : ℕ) (C : ℕ → ℤ) : (cqnDiffSet b N C).Finite := by
  have : cqnDiffSet b N C ⊆ (Finset.range (N + 1)).image (cqnOrderDiff b C) := by
    rintro m ⟨j, hj, rfl⟩
    exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
  exact (Finset.finite_toSet _).subset this

end GelfondSarnak.PisotNumeration
