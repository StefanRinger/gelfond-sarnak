import GelfondSarnak.PisotNumeration.CCubeKOrbit
import GelfondSarnak.PisotNumeration.CCubeKPhase
import GelfondSarnak.PisotNumeration.CCubeFactor

/-!
# Forward and changed domains of the cube and their goodness (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "At a center define the forward domain
by these finite reference prescriptions and by a common admissible external word at every vertex
of each external offset. Translation of the base by `p(β^kΔ)` maps it bijectively onto the
changed domain. The domains are disjoint already at the first reference vertex … Different
centers have disjoint windows, so their changes commute and preserve applicability. … Every
external digit increment is then the same at all its vertices and cancels. The reference
alternating increment is exactly `mθ₀`."

Data (`CCubeKData`): for every center `v` a band `[lo v, hi v)` of word places, a shift
`s_v > 0`, at every vertex `ω` a reference change `ref v ω = (p, P, P')`, and a finite set
`ext v` of admissible external changes; all guarded, inside the band, with `δ = s_v`
(`CCubeKValid`). The translation is `t_v = π(physPoint(−s_v))`.

* `ccubeKFw`/`ccubeKBw`: the forward/changed domains, *word predicates* on the base `x`: every
  coding word of every reference vertex `x + ω·y + c_j` (`j = 0`) carries `P` (resp. `P'`), and for
  every external offset `j ≠ 0` one admissible change `e` (common to all `ω`) has its original
  (resp. changed) word in all coding words of all vertices `x + ω·y + c_j`.
* `CCubeKReg`: every vertex is read below a marker above all bands, with genericity and margin.
* `ccubeK_good`: under `CCubeKValid`, existence of codings, and `CCubeKReg`, the base `x` is
  good for the orbit structure of `CCubeOrbit` with phases `a_v = θ₀ ∑_ω (−1)^{|ω|}(ΣP' − ΣP)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {r J N : ℕ}

/-- The vertex `x + ω·y + c_j`. -/
def ccubeKVtx (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β) (ω : Fin J → Bool)
    (j : Fin r) : CTorV β :=
  ccubeVertex x y ω + c j

/-- The data of the changes at `N` centers. -/
structure CCubeKData (J N : ℕ) where
  /-- The shift `s_v` of the translation at `v` -/
  s : Fin N → ℝ
  /-- The band `[lo v, hi v)` of word places -/
  lo : Fin N → ℕ
  hi : Fin N → ℕ
  /-- The reference change at the vertex `ω` -/
  ref : Fin N → (Fin J → Bool) → ℕ × List ℕ × List ℕ
  /-- The admissible external changes -/
  ext : Fin N → Finset (ℕ × List ℕ × List ℕ)

variable (β) in
/-- A change at the center `v`: guarded, inside the band, with shift `s_v`. -/
def CCubeKBand (n : ℕ) (D : CCubeKData J N) (v : Fin N) (e : ℕ × List ℕ × List ℕ) : Prop :=
  CCubeKChange β n e ∧ D.lo v ≤ e.1 ∧ e.1 + e.2.1.length ≤ D.hi v ∧ ccubeKDelta β e = D.s v

variable (β) in
/-- Validity of the data at the depth `2W`. -/
def CCubeKValid (W : ℕ) (D : CCubeKData J N) : Prop :=
  (∀ v ω, CCubeKBand β (2 * W) D v (D.ref v ω)) ∧
    (∀ v, ∀ e ∈ D.ext v, CCubeKBand β (2 * W) D v e) ∧ (∀ v, 0 < D.s v) ∧
    (∀ v, W ≤ D.lo v ∧ D.hi v ≤ 2 * W) ∧ ∀ v v', v ≠ v' → D.hi v ≤ D.lo v' ∨ D.hi v' ≤ D.lo v

/-- The domain predicate; `b = true`: forward (original words), `b = false`: changed. -/
def ccubeKDom (W : ℕ) (D : CCubeKData J N) (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (b : Bool) (v : Fin N) : Set (CTorV β) :=
  {x | (∀ j : Fin r, j.val = 0 → ∀ ω, ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x ω j),
      CCubeHas (D.ref v ω).1 (if b then (D.ref v ω).2.1 else (D.ref v ω).2.2) w) ∧
    ∀ j : Fin r, j.val ≠ 0 → ∃ e ∈ D.ext v, ∀ ω, ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x ω j),
      CCubeHas e.1 (if b then e.2.1 else e.2.2) w}

/-- The forward domain at `v`. -/
abbrev ccubeKFw (W : ℕ) (D : CCubeKData J N) (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (v : Fin N) : Set (CTorV β) := ccubeKDom W D c y true v

/-- The changed domain at `v`. -/
abbrev ccubeKBw (W : ℕ) (D : CCubeKData J N) (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (v : Fin N) : Set (CTorV β) := ccubeKDom W D c y false v

/-- The translation `t_v = π(physPoint(−s_v))`. -/
def ccubeKTrans (D : CCubeKData J N) (v : Fin N) : CTorV β := ctorProj (physPoint β (-D.s v))

/-- The phase `a_v = θ₀ ∑_ω (−1)^{|ω|} (ΣP' − ΣP)`. -/
def ccubeKPh (θ₀ : ℝ) (D : CCubeKData J N) (v : Fin N) : ℝ :=
  θ₀ * ∑ ω, ccubeKSign ω *
    (((((D.ref v ω).2.2.sum : ℕ) : ℤ) - (((D.ref v ω).2.1.sum : ℕ) : ℤ) : ℤ) : ℝ)

variable (β) in
/-- Regularity of the base: every vertex is read below a marker at a depth `m` above all bands,
with a generic forced remainder and room for all translations inside the marker box. -/
def CCubeKReg (J₀ : ℕ) (a : Fin (dimP β) → ℝ) (ε : ℝ) (c₀ : Fin (dimP β) → ℤ) (W : ℕ)
    (D : CCubeKData J N) (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β) : Prop :=
  ∀ ω j, ∃ (m : ℕ) (yy : Fin (dimP β) → ℝ), m + J₀ ≤ 2 * W ∧ (∀ v, m + J₀ ≤ D.lo v) ∧
    yy ∈ ctorBox a (ε / 2) ∧ (ctorA β)^[m] (ccubeKVtx c y x ω j) = ctorProj yy ∧
    (betaMap β)^[2 * W - (m + J₀)] (ccubeKRem β J₀ c₀ yy) ≠ 0 ∧
    ∀ k, β ^ m * (∑ v, D.s v) * |eta β k| < ε / 2

/-! ### Elementary facts -/

theorem ccubeK_vtx_add (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x t : CTorV β)
    (ω : Fin J → Bool) (j : Fin r) : ccubeKVtx c y (x + t) ω j = ccubeKVtx c y x ω j + t := by
  unfold ccubeKVtx; rw [ccubeK_vertex_add]; abel

/-- `t ↦ π(physPoint t)` as an additive map. -/
def ccubeKLine : ℝ →+ CTorV β where
  toFun t := ctorProj (physPoint β t)
  map_zero' := by
    have : physPoint β 0 = 0 := by funext k; simp [physPoint]
    rw [this, ctorProj_zero]
  map_add' a b := by rw [← ccubeK_physPoint_add, ctorProj_add]

theorem ccubeK_shift_eq (D : CCubeKData J N) (x : CTorV β) (η : Fin N → ℤ) :
    ccubeShift (ccubeKTrans D) x η = x + ctorProj (physPoint β (-∑ v, (η v : ℝ) * D.s v)) := by
  unfold ccubeShift ccubeKTrans
  congr 1
  have h1 : ∀ v, η v • ctorProj (physPoint β (-D.s v)) =
      (ccubeKLine (β := β)) (-((η v : ℝ) * D.s v)) := by
    intro v
    change η v • ccubeKLine (β := β) (-D.s v) = _
    rw [← map_zsmul, zsmul_eq_mul]; congr 1; ring
  simp_rw [h1, ← map_sum, ← Finset.sum_neg_distrib]
  rfl

/-- The reverse change `(p, P', P)`. -/
def ccubeKRev (e : ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List ℕ := (e.1, e.2.2, e.2.1)

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_delta_rev {e : ℕ × List ℕ × List ℕ} (hlen : e.2.2.length = e.2.1.length) :
    ccubeKDelta β (ccubeKRev e) = -ccubeKDelta β e := by
  unfold ccubeKDelta ccubeKRev; simp only; rw [hlen]; ring

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_change_rev {n : ℕ} {e : ℕ × List ℕ × List ℕ} (h : CCubeKChange β n e) :
    CCubeKChange β n (ccubeKRev e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h2, h1, h3.symm, by simp only [ccubeKRev]; rw [h3]; exact h4⟩

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_ne_of_band {n : ℕ} {D : CCubeKData J N} {v : Fin N} {e : ℕ × List ℕ × List ℕ}
    (he : CCubeKBand β n D v e) (hs : 0 < D.s v) : e.2.1 ≠ e.2.2 := by
  intro h
  have := he.2.2.2
  unfold ccubeKDelta at this
  rw [h, sub_self, zero_div] at this
  linarith

/-- The two domains are disjoint (at the reference vertex `ω = 0`). -/
theorem ccubeK_dom_disj {W : ℕ} {D : CCubeKData J N} (hD : CCubeKValid β W D) (hr : 0 < r)
    (hex : ∀ q : CTorV β, (ccubeWords (2 * W) q).Nonempty) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) (v : Fin N) : Disjoint (ccubeKFw W D c y v) (ccubeKBw W D c y v) := by
  rw [Set.disjoint_left]
  intro x hf hb
  set ω : Fin J → Bool := fun _ => false
  obtain ⟨w, hw⟩ := hex (ccubeKVtx c y x ω ⟨0, hr⟩)
  have h1 := hf.1 ⟨0, hr⟩ rfl ω w hw
  have h2 := hb.1 ⟨0, hr⟩ rfl ω w hw
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  exact ccubeK_ne_of_band (hD.1 v ω) (hD.2.2.1 v)
    (ccubeK_has_unique (hD.1 v ω).1.2.2.1 h1 h2)

open Classical in
/-- The admissible external change chosen at `(v, j)` for the domain `b`. -/
def ccubeKExtCh (W : ℕ) (D : CCubeKData J N) (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (x : CTorV β) (v : Fin N) (j : Fin r) (b : Bool) : ℕ × List ℕ × List ℕ :=
  if h : ∃ e ∈ D.ext v, ∀ ω, ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x ω j),
      CCubeHas e.1 (if b then e.2.1 else e.2.2) w then h.choose else (0, [], [])

theorem ccubeK_extCh_spec {W : ℕ} {D : CCubeKData J N} {c : Fin r → CTorV β}
    {y : Fin J → CTorV β} {x : CTorV β} {v : Fin N} {j : Fin r} {b : Bool}
    (h : x ∈ ccubeKDom W D c y b v) (hj : j.val ≠ 0) :
    ccubeKExtCh W D c y x v j b ∈ D.ext v ∧
      ∀ ω, ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x ω j),
        CCubeHas (ccubeKExtCh W D c y x v j b).1
          (if b then (ccubeKExtCh W D c y x v j b).2.1 else (ccubeKExtCh W D c y x v j b).2.2) w := by
  have hex := h.2 j hj
  unfold ccubeKExtCh
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The change at the center `v` for the vertex `(ω, j)` and the sign `η_v`. -/
def ccubeKCh (W : ℕ) (D : CCubeKData J N) (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (x : CTorV β) (η : Fin N → ℤ) (ω : Fin J → Bool) (j : Fin r) (v : Fin N) :
    ℕ × List ℕ × List ℕ :=
  if η v = 1 then (if j.val = 0 then D.ref v ω else ccubeKExtCh W D c y x v j true)
  else ccubeKRev (if j.val = 0 then D.ref v ω else ccubeKExtCh W D c y x v j false)

end GelfondSarnak.PisotNumeration
