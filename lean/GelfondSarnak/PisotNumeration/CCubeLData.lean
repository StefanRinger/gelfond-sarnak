import GelfondSarnak.PisotNumeration.CCubeLRef

/-!
# The change data at the centres (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Take `≍ W` centers … separated by more
than `2U' + 2` … At a center define the forward domain by these finite reference prescriptions and
by a common admissible external word at every vertex of each external offset. … The reference
alternating increment is exactly `mθ₀` from `c:colour-difference`."

A *local structure* (`CCubeLLoc`) is the data of one centre in coordinates relative to its chart
depth: the shift `s`, the band length, the reference changes for the vertex weights `0, …, J` and
the finite set of external changes. Placing it at the chart depths `b v` of `N` centres gives the
data `ccubeLData` of `CCubeKGood`.

* `ccubeL_valid`: validity of the placed data (`CCubeKValid`).
* `ccubeL_phase`: the phase at every centre is `θ₀ · ∑_i (−1)^i C(J,i) k_i`, `k_i` the colour of
  the reference change of weight `i`; in particular `θ₀ m` with `m = ccarryOrderDiff`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ}

/-- A local structure: data of one centre relative to its chart depth. -/
structure CCubeLLoc (J : ℕ) where
  /-- The relative shift -/
  s : ℝ
  /-- The band length -/
  len : ℕ
  /-- The reference change of the vertex weight `i` -/
  ref : Fin (J + 1) → ℕ × List ℕ × List ℕ
  /-- The external changes -/
  ext : Finset (ℕ × List ℕ × List ℕ)

variable (β) in
/-- Validity of a local structure. -/
def CCubeLLocValid {J : ℕ} (L : CCubeLLoc J) : Prop :=
  0 < L.s ∧ (∀ i, CCubeKChange β L.len (L.ref i) ∧ ccubeKDelta β (L.ref i) = L.s) ∧
    ∀ e ∈ L.ext, CCubeKChange β L.len e ∧ ccubeKDelta β e = L.s

/-- The shift of a change by `b` places. -/
def ccubeLSh (b : ℕ) (e : ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List ℕ := (b + e.1, e.2.1, e.2.2)

/-- The weight of a vertex as an element of `Fin (J + 1)`. -/
def ccubeLWt {J : ℕ} (ω : Fin J → Bool) : Fin (J + 1) :=
  ⟨ccubeWeight ω, Nat.lt_succ_of_le (by
    unfold ccubeWeight
    exact (Finset.card_filter_le _ _).trans (by simp))⟩

variable (β) in
/-- The local structure placed at the chart depths `b v` of `N` centres. -/
def ccubeLData {J : ℕ} (L : CCubeLLoc J) (N : ℕ) (b : Fin N → ℕ) : CCubeKData J N where
  s v := L.s / β ^ b v
  lo v := b v
  hi v := b v + L.len
  ref v ω := ccubeLSh (b v) (L.ref (ccubeLWt ω))
  ext v := L.ext.image (ccubeLSh (b v))

theorem ccubeL_delta_sh (hβ : 0 < β) (b : ℕ) (e : ℕ × List ℕ × List ℕ) :
    ccubeKDelta β (ccubeLSh b e) = ccubeKDelta β e / β ^ b := by
  unfold ccubeKDelta ccubeLSh
  simp only
  rw [div_div, ← pow_add]
  congr 2
  omega

theorem ccubeL_band_sh (hβ : 0 < β) {J N W : ℕ} {L : CCubeLLoc J} {b : Fin N → ℕ} {v : Fin N}
    {e : ℕ × List ℕ × List ℕ} (he : CCubeKChange β L.len e ∧ ccubeKDelta β e = L.s)
    (hb : b v + L.len ≤ 2 * W) :
    CCubeKBand β (2 * W) (ccubeLData β L N b) v (ccubeLSh (b v) e) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := he
  refine ⟨⟨h1, h2, h3, ?_⟩, ?_, ?_, ?_⟩
  · simp only [ccubeLSh]; omega
  · simp [ccubeLData, ccubeLSh]
  · simp only [ccubeLData, ccubeLSh]; omega
  · rw [ccubeL_delta_sh hβ, h5]; rfl

/-- Paper: c:cube (validity of the placed data). -/
theorem ccubeL_valid (hβ : 0 < β) {J N W : ℕ} {L : CCubeLLoc J} (hL : CCubeLLocValid β L)
    {b : Fin N → ℕ} (hb : ∀ v, W ≤ b v ∧ b v + L.len ≤ 2 * W)
    (hsep : ∀ v v' : Fin N, v < v' → b v + L.len ≤ b v') :
    CCubeKValid β W (ccubeLData β L N b) := by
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
    rcases lt_or_gt_of_ne hvv' with h | h
    · exact Or.inl (hsep v v' h)
    · exact Or.inr (hsep v' v h)

/-! ### The phase -/

/-- Grouping a sum over the vertices by the weight. -/
theorem ccubeL_sum_weight {J : ℕ} {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ ω : Fin J → Bool, f (ccubeWeight ω) =
      ∑ i ∈ Finset.range (J + 1), J.choose i • f i := by
  classical
  have h := Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin J)))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h, Finset.powerset_univ]
  refine Finset.sum_nbij' (fun ω => Finset.univ.filter fun i => ω i = true)
    (fun s i => decide (i ∈ s)) (by simp) (by simp) ?_ ?_ ?_
  · intro ω _; funext i; simp
  · intro s _; ext i; simp
  · intro ω _; rfl

theorem ccubeL_sign_pow {J : ℕ} (ω : Fin J → Bool) :
    ccubeKSign ω = (-1 : ℝ) ^ ccubeWeight ω := by
  unfold ccubeKSign
  split_ifs with h
  · rw [h.neg_one_pow]
  · rw [Nat.not_even_iff_odd] at h; rw [h.neg_one_pow]

/-- Paper: c:cube (the reference alternating increment). -/
theorem ccubeL_phase {J N : ℕ} (L : CCubeLLoc J) (b : Fin N → ℕ) (θ₀ : ℝ) (k : ℕ → ℤ)
    (hk : ∀ i : Fin (J + 1),
      (((L.ref i).2.2.sum : ℕ) : ℤ) - ((L.ref i).2.1.sum : ℕ) = k i) (v : Fin N) :
    ccubeKPh θ₀ (ccubeLData β L N b) v =
      θ₀ * ((∑ i ∈ Finset.range (J + 1), (-1) ^ i * (J.choose i : ℤ) * k i : ℤ) : ℝ) := by
  unfold ccubeKPh
  congr 1
  have e1 : ∀ ω : Fin J → Bool, ccubeKSign ω *
      ((((((ccubeLData β L N b).ref v ω).2.2.sum : ℕ) : ℤ) -
        ((((ccubeLData β L N b).ref v ω).2.1.sum : ℕ) : ℤ) : ℤ) : ℝ) =
      (((-1) ^ ccubeWeight ω * k (ccubeWeight ω) : ℤ) : ℝ) := by
    intro ω
    rw [ccubeL_sign_pow]
    simp only [ccubeLData, ccubeLSh]
    rw [hk (ccubeLWt ω)]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun ω _ => e1 ω]
  rw [← Int.cast_sum]
  congr 1
  rw [ccubeL_sum_weight (fun i => (-1) ^ i * k i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- Paper: c:cube, the phase `θ₀ m` with `m` the order-`J` colour difference. -/
theorem ccubeL_phase_diff {J N : ℕ} (L : CCubeLLoc J) (b : Fin N → ℕ) (θ₀ : ℝ) {Δ y₀ u : ℝ}
    (hk : ∀ i : Fin (J + 1), (((L.ref i).2.2.sum : ℕ) : ℤ) - ((L.ref i).2.1.sum : ℕ) =
      ccarryR β Δ (y₀ + (i : ℕ) * u)) (v : Fin N) :
    ccubeKPh θ₀ (ccubeLData β L N b) v =
      θ₀ * (ccarryOrderDiff (ccarryR β Δ) J y₀ u : ℝ) := by
  rw [ccubeL_phase L b θ₀ (fun i => ccarryR β Δ (y₀ + i * u)) (fun i => by rw [hk i]) v]
  rfl

end GelfondSarnak.PisotNumeration
