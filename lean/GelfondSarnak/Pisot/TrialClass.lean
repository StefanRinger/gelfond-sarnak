import GelfondSarnak.Pisot.TrialHead
import GelfondSarnak.Pisot.Contraction
import GelfondSarnak.Pisot.Represent

/-!
# The class partition and strict contraction of Lemma `d:pisot-trial` (Appendix E)

* `quad_fixed`, `contraction_of_quads`: "If the class average had norm one, equality in the
  triangle inequality for unitary images would force a common unit image fixed by all these
  quotients, impossible on `𝓗`. [...] allow all scalar phases subject only to the equal ratios
  just used. This is a compact set and the norm is continuously strictly below one on it."
  For every contact `e` a quadruple of members `m e a τ` (`a, τ ∈ {0, 1}`) whose second factors
  have a common `τ`-quotient and whose first factors have the double quotient
  `σ₁₁σ₁₀⁻¹(σ₀₁σ₀₀⁻¹)⁻¹`; these double quotients generate a group containing `K`.
* `bandCls`: the partition of Lemma `d:pisot-trial` ("Partition its pairs of words on `[−C₀, C₀)`
  into classes by: agreement on both outer thirds, each containing a run of `g` zeros; value
  changes `pδ, qδ` with common `δ`; and equal exit image [...] from every compatible minimal
  entrance. Ineligible pairs are singletons."), with canonical split points read on the outer
  thirds (`lowSplit`, `highSplit`); `isBandPartition_bandCls`.
* `contracts_of_quads`: an eligible pair whose class contains such quadruples contracts.
* `uniform_eps`: one gap `ε₁` for the finitely many classes.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

/-! ### Strict contraction from quadruples of members -/

theorem perm_inv_apply_self' {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

theorem perm_apply_inv_self' {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

section Quads

variable {V V₂ : Type*} [Fintype V] [Fintype V₂]

/-- Equal images of `v` under `c_{aτ} Π(σ_{aτ}, τ_{aτ})` on a quadruple with equal phase ratios
and a common second-factor `τ`-quotient force the common image to be fixed by
`σ₁₁σ₁₀⁻¹(σ₀₁σ₀₀⁻¹)⁻¹` in the first factor. -/
theorem quad_fixed {u v : EuclideanSpace ℂ (V × V₂)}
    (σ : Bool → Bool → Equiv.Perm V) (τ : Bool → Bool → Equiv.Perm V₂) (c : Bool → Bool → ℂ)
    (hc : ∀ a b, c a b ≠ 0) (hcc : c true true * c false false = c true false * c false true)
    (hτ : τ true true * (τ true false)⁻¹ = τ false true * (τ false false)⁻¹)
    (hu : ∀ a b, c a b • permOp (σ a b) (τ a b) v = u) :
    ∀ x y, u ((σ true true * (σ true false)⁻¹ * (σ false true * (σ false false)⁻¹)⁻¹) x, y) =
      u (x, y) := by
  have hv : ∀ a b x y, c a b * v ((σ a b)⁻¹ x, (τ a b)⁻¹ y) = u (x, y) := by
    intro a b x y
    have := congrArg (fun w : EuclideanSpace ℂ (V × V₂) => w (x, y)) (hu a b)
    simpa [permOp_apply] using this
  have hA : ∀ x y, c true false * u ((σ true true * (σ true false)⁻¹) x,
      (τ true true * (τ true false)⁻¹) y) = c true true * u (x, y) := by
    intro x y
    rw [← hv true true _ _, ← hv true false x y]
    simp only [Equiv.Perm.mul_apply, perm_inv_apply_self']
    ring
  have hB : ∀ x y, c false false * u ((σ false true * (σ false false)⁻¹) x,
      (τ true true * (τ true false)⁻¹) y) = c false true * u (x, y) := by
    intro x y
    rw [hτ, ← hv false true _ _, ← hv false false x y]
    simp only [Equiv.Perm.mul_apply, perm_inv_apply_self']
    ring
  intro x y
  set γ := σ false true * (σ false false)⁻¹ with hγ
  set ρ := τ true true * (τ true false)⁻¹ with hρ
  have h1 := hA (γ⁻¹ x) (ρ⁻¹ y)
  have h2 := hB (γ⁻¹ x) (ρ⁻¹ y)
  rw [perm_apply_inv_self'] at h1 h2
  rw [perm_apply_inv_self'] at h2
  have hne : c true false * c false false ≠ 0 := mul_ne_zero (hc _ _) (hc _ _)
  have key : c true false * c false false *
      u ((σ true true * (σ true false)⁻¹ * γ⁻¹) x, y) =
      c true false * c false false * u (x, y) := by
    rw [Equiv.Perm.mul_apply]
    calc c true false * c false false * u ((σ true true * (σ true false)⁻¹) (γ⁻¹ x), y)
        = c false false * (c true false * u ((σ true true * (σ true false)⁻¹) (γ⁻¹ x), y)) := by
          ring
      _ = c false false * (c true true * u (γ⁻¹ x, ρ⁻¹ y)) := by rw [h1]
      _ = (c true true * c false false) * u (γ⁻¹ x, ρ⁻¹ y) := by ring
      _ = (c true false * c false true) * u (γ⁻¹ x, ρ⁻¹ y) := by rw [hcc]
      _ = c true false * (c false true * u (γ⁻¹ x, ρ⁻¹ y)) := by ring
      _ = c true false * (c false false * u (x, y)) := by rw [h2]
      _ = c true false * c false false * u (x, y) := by ring
  exact mul_left_cancel₀ hne key

/-- Paper, Appendix E, Lemma `d:pisot-trial`, "Strict contraction": for finitely many entrance
data `u`, operators `Π(σ_u(i), τ_u(i))` with `σ_u(i)` normalizing `K`, and quadruples `m e a τ`
with a common second-factor `τ`-quotient whose first-factor double quotients generate a group
containing `K`, the averages `|ι|⁻¹ ∑_i c_i Π(σ_u(i), τ_u(i))` contract `𝓗 ⊗ ℂ^{V₂}` by a
uniform `1 − ε₁`, for all unit phases `c` with equal ratios on every quadruple. -/
theorem contraction_of_quads {ι : Type*} [Fintype ι] [Nonempty ι] {𝒰 : Type*} [Finite 𝒰]
    {Ec : Type*} (K : Subgroup (Equiv.Perm V)) (σ : 𝒰 → ι → Equiv.Perm V)
    (τ : 𝒰 → ι → Equiv.Perm V₂) (hnorm : ∀ u i, ∀ k ∈ K, σ u i * k * (σ u i)⁻¹ ∈ K)
    (m : Ec → Bool → Bool → ι)
    (hτ : ∀ u e, τ u (m e true true) * (τ u (m e true false))⁻¹ =
      τ u (m e false true) * (τ u (m e false false))⁻¹)
    (hK : ∀ u, K ≤ Subgroup.closure (Set.range fun e => σ u (m e true true) *
      (σ u (m e true false))⁻¹ * (σ u (m e false true) * (σ u (m e false false))⁻¹)⁻¹)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (u : 𝒰) (c : ι → ℂ), (∀ i, ‖c i‖ = 1) →
      (∀ e, c (m e true true) * c (m e false false) = c (m e true false) * c (m e false true)) →
      ∀ v ∈ perpSub (V₂ := V₂) K,
        ‖((Fintype.card ι : ℂ))⁻¹ • ∑ i, c i • permOp (σ u i) (τ u i) v‖ ≤ (1 - ε₁) * ‖v‖ := by
  classical
  have hP : 0 < Fintype.card ι := Fintype.card_pos
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : Set (ι → ℂ) := {c | (∀ i, ‖c i‖ = 1) ∧
    ∀ e, c (m e true true) * c (m e false false) = c (m e true false) * c (m e false true)}
  have hΦc : IsCompact Φ := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {c : ι → ℂ | ∀ i, ‖c i‖ = 1} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun i =>
          isClosed_eq (continuous_norm.comp (continuous_apply i)) continuous_const
      have h2 : IsClosed {c : ι → ℂ | ∀ e, c (m e true true) * c (m e false false) =
          c (m e true false) * c (m e false true)} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun e => isClosed_eq (by fun_prop) (by fun_prop)
      exact h1.inter h2
    · refine (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := 1)).subset ?_
      intro c hc
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hc.1 i).le
  let A : 𝒰 → (ι → ℂ) → Fin (Fintype.card ι) →
      (EuclideanSpace ℂ (V × V₂) →L[ℂ] EuclideanSpace ℂ (V × V₂)) :=
    fun u c i => c (eqv.symm i) • permOp (σ u (eqv.symm i)) (τ u (eqv.symm i))
  have hAc : ∀ u, Continuous (A u) := fun u =>
    continuous_pi fun i => (continuous_apply (eqv.symm i)).smul continuous_const
  let Λ := ⋃ u, A u '' Φ
  have hΛ : IsCompact Λ := isCompact_iUnion fun u => hΦc.image (hAc u)
  have hiso : ∀ B ∈ Λ, ∀ i, ∀ v ∈ perpSub (V₂ := V₂) K, ‖B i v‖ = ‖v‖ := by
    intro B hB i v _
    obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hB
    obtain ⟨c, hc, rfl⟩ := hu
    simp only [A, smul_apply, norm_smul, hc.1, one_mul, norm_permOp]
  have hsep : ∀ B ∈ Λ, ∀ v ∈ perpSub (V₂ := V₂) K, v ≠ 0 → ∃ i j, B i v ≠ B j v := by
    intro B hB v hv hv0
    obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hB
    obtain ⟨c, hc, rfl⟩ := hu
    by_contra hall
    push Not at hall
    let i₀ : ι := Classical.arbitrary ι
    set u' := c i₀ • permOp (σ u i₀) (τ u i₀) v with hu'
    have hall' : ∀ j : ι, c j • permOp (σ u j) (τ u j) v = u' := by
      intro j
      have := hall (eqv j) (eqv i₀)
      simpa [A] using this
    have hc0 : ∀ j, c j ≠ 0 := fun j h => by simpa [h] using hc.1 j
    have hfix : ∀ s ∈ Set.range (fun e => σ u (m e true true) * (σ u (m e true false))⁻¹ *
        (σ u (m e false true) * (σ u (m e false false))⁻¹)⁻¹),
        ∀ x y, (fun z => u' z) (s x, y) = (fun z => u' z) (x, y) := by
      rintro s ⟨e, rfl⟩ x y
      exact quad_fixed (fun a b => σ u (m e a b)) (fun a b => τ u (m e a b))
        (fun a b => c (m e a b)) (fun a b => hc0 _) (hc.2 e) (hτ u e)
        (fun a b => hall' (m e a b)) x y
    have hmem : u' ∈ perpSub (V₂ := V₂) K :=
      Submodule.smul_mem _ _ (permOp_mem (hnorm u i₀) _ hv)
    have h0 := eq_zero_of_fixed_perpInv K _ (hK u) (mem_perpSub.1 hmem) hfix
    have hu0 : u' = 0 := by
      ext z
      exact congrFun h0 z
    have : ‖u'‖ = ‖v‖ := by
      rw [hu', norm_smul, hc.1, one_mul, norm_permOp]
    rw [hu0, norm_zero] at this
    exact hv0 (norm_eq_zero.1 this.symm)
  obtain ⟨ε₁, hε₁, -, hbound⟩ := exists_contraction hP (perpSub (V₂ := V₂) K) Λ hΛ hiso hsep
  refine ⟨ε₁, hε₁, fun u c hc hcc v hv => ?_⟩
  have h := hbound (A u c) (Set.mem_iUnion.2 ⟨u, c, ⟨hc, hcc⟩, rfl⟩) v hv
  have hsum : ∑ i, A u c i v = ∑ i, c i • permOp (σ u i) (τ u i) v := by
    simp only [A, smul_apply]
    exact Equiv.sum_comp eqv.symm (fun i => c i • permOp (σ u i) (τ u i) v)
  rwa [hsum] at h

end Quads

/-! ### One gap for finitely many classes -/

/-- A property monotone in the gap, holding with some positive gap at each point of a finite
set where it holds at all, holds with one common gap. -/
theorem uniform_eps {α : Type*} (s : Finset α) (P : ℝ → α → Prop)
    (hmono : ∀ a ε ε', 0 < ε' → ε' ≤ ε → P ε a → P ε' a) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ a ∈ s, (∃ ε, 0 < ε ∧ P ε a) → P ε₁ a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert b s _ ih =>
    obtain ⟨ε₁, hε₁, h⟩ := ih
    by_cases hb : ∃ ε, 0 < ε ∧ P ε b
    · obtain ⟨εb, hεb, hPb⟩ := hb
      refine ⟨min ε₁ εb, lt_min hε₁ hεb, fun a ha ha' => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hmono a εb _ (lt_min hε₁ hεb) (min_le_right _ _) hPb
      · exact hmono a ε₁ _ (lt_min hε₁ hεb) (min_le_left _ _) (h a ha ha')
    · refine ⟨ε₁, hε₁, fun a ha ha' => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact absurd ha' hb
      · exact h a ha ha'

/-! ### The partition -/

section Partition

variable {β : ℝ}

/-- All words of length `n`. -/
def wordsN (β : ℝ) (n : ℕ) : Finset (List (Dig β)) :=
  (Finset.univ : Finset (Fin n → Dig β)).image List.ofFn

theorem mem_wordsN {n : ℕ} {l : List (Dig β)} (h : l.length = n) : l ∈ wordsN β n := by
  refine Finset.mem_image.2 ⟨fun i => l[(i : ℕ)]'(by omega), Finset.mem_univ _, ?_⟩
  exact List.ext_getElem (by simp [h]) fun k h1 h2 => by simp

theorem take_drop_shift {α : Type*} (w : List α) (a f g : ℕ) (hg : g ≤ f) :
    (w.take (a + f)).drop (a + f - g) = ((w.drop a).take f).drop (f - g) := by
  rw [List.drop_take, List.drop_take, List.drop_drop]
  have h1 : a + f - (a + f - g) = f - (f - g) := by omega
  have h2 : a + (f - g) = a + f - g := by omega
  rw [h1, h2]

/-- A lower split point read on the first third `t`. -/
def LowSplitAt (β : ℝ) (C₀ : ℕ) (t : List (Dig β)) (e : ℕ) : Prop :=
  g0 β ≤ e ∧ e ≤ 2 * C₀ / 3 ∧ (t.take e).drop (e - g0 β) = List.replicate (g0 β) 0

/-- An upper split point (minus `2C₀ − ⌊2C₀/3⌋`) read on the last third `u`. -/
def HighSplitAt (β : ℝ) (C₀ : ℕ) (u : List (Dig β)) (f : ℕ) : Prop :=
  g0 β ≤ f ∧ f ≤ 2 * C₀ / 3 ∧ (u.take f).drop (f - g0 β) = List.replicate (g0 β) 0

open Classical in
/-- The canonical lower split point, a function of the first third. -/
def lowSplit (β : ℝ) (C₀ : ℕ) (w : List (Dig β)) : ℕ :=
  if h : ∃ e, LowSplitAt β C₀ (w.take (2 * C₀ / 3)) e then Classical.choose h else 0

open Classical in
/-- The canonical upper split point, a function of the last third. -/
def highSplit (β : ℝ) (C₀ : ℕ) (w : List (Dig β)) : ℕ :=
  (2 * C₀ - 2 * C₀ / 3) + if h : ∃ f, HighSplitAt β C₀ (w.drop (2 * C₀ - 2 * C₀ / 3)) f then
    Classical.choose h else 0

theorem AgreeThirds.refl' {α : Type} (C₀ : ℕ) (w : List α) : AgreeThirds C₀ w w :=
  ⟨rfl, rfl, rfl⟩

theorem AgreeThirds.symm' {α : Type} {C₀ : ℕ} {w w' : List α} (h : AgreeThirds C₀ w w') :
    AgreeThirds C₀ w' w := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem AgreeThirds.trans' {α : Type} {C₀ : ℕ} {w w' w'' : List α} (h : AgreeThirds C₀ w w')
    (h' : AgreeThirds C₀ w' w'') : AgreeThirds C₀ w w'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem lowSplit_eq {C₀ : ℕ} {w w' : List (Dig β)} (h : AgreeThirds C₀ w w') :
    lowSplit β C₀ w = lowSplit β C₀ w' := by
  unfold lowSplit
  rw [h.2.1]

theorem highSplit_eq {C₀ : ℕ} {w w' : List (Dig β)} (h : AgreeThirds C₀ w w') :
    highSplit β C₀ w = highSplit β C₀ w' := by
  unfold highSplit
  rw [h.2.2]

theorem bandSplit_iff_low {C₀ : ℕ} {w : List (Dig β)} {e : ℕ} (he : e ≤ 2 * C₀ / 3) :
    (w.take e).drop (e - g0 β) = ((w.take (2 * C₀ / 3)).take e).drop (e - g0 β) := by
  rw [List.take_take, min_eq_left he]

theorem bandSplit_iff_high {C₀ : ℕ} {w : List (Dig β)} {f : ℕ} (hf : g0 β ≤ f) :
    (w.take ((2 * C₀ - 2 * C₀ / 3) + f)).drop ((2 * C₀ - 2 * C₀ / 3) + f - g0 β) =
      ((w.drop (2 * C₀ - 2 * C₀ / 3)).take f).drop (f - g0 β) :=
  take_drop_shift w _ f _ hf

/-- Existence of split points gives the canonical ones. -/
theorem bandSplit_canon {C₀ : ℕ} {w : List (Dig β)} (h : ∃ e f, BandSplit β C₀ w e f) :
    BandSplit β C₀ w (lowSplit β C₀ w) (highSplit β C₀ w) := by
  obtain ⟨e, f, hlen, he0, he1, hf0, hf1, hez, hfz⟩ := h
  have hle : 2 * C₀ / 3 ≤ 2 * C₀ := Nat.div_le_self _ _
  have hL : ∃ e, LowSplitAt β C₀ (w.take (2 * C₀ / 3)) e :=
    ⟨e, he0, he1, by rw [← bandSplit_iff_low he1]; exact hez⟩
  have hH : ∃ f', HighSplitAt β C₀ (w.drop (2 * C₀ - 2 * C₀ / 3)) f' := by
    refine ⟨f - (2 * C₀ - 2 * C₀ / 3), by omega, by omega, ?_⟩
    rw [← bandSplit_iff_high (by omega)]
    have : 2 * C₀ - 2 * C₀ / 3 + (f - (2 * C₀ - 2 * C₀ / 3)) = f := by omega
    rw [this]
    exact hfz
  have hLs := Classical.choose_spec hL
  have hHs := Classical.choose_spec hH
  obtain ⟨hH1, hH2, -⟩ := hHs
  have hlow : lowSplit β C₀ w = Classical.choose hL := by
    unfold lowSplit; rw [dif_pos hL]
  have hhigh : highSplit β C₀ w = (2 * C₀ - 2 * C₀ / 3) + Classical.choose hH := by
    unfold highSplit; rw [dif_pos hH]
  rw [hlow, hhigh]
  refine ⟨hlen, hLs.1, hLs.2.1, by omega, by omega, ?_, ?_⟩
  · rw [bandSplit_iff_low hLs.2.1]; exact hLs.2.2
  · rw [bandSplit_iff_high hH1]; exact (Classical.choose_spec hH).2.2

/-- Split points transfer along agreement on the outer thirds. -/
theorem BandSplit.of_agree {C₀ : ℕ} {w w' : List (Dig β)} {e f : ℕ} (h : BandSplit β C₀ w e f)
    (ha : AgreeThirds C₀ w w') : BandSplit β C₀ w' e f := by
  obtain ⟨hlen, he0, he1, hf0, hf1, hez, hfz⟩ := h
  refine ⟨ha.1 ▸ hlen, he0, he1, hf0, hf1, ?_, ?_⟩
  · rw [bandSplit_iff_low he1, ← ha.2.1, ← bandSplit_iff_low he1]; exact hez
  · have hf : f = (2 * C₀ - 2 * C₀ / 3) + (f - (2 * C₀ - 2 * C₀ / 3)) := by omega
    rw [hf, bandSplit_iff_high (by omega), ← ha.2.2, ← bandSplit_iff_high (by omega), ← hf]
    exact hfz

/-- The middle of a band split is a legal padded word, hence of full type. -/
theorem fullLegal_mid_of_split (hP : IsPisot β) {C₀ : ℕ} {w : List (Dig β)} {e f : ℕ}
    (hl : LegalLF β w) (h : BandSplit β C₀ w e f) : FullLegal β (mid e f w) := by
  obtain ⟨hlen, he0, he1, hf0, hf1, hez, hfz⟩ := h
  have hβ : 1 < β := hP.2.1
  have hle : 2 * C₀ / 3 ≤ 2 * C₀ := Nat.div_le_self _ _
  have hsplit : w = (w.take f).take e ++ mid e f w ++ w.drop f := by
    unfold mid
    rw [List.take_append_drop, List.take_append_drop]
  have hleg : LegalLF β (mid e f w) := by
    rw [hsplit] at hl
    exact LegalLF.infix hβ hl
  have hmlen : (mid e f w).length = f - e := by
    unfold mid; simp [hlen]; omega
  refine fullLegal_of_padded hP hleg ⟨by rw [hmlen]; omega, fun d hd => ?_⟩
  rw [hmlen] at hd
  unfold mid at hd
  rw [List.drop_drop] at hd
  have : e + (f - e - g0 β) = f - g0 β := by omega
  rw [this, hfz] at hd
  rw [(List.mem_replicate.1 hd).2]
  rfl

variable {S : Type} [Fintype S] [DecidableEq S]

/-- An eligible pair: legal words with split points (in particular of length `2C₀`). -/
def Elig (β : ℝ) (C₀ : ℕ) (w : WPair β) : Prop :=
  LegalLF β w.1 ∧ LegalLF β w.2 ∧ (∃ e f, BandSplit β C₀ w.1 e f) ∧ ∃ e f, BandSplit β C₀ w.2 e f

/-- The class relation of Lemma `d:pisot-trial`. -/
def ClassRel (M : Automaton (⌊β⌋₊ + 1) S) (p q C₀ : ℕ) (w w' : WPair β) : Prop :=
  Elig β C₀ w ∧ Elig β C₀ w' ∧ AgreeThirds C₀ w.1 w'.1 ∧ AgreeThirds C₀ w.2 w'.2 ∧
    (∀ U, MinImage (lowFirst M) β U →
      (lowFirst M).image U (mid (lowSplit β C₀ w.1) (highSplit β C₀ w.1) w'.1) =
        (lowFirst M).image U (mid (lowSplit β C₀ w.1) (highSplit β C₀ w.1) w.1) ∧
      (lowFirst M).image U (mid (lowSplit β C₀ w.2) (highSplit β C₀ w.2) w'.2) =
        (lowFirst M).image U (mid (lowSplit β C₀ w.2) (highSplit β C₀ w.2) w.2)) ∧
    ∃ δ : Fld β, IsIntegral ℤ δ ∧ valLF β w'.1 - valLF β w.1 = p * (δ : ℝ) ∧
      valLF β w'.2 - valLF β w.2 = q * (δ : ℝ)

variable {M : Automaton (⌊β⌋₊ + 1) S} {p q C₀ : ℕ}

theorem classRel_refl {w : WPair β} (hw : Elig β C₀ w) : ClassRel M p q C₀ w w :=
  ⟨hw, hw, AgreeThirds.refl' _ _, AgreeThirds.refl' _ _, fun _ _ => ⟨rfl, rfl⟩,
    0, isIntegral_zero, by simp, by simp⟩

theorem classRel_symm {w w' : WPair β} (h : ClassRel M p q C₀ w w') : ClassRel M p q C₀ w' w := by
  obtain ⟨hw, hw', h1, h2, hU, δ, hδ, hv1, hv2⟩ := h
  refine ⟨hw', hw, h1.symm', h2.symm', fun U hU' => ?_, -δ, hδ.neg, ?_, ?_⟩
  · rw [← lowSplit_eq h1, ← highSplit_eq h1, ← lowSplit_eq h2, ← highSplit_eq h2]
    exact ⟨(hU U hU').1.symm, (hU U hU').2.symm⟩
  · push_cast; linarith
  · push_cast; linarith

theorem classRel_trans {w w' w'' : WPair β} (h : ClassRel M p q C₀ w w')
    (h' : ClassRel M p q C₀ w' w'') : ClassRel M p q C₀ w w'' := by
  obtain ⟨hw, hw', h1, h2, hU, δ, hδ, hv1, hv2⟩ := h
  obtain ⟨-, hw'', h1', h2', hU', δ', hδ', hv1', hv2'⟩ := h'
  refine ⟨hw, hw'', h1.trans' h1', h2.trans' h2', fun U hU'' => ?_, δ + δ', hδ.add hδ', ?_, ?_⟩
  · have e1 := (hU' U hU'').1
    have e2 := (hU' U hU'').2
    rw [← lowSplit_eq h1, ← highSplit_eq h1] at e1
    rw [← lowSplit_eq h2, ← highSplit_eq h2] at e2
    exact ⟨e1.trans (hU U hU'').1, e2.trans (hU U hU'').2⟩
  · push_cast; linarith
  · push_cast; linarith

open Classical in
/-- The partition of Lemma `d:pisot-trial`: the classes of eligible pairs, singletons
otherwise. -/
def bandCls (M : Automaton (⌊β⌋₊ + 1) S) (p q C₀ : ℕ) (w : WPair β) : Finset (WPair β) :=
  if Elig β C₀ w then
    (wordsN β (2 * C₀) ×ˢ wordsN β (2 * C₀)).filter (ClassRel M p q C₀ w)
  else {w}

theorem mem_bandCls {w w' : WPair β} (hw : Elig β C₀ w) :
    w' ∈ bandCls M p q C₀ w ↔ ClassRel M p q C₀ w w' := by
  classical
  unfold bandCls
  rw [if_pos hw, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_product.2 ⟨mem_wordsN ?_, mem_wordsN ?_⟩, h⟩⟩
  · obtain ⟨e, f, hb⟩ := h.2.1.2.2.1; exact hb.1
  · obtain ⟨e, f, hb⟩ := h.2.1.2.2.2; exact hb.1

open Classical in
/-- The value-change element `δ` of a member, measured from the base pair. -/
def classDelta (M : Automaton (⌊β⌋₊ + 1) S) (p q C₀ : ℕ) (w w' : WPair β) : Fld β :=
  if h : ClassRel M p q C₀ w w' then Classical.choose h.2.2.2.2.2 else 0

theorem classDelta_spec {w w' : WPair β} (h : ClassRel M p q C₀ w w') :
    IsIntegral ℤ (classDelta M p q C₀ w w') ∧
      valLF β w'.1 - valLF β w.1 = p * (classDelta M p q C₀ w w' : ℝ) ∧
      valLF β w'.2 - valLF β w.2 = q * (classDelta M p q C₀ w w' : ℝ) := by
  unfold classDelta
  rw [dif_pos h]
  exact Classical.choose_spec h.2.2.2.2.2

/-- The canonical class shape of an eligible pair. -/
theorem classShape_bandCls {w : WPair β} (hw : Elig β C₀ w) :
    ClassShape M p q C₀ w (bandCls M p q C₀ w) (lowSplit β C₀ w.1) (highSplit β C₀ w.1)
      (lowSplit β C₀ w.2) (highSplit β C₀ w.2) (classDelta M p q C₀ w) := by
  refine ⟨bandSplit_canon hw.2.2.1, bandSplit_canon hw.2.2.2, fun w' hw' => ?_⟩
  have h := (mem_bandCls hw).1 hw'
  obtain ⟨hi, hv1, hv2⟩ := classDelta_spec h
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.1.1, h.2.1.2.1, h.2.2.2.2.1, hi, hv1, hv2⟩

/-- Paper, Appendix E, Lemma `d:pisot-trial`: the classes form a band partition. -/
theorem isBandPartition_bandCls : IsBandPartition M p q C₀ (bandCls M p q C₀ : WPair β → _) := by
  classical
  refine ⟨fun w => ?_, fun w w' hw' => ?_, fun w => ?_⟩
  · by_cases hw : Elig β C₀ w
    · exact (mem_bandCls hw).2 (classRel_refl hw)
    · unfold bandCls; rw [if_neg hw]; exact Finset.mem_singleton_self w
  · by_cases hw : Elig β C₀ w
    · have h := (mem_bandCls hw).1 hw'
      have hw'e : Elig β C₀ w' := h.2.1
      ext w''
      rw [mem_bandCls hw'e, mem_bandCls hw]
      exact ⟨fun h' => classRel_trans h h', fun h' => classRel_trans (classRel_symm h) h'⟩
    · have : w' = w := by
        unfold bandCls at hw'; rw [if_neg hw] at hw'; exact Finset.mem_singleton.1 hw'
      rw [this]
  · by_cases hw : Elig β C₀ w
    · exact Or.inr ⟨_, _, _, _, _, classShape_bandCls hw⟩
    · left; unfold bandCls; rw [if_neg hw]

/-- Contraction is monotone in the gap. -/
theorem Contracts.mono {Fr : PisotFrame (lowFirst M) β} {cls : WPair β → Finset (WPair β)}
    {w : WPair β} {ε ε' : ℝ} (hε : ε' ≤ ε) (h : Contracts Fr p q C₀ ε cls w) :
    Contracts Fr p q C₀ ε' cls w := by
  obtain ⟨e₁, f₁, e₂, f₂, δ, hs, hc⟩ := h
  refine ⟨e₁, f₁, e₂, f₂, δ, hs, fun θ k U₁ U₂ hU₁ hU₂ v hv => ?_⟩
  refine (hc θ k U₁ U₂ hU₁ hU₂ v hv).trans ?_
  have := norm_nonneg v
  nlinarith

/-- Paper, Appendix E, Lemma `d:pisot-trial`, "Strict contraction": an eligible pair whose class
contains, for every contact `e`, a quadruple `m e a τ` of members with additive first-word values,
a common second-factor `τ`-quotient from every minimal entrance, and first-factor double quotients
generating a group containing `K` from every minimal entrance, contracts. -/
theorem contracts_of_quads (hP : IsPisot β) [Fact (IsIntegral ℤ β)] (hp : 0 < p)
    (Fr : PisotFrame (lowFirst M) β) {w : WPair β} (hw : Elig β C₀ w) {Ec : Type*}
    (m : Ec → Bool → Bool → WPair β) (hm : ∀ e a b, ClassRel M p q C₀ w (m e a b))
    (hval : ∀ e, valLF β (m e true true).1 + valLF β (m e false false).1 =
      valLF β (m e true false).1 + valLF β (m e false true).1)
    (hτ : ∀ U₂, MinImage (lowFirst M) β U₂ → ∀ e,
      Fr.toPerm (Fr.gAct U₂ (mid (lowSplit β C₀ w.2) (highSplit β C₀ w.2) (m e true true).2)) *
        (Fr.toPerm (Fr.gAct U₂ (mid (lowSplit β C₀ w.2) (highSplit β C₀ w.2)
          (m e true false).2)))⁻¹ =
      Fr.toPerm (Fr.gAct U₂ (mid (lowSplit β C₀ w.2) (highSplit β C₀ w.2) (m e false true).2)) *
        (Fr.toPerm (Fr.gAct U₂ (mid (lowSplit β C₀ w.2) (highSplit β C₀ w.2)
          (m e false false).2)))⁻¹)
    (hK : ∀ U₁, MinImage (lowFirst M) β U₁ → Fr.frameK ≤ Subgroup.closure (Set.range fun e =>
      Fr.toPerm (Fr.gAct U₁ (mid (lowSplit β C₀ w.1) (highSplit β C₀ w.1) (m e true true).1)) *
        (Fr.toPerm (Fr.gAct U₁ (mid (lowSplit β C₀ w.1) (highSplit β C₀ w.1)
          (m e true false).1)))⁻¹ *
      (Fr.toPerm (Fr.gAct U₁ (mid (lowSplit β C₀ w.1) (highSplit β C₀ w.1) (m e false true).1)) *
        (Fr.toPerm (Fr.gAct U₁ (mid (lowSplit β C₀ w.1) (highSplit β C₀ w.1)
          (m e false false).1)))⁻¹)⁻¹)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ Contracts Fr p q C₀ ε₁ (bandCls M p q C₀) w := by
  classical
  set e₁ := lowSplit β C₀ w.1
  set f₁ := highSplit β C₀ w.1
  set e₂ := lowSplit β C₀ w.2
  set f₂ := highSplit β C₀ w.2
  let ι := ↥(bandCls M p q C₀ w)
  have hne : Nonempty ι := ⟨⟨w, (mem_bandCls hw).2 (classRel_refl hw)⟩⟩
  let 𝒰 := {U : Finset (S → S) × Finset (S → S) //
    MinImage (lowFirst M) β U.1 ∧ MinImage (lowFirst M) β U.2}
  let σ : 𝒰 → ι → Equiv.Perm Fr.V0 := fun u i => Fr.toPerm (Fr.gAct u.1.1 (mid e₁ f₁ i.1.1))
  let τ : 𝒰 → ι → Equiv.Perm Fr.V0 := fun u i => Fr.toPerm (Fr.gAct u.1.2 (mid e₂ f₂ i.1.2))
  have hb1 : BandSplit β C₀ w.1 e₁ f₁ := bandSplit_canon hw.2.2.1
  have hnorm : ∀ u i, ∀ k ∈ Fr.frameK, σ u i * k * (σ u i)⁻¹ ∈ Fr.frameK := by
    intro u i k hk
    have h := (mem_bandCls hw).1 i.2
    have hfl : FullLegal β (mid e₁ f₁ i.1.1) :=
      fullLegal_mid_of_split hP h.2.1.1 (hb1.of_agree h.2.2.1)
    exact Fr.conj_mem_frameK (Fr.toPerm_gAct_mem u.2.1 hfl) hk
  let m' : Ec → Bool → Bool → ι := fun e a b => ⟨m e a b, (mem_bandCls hw).2 (hm e a b)⟩
  obtain ⟨ε₁, hε₁, hc⟩ := contraction_of_quads Fr.frameK σ τ hnorm m'
    (fun u e => hτ u.1.2 u.2.2 e) (fun u => hK u.1.1 u.2.1)
  refine ⟨ε₁, hε₁, e₁, f₁, e₂, f₂, classDelta M p q C₀ w, classShape_bandCls hw,
    fun θ k U₁ U₂ hU₁ hU₂ v hv => ?_⟩
  -- the phase relation
  have hδ : ∀ e, classDelta M p q C₀ w (m e true true) + classDelta M p q C₀ w (m e false false) =
      classDelta M p q C₀ w (m e true false) + classDelta M p q C₀ w (m e false true) := by
    intro e
    apply Subtype.val_injective
    have h11 := (classDelta_spec (hm e true true)).2.1
    have h00 := (classDelta_spec (hm e false false)).2.1
    have h10 := (classDelta_spec (hm e true false)).2.1
    have h01 := (classDelta_spec (hm e false true)).2.1
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have key : (p : ℝ) * ((classDelta M p q C₀ w (m e true true) : ℝ) +
        (classDelta M p q C₀ w (m e false false) : ℝ)) =
        (p : ℝ) * ((classDelta M p q C₀ w (m e true false) : ℝ) +
        (classDelta M p q C₀ w (m e false true) : ℝ)) := by
      have := hval e
      linarith
    have := mul_left_cancel₀ hp' key
    simpa using this
  have hcc : ∀ e, ePhase (θ * trPow β k (classDelta M p q C₀ w (m' e true true).1)) *
      ePhase (θ * trPow β k (classDelta M p q C₀ w (m' e false false).1)) =
      ePhase (θ * trPow β k (classDelta M p q C₀ w (m' e true false).1)) *
      ePhase (θ * trPow β k (classDelta M p q C₀ w (m' e false true).1)) := by
    intro e
    rw [← ePhase_add, ← ePhase_add]
    congr 1
    have : trPow β k (classDelta M p q C₀ w (m e true true)) +
        trPow β k (classDelta M p q C₀ w (m e false false)) =
        trPow β k (classDelta M p q C₀ w (m e true false)) +
        trPow β k (classDelta M p q C₀ w (m e false true)) := by
      unfold trPow
      rw [← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← mul_add, ← mul_add, hδ e]
    simp only [m']
    rw [← mul_add, ← mul_add, this]
  have h := hc ⟨(U₁, U₂), hU₁, hU₂⟩
    (fun i => ePhase (θ * trPow β k (classDelta M p q C₀ w i.1))) (fun i => norm_ePhase _) hcc
    v hv
  have hcard : (Fintype.card ι : ℂ) = ((bandCls M p q C₀ w).card : ℂ) := by
    simp [ι]
  rw [hcard] at h
  have hsum : ∑ i : ι, ePhase (θ * trPow β k (classDelta M p q C₀ w i.1)) •
      permOp (σ ⟨(U₁, U₂), hU₁, hU₂⟩ i) (τ ⟨(U₁, U₂), hU₁, hU₂⟩ i) v =
      ∑ w' ∈ bandCls M p q C₀ w, ePhase (θ * trPow β k (classDelta M p q C₀ w w')) •
        permOp (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ w'.1)))
          (Fr.toPerm (Fr.gAct U₂ (mid e₂ f₂ w'.2))) v :=
    Finset.sum_coe_sort (bandCls M p q C₀ w) (fun w' => ePhase (θ * trPow β k
      (classDelta M p q C₀ w w')) • permOp (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ w'.1)))
        (Fr.toPerm (Fr.gAct U₂ (mid e₂ f₂ w'.2))) v)
  rw [hsum] at h
  exact h

end Partition

end

end GelfondSarnak.Pisot
