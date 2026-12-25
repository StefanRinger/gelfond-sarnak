import GelfondSarnak.Barge.BargeBasic
import GelfondSarnak.Barge.Relation

/-!
# Barge, Lemma `stably equiv 1` (Barge, ETDS 2018, §4)

If rank one fails for the `β`-substitution (non-simple Parry), the configuration argument gives a
dense coincidence germ on `(0, ε)` either between `τ₊(c)` and `τ₁` or between `τ₊(c)` and `τ₊(c')`
for distinct periodic caps.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot TSubst Filter Topology

noncomputable section

section CfGeneral

variable {S : TSubst}

/-- Two tiles of a tiling whose supports overlap are equal. -/
private theorem cf_eq_of_overlap {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ σ : Tile S.A}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (h1 : τ.pos < S.right σ) (h2 : σ.pos < S.right τ) : τ = σ := by
  have hl := S.len_pos τ.type
  have hl' := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  have eτ : S.right τ = τ.pos + S.len τ.type := rfl
  exact S.eq_of_mem_of_mem hX hτ hσ (max τ.pos σ.pos)
    ⟨le_max_left _ _, max_lt (by linarith) h2⟩ ⟨le_max_right _ _, max_lt h1 (by linarith)⟩

private theorem cf_exists_right_adj {X : Set (Tile S.A)} (hX : S.IsTiling X) {σ : Tile S.A}
    (hσ : σ ∈ X) : ∃ σ' ∈ X, σ'.pos = S.right σ := by
  obtain ⟨σ', ⟨hσ', h1, h2⟩, -⟩ := hX (S.right σ)
  refine ⟨σ', hσ', ?_⟩
  rcases h1.lt_or_eq with h | h
  · exfalso
    have hl := S.len_pos σ.type
    have eσ : S.right σ = σ.pos + S.len σ.type := rfl
    have := cf_eq_of_overlap hX hσ' hσ h (by linarith)
    rw [this] at h2
    exact lt_irrefl _ h2
  · exact h

private theorem cf_exists_len_lb : ∃ m > 0, ∀ a : S.A, m ≤ S.len a := by
  obtain ⟨a0, -, ha0⟩ := Finset.univ.exists_min_image S.len Finset.univ_nonempty
  exact ⟨S.len a0, S.len_pos a0, fun a => ha0 a (Finset.mem_univ a)⟩

private theorem cf_exists_left_adj {X : Set (Tile S.A)} (hX : S.IsTiling X) {σ : Tile S.A}
    (hσ : σ ∈ X) : ∃ ρ ∈ X, S.right ρ = σ.pos := by
  obtain ⟨m, hm, hle⟩ := cf_exists_len_lb (S := S)
  obtain ⟨ρ, ⟨hρ, h1, h2⟩, -⟩ := hX (σ.pos - m / 2)
  have hlσ := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  rcases lt_trichotomy (S.right ρ) σ.pos with h | h | h
  · exfalso
    obtain ⟨ρ', hρ', he⟩ := cf_exists_right_adj hX hρ
    have hl' := hle ρ'.type
    have eρ' : S.right ρ' = ρ'.pos + S.len ρ'.type := rfl
    have := cf_eq_of_overlap hX hρ' hσ (by linarith) (by linarith)
    rw [this] at he
    linarith
  · exact ⟨ρ, hρ, h⟩
  · exfalso
    have := cf_eq_of_overlap hX hρ hσ (by linarith) h
    rw [this] at h1
    linarith

private theorem cf_exists_lcov {X : Set (Tile S.A)} (hX : S.IsTiling X) (v : ℝ) :
    ∃ ρ, ρ ∈ X ∧ ρ.pos < v ∧ v ≤ S.right ρ := by
  obtain ⟨σ, ⟨hσ, h1, h2⟩, -⟩ := hX v
  rcases h1.lt_or_eq with h | h
  · exact ⟨σ, hσ, h, h2.le⟩
  · obtain ⟨ρ, hρ, he⟩ := cf_exists_left_adj hX hσ
    have hl := S.len_pos ρ.type
    have eρ : S.right ρ = ρ.pos + S.len ρ.type := rfl
    exact ⟨ρ, hρ, by linarith, by linarith⟩

private theorem cf_exists_pos_le {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε > 0, ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
    exact ⟨f i₀, hf i₀, fun i => hi₀ i (Finset.mem_univ i)⟩

open Classical in
/-- The tile of `X` whose half-open support contains `v`. -/
private def cf_dpR (X : Set (Tile S.A)) (v : ℝ) : Tile S.A :=
  if h : ∃ τ, τ ∈ X ∧ τ.pos ≤ v ∧ v < S.right τ then h.choose else ⟨Classical.arbitrary S.A, 0⟩

open Classical in
/-- The tile of `X` whose support `(pos, right]` contains `v`. -/
private def cf_dpL (X : Set (Tile S.A)) (v : ℝ) : Tile S.A :=
  if h : ∃ τ, τ ∈ X ∧ τ.pos < v ∧ v ≤ S.right τ then h.choose else ⟨Classical.arbitrary S.A, 0⟩

private theorem cf_dpR_spec {X : Set (Tile S.A)} (hX : S.IsTiling X) (v : ℝ) :
    cf_dpR X v ∈ X ∧ (cf_dpR X v).pos ≤ v ∧ v < S.right (cf_dpR X v) := by
  have h : ∃ τ, τ ∈ X ∧ τ.pos ≤ v ∧ v < S.right τ := (hX v).exists
  unfold cf_dpR
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem cf_dpR_eq {X : Set (Tile S.A)} (hX : S.IsTiling X) {v : ℝ} {τ : Tile S.A}
    (hτ : τ ∈ X) (h1 : τ.pos ≤ v) (h2 : v < S.right τ) : cf_dpR X v = τ :=
  (hX v).unique (cf_dpR_spec hX v) ⟨hτ, h1, h2⟩

private theorem cf_dpL_spec {X : Set (Tile S.A)} (hX : S.IsTiling X) (v : ℝ) :
    cf_dpL X v ∈ X ∧ (cf_dpL X v).pos < v ∧ v ≤ S.right (cf_dpL X v) := by
  have h : ∃ τ, τ ∈ X ∧ τ.pos < v ∧ v ≤ S.right τ := cf_exists_lcov hX v
  unfold cf_dpL
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem cf_dpL_eq {X : Set (Tile S.A)} (hX : S.IsTiling X) {v : ℝ} {τ : Tile S.A}
    (hτ : τ ∈ X) (h1 : τ.pos < v) (h2 : v ≤ S.right τ) : cf_dpL X v = τ := by
  obtain ⟨hρ, hρ1, hρ2⟩ := cf_dpL_spec hX v
  exact cf_eq_of_overlap hX hρ hτ (by linarith) (by linarith)

/-- The tile after the one ending at `v`. -/
private theorem cf_dpR_pos_of_right {X : Set (Tile S.A)} (hX : S.IsTiling X) {σ : Tile S.A}
    (hσ : σ ∈ X) : (cf_dpR X (S.right σ)).pos = S.right σ := by
  obtain ⟨σ', hσ', he⟩ := cf_exists_right_adj hX hσ
  have hl := S.len_pos σ'.type
  have e' : S.right σ' = σ'.pos + S.len σ'.type := rfl
  rw [cf_dpR_eq hX hσ' he.le (by linarith)]
  exact he

/-- Translation of a tile. -/
private def cf_mv (d : ℝ) (τ : Tile S.A) : Tile S.A := ⟨τ.type, τ.pos + d⟩

@[simp] private theorem cf_mv_type (d : ℝ) (τ : Tile S.A) : (cf_mv d τ).type = τ.type := rfl

@[simp] private theorem cf_mv_pos (d : ℝ) (τ : Tile S.A) : (cf_mv d τ).pos = τ.pos + d := rfl

private theorem cf_mv_right (d : ℝ) (τ : Tile S.A) : S.right (cf_mv d τ) = S.right τ + d := by
  simp only [right, cf_mv_type, cf_mv_pos]
  ring

private theorem cf_mv_inj {d : ℝ} {τ σ : Tile S.A} (h : cf_mv d τ = cf_mv d σ) : τ = σ := by
  have h1 := congrArg Tile.type h
  have h2 := congrArg Tile.pos h
  simp only [cf_mv_type, cf_mv_pos, add_left_inj] at h1 h2
  exact Tile.ext h1 h2

/-- The right configuration of a family at `v`. -/
private def cf_dpRC {r : ℕ} (T : Fin r → Set (Tile S.A)) (v : ℝ) : Fin r → Tile S.A :=
  fun j => ⟨(cf_dpR (T j) v).type, (cf_dpR (T j) v).pos - v⟩

private def cf_Bad {r : ℕ} (T : Fin r → Set (Tile S.A)) (d : ℝ) (τ : Tile S.A) : Prop :=
  ¬ ((∃ j, τ ∈ T j) ↔ ∃ j, cf_mv d τ ∈ T j)

private theorem cf_exists_mem_Ω (hP : S.Primitive) (a : S.A) :
    ∃ X ∈ S.Ω, (⟨a, 0⟩ : Tile S.A) ∈ X := by
  obtain ⟨X₀, hX₀⟩ := nonempty_Ω hP
  obtain ⟨t, ht⟩ := exists_supertile_occurrence hP hX₀ 0 a
  have hd : (⟨a, t⟩ : Tile S.A) ∈ X₀ := by
    apply ht
    rw [mem_tr]
    simp [TSubst.ST]
  refine ⟨S.shift t X₀, S.shift_mem_Ω t hX₀, ?_⟩
  show (⟨a, 0 + t⟩ : Tile S.A) ∈ X₀
  rw [zero_add]
  exact hd

private theorem cf_germR_symm {ε : ℝ} {a b : S.A} (h : S.GermR ε a b) : S.GermR ε b a :=
  fun X hX Y hY ha hb => dCoinOn_symm (h Y hY X hX hb ha)

/-- Pushing a germ forward with the initial letter map. -/
private theorem cf_germR_iterate (hP : S.Primitive) {ε : ℝ} (hε : 0 < ε) {a b : S.A}
    (h : S.GermR ε a b) (n : ℕ) : ∃ ε' > 0, S.GermR ε' (firstL^[n] a) (firstL^[n] b) := by
  have hq : 0 < S.infl ^ n := pow_pos S.infl_pos n
  refine ⟨min (S.infl ^ n * ε) (min (S.len (firstL^[n] a)) (S.len (firstL^[n] b))),
    lt_min (mul_pos hq hε) (lt_min (S.len_pos _) (S.len_pos _)), ?_⟩
  intro X hX Y hY hXa hYb
  obtain ⟨X₀, hX₀, ha⟩ := cf_exists_mem_Ω hP a
  obtain ⟨Y₀, hY₀, hb⟩ := cf_exists_mem_Ω hP b
  have hD := h X₀ hX₀ Y₀ hY₀ ha hb
  have hX₁ := S.Ψ_iterate_mem_Ω hX₀ n
  have hY₁ := S.Ψ_iterate_mem_Ω hY₀ n
  have ha₁ : (⟨firstL^[n] a, 0⟩ : Tile S.A) ∈ (S.Ψ^[n]) X₀ := by
    have := first_mem_iterate n (⟨a, 0⟩ : Tile S.A)
    simp only [mul_zero] at this
    exact Ψ_iterate_mono n (Set.singleton_subset_iff.mpr ha) this
  have hb₁ : (⟨firstL^[n] b, 0⟩ : Tile S.A) ∈ (S.Ψ^[n]) Y₀ := by
    have := first_mem_iterate n (⟨b, 0⟩ : Tile S.A)
    simp only [mul_zero] at this
    exact Ψ_iterate_mono n (Set.singleton_subset_iff.mpr hb) this
  have hD₁ : S.DCoinOn ((S.Ψ^[n]) X₀) ((S.Ψ^[n]) Y₀) (Set.Ioo 0 (S.infl ^ n * ε)) := by
    intro s hs δ hδ
    obtain ⟨hs1, hs2⟩ := hs
    have hu : s / S.infl ^ n ∈ Set.Ioo 0 ε :=
      ⟨div_pos hs1 hq, by rw [div_lt_iff₀ hq]; linarith⟩
    obtain ⟨s₀, ⟨hs₀1, hs₀2⟩, hs₀d, hc⟩ := hD _ hu (δ / S.infl ^ n) (div_pos hδ hq)
    refine ⟨S.infl ^ n * s₀, ⟨mul_pos hq hs₀1, mul_lt_mul_of_pos_left hs₀2 hq⟩, ?_,
      (coinPt_Ψ_iterate n s₀).2 hc⟩
    have e : S.infl ^ n * s₀ - s = S.infl ^ n * (s₀ - s / S.infl ^ n) := by
      rw [mul_sub, mul_div_cancel₀ _ hq.ne']
    rw [e, abs_mul, abs_of_pos hq]
    rw [lt_div_iff₀ hq] at hs₀d
    linarith
  have hD₂ := dCoinOn_mono (J := Set.Ioo 0 (min (S.infl ^ n * ε)
    (min (S.len (firstL^[n] a)) (S.len (firstL^[n] b))))) isOpen_Ioo
    (Set.Ioo_subset_Ioo_right (min_le_left _ _)) hD₁ isOpen_Ioo
  intro s hs δ hδ
  obtain ⟨s', hs'I, hs's, hc⟩ := hD₂ s hs δ hδ
  refine ⟨s', hs'I, hs's, ?_⟩
  obtain ⟨hs'1, hs'2⟩ := hs'I
  have k1 : s' < S.len (firstL^[n] a) :=
    lt_of_lt_of_le hs'2 ((min_le_right _ _).trans (min_le_left _ _))
  have k2 : s' < S.len (firstL^[n] b) :=
    lt_of_lt_of_le hs'2 ((min_le_right _ _).trans (min_le_right _ _))
  exact (coinPt_congr_interior hX₁.1 hX.1 hY₁.1 hY.1 ha₁ hXa hb₁ hYb hs'1
    (by simp only [right, zero_add]; exact k1) hs'1
    (by simp only [right, zero_add]; exact k2)).1 hc

section CfPisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)] (hS : S.IsPisotOver β)
include hS

/-- Non-periodicity of a union of tilings to the right. -/
private theorem cf_no_right_period {r : ℕ} (hr : 1 ≤ r) {T : Fin r → Set (Tile S.A)}
    (hT : ∀ j, S.IsTiling (T j)) (h0 : ∀ j, S.IsAddr β (T j) 0 0) {L : ℝ} (hL : 0 < L)
    (a : ℝ) : ¬ ∀ j, ∀ τ ∈ T j, a ≤ τ.pos → ∃ k, cf_mv L τ ∈ T k := by
  intro hper
  have := nonempty_emb' hS.pisot hS.nonint
  obtain ⟨Lm, -, hLm⟩ := exists_len_le (S := S)
  let j₀ : Fin r := ⟨0, hr⟩
  obtain ⟨τ₀, ⟨hτ₀X, -, hτ₀2⟩, -⟩ := hT j₀ (a + Lm)
  have hτ₀a : a ≤ τ₀.pos := by
    have := hLm τ₀.type
    simp only [right] at hτ₀2
    linarith
  have hZ : ∀ j, ∀ τ ∈ T j, τ.pos ∈ ZB β := fun j τ hτ => by
    simpa using (h0 j τ hτ).1
  have hLZ : L ∈ ZB β := by
    obtain ⟨k, hk⟩ := hper j₀ τ₀ hτ₀X hτ₀a
    have h1 := hZ j₀ τ₀ hτ₀X
    have h2 := hZ k _ hk
    simp only [cf_mv_pos] at h2
    have : L = (τ₀.pos + L) - τ₀.pos := by ring
    rw [this]
    exact sub_mem h2 h1
  set c := τ₀.type with hc
  set D : Set (Intl β) := (fun u => intl β u) ''
    {u | a ≤ u ∧ ∃ j, (⟨c, u⟩ : Tile S.A) ∈ T j} with hD
  have hDsub : D ⊆ S.win β c := by
    rintro _ ⟨u, ⟨-, j, hu⟩, rfl⟩
    have := (h0 j _ hu).2
    simpa using this
  have hDinv : Set.MapsTo (fun z => z + intl β L) D D := by
    rintro _ ⟨u, ⟨hua, j, hu⟩, rfl⟩
    obtain ⟨k, hk⟩ := hper j _ hu hua
    refine ⟨u + L, ⟨by linarith, k, hk⟩, ?_⟩
    show intl β (u + L) = intl β u + intl β L
    exact intl_add (hZ j _ hu) hLZ
  have hK : IsCompact (closure D) := (isCompact_win hS c).of_isClosed_subset isClosed_closure
    (closure_minimal hDsub (isClosed_win c))
  have hKne : (closure D).Nonempty := ⟨_, subset_closure ⟨τ₀.pos, ⟨hτ₀a, j₀, hτ₀X⟩, rfl⟩⟩
  have hn := norm_le_of_add_mem_thickening hS hK hKne (δ := intl β L) (ε := 0)
    (fun k hk => ⟨k + intl β L,
      map_mem_closure (f := fun z => z + intl β L) (by fun_prop) hk hDinv, by simp⟩)
  have h0' : intl β L = intl β 0 := by
    rw [norm_le_zero_iff.1 hn, intl_zero]
  have : L = 0 := eq_of_intl_eq hLZ (zero_mem _) h0'
  linarith

/-- Meyer property: finitely many right configurations at the vertices. -/
private theorem cf_finite_rc {r : ℕ} {T : Fin r → Set (Tile S.A)} (hT : ∀ j, S.IsTiling (T j))
    (h0 : ∀ i, S.IsAddr β (T i) 0 0) :
    ∃ F : Set (Fin r → Tile S.A), F.Finite ∧
      ∀ v, (∃ j, ∃ τ ∈ T j, τ.pos = v) → cf_dpRC T v ∈ F := by
  obtain ⟨C, hC⟩ := exists_offset_bound hS
  obtain ⟨Lm, -, hLm⟩ := exists_len_le (S := S)
  have hF0 : ((fun q : S.A × ℝ => (⟨q.1, q.2⟩ : Tile S.A)) ''
      (Set.univ ×ˢ {x | x ∈ ZB β ∧ |x| ≤ Lm ∧ ‖intl β x‖ ≤ C})).Finite :=
    (Set.finite_univ.prod (finite_ZB (β := β) Lm C)).image _
  refine ⟨_, Set.Finite.pi' fun _ => hF0, ?_⟩
  rintro v ⟨j', σ, hσ, rfl⟩ j
  obtain ⟨hR, hR1, hR2⟩ := cf_dpR_spec (hT j) σ.pos
  obtain ⟨hz, hn⟩ := hC (T j) (T j') 0 0 0 _ σ (h0 j) (h0 j') hR hσ
  rw [sub_self, norm_zero, zero_add] at hn
  refine ⟨((cf_dpR (T j) σ.pos).type, (cf_dpR (T j) σ.pos).pos - σ.pos),
    ⟨Set.mem_univ _, hz, ?_, hn⟩, rfl⟩
  have := hLm (cf_dpR (T j) σ.pos).type
  have hl := S.len_pos (cf_dpR (T j) σ.pos).type
  simp only [right] at hR2
  rw [abs_le]
  constructor <;> linarith

/-- Positions of a family in a bounded interval. -/
private theorem cf_finite_pos {r : ℕ} {T : Fin r → Set (Tile S.A)}
    (h0 : ∀ i, S.IsAddr β (T i) 0 0) (R : ℝ) :
    {u : ℝ | |u| ≤ R ∧ ∃ j, ∃ τ ∈ T j, τ.pos = u}.Finite := by
  obtain ⟨C, -, hC⟩ := exists_win_bound hS
  refine (finite_ZB (β := β) R C).subset ?_
  rintro u ⟨hu, j, τ, hτ, rfl⟩
  obtain ⟨h1, h2⟩ := h0 j τ hτ
  simp only [sub_zero] at h1 h2
  exact ⟨h1, hu, hC _ _ h2⟩

/-- Two points with the same right configuration. -/
private theorem cf_exists_pair {r : ℕ} (hr : 1 ≤ r) {T : Fin r → Set (Tile S.A)}
    (hT : ∀ j, S.IsTiling (T j)) (h0 : ∀ i, S.IsAddr β (T i) 0 0) :
    ∃ v d : ℝ, 0 < d ∧ cf_dpRC T v = cf_dpRC T (v + d) := by
  obtain ⟨F, hF, hFm⟩ := cf_finite_rc hS hT h0
  obtain ⟨Lm, hLm0, hLm⟩ := exists_len_le (S := S)
  let j₀ : Fin r := ⟨0, hr⟩
  have hvsmono : StrictMono (fun k : ℕ => (cf_dpR (T j₀) ((k : ℝ) * (2 * Lm))).pos) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨-, h1, -⟩ := cf_dpR_spec (hT j₀) ((k : ℝ) * (2 * Lm))
    obtain ⟨-, -, h2⟩ := cf_dpR_spec (hT j₀) (((k + 1 : ℕ) : ℝ) * (2 * Lm))
    have := hLm (cf_dpR (T j₀) (((k + 1 : ℕ) : ℝ) * (2 * Lm))).type
    simp only [right] at h2
    push_cast at h2 this ⊢
    nlinarith
  obtain ⟨n, m, hnm, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => cf_dpRC T (cf_dpR (T j₀) ((k : ℝ) * (2 * Lm))).pos)
    (fun k => hFm _ ⟨j₀, _, (cf_dpR_spec (hT j₀) _).1, rfl⟩) hF
  have hlt := hvsmono hnm
  simp only at hlt
  refine ⟨(cf_dpR (T j₀) ((n : ℝ) * (2 * Lm))).pos,
    (cf_dpR (T j₀) ((m : ℝ) * (2 * Lm))).pos - (cf_dpR (T j₀) ((n : ℝ) * (2 * Lm))).pos,
    sub_pos.2 hlt, ?_⟩
  rw [add_sub_cancel]
  exact heq

/-- The first mismatch of the tile sets of a family after two points with equal right
configurations: the tiles ending at `M` or covering it from the left are matched by `e`, but no
bijection matches the tiles starting at or covering `M`. -/
private theorem cf_first_mismatch {r : ℕ} (hr : 1 ≤ r) {T : Fin r → Set (Tile S.A)}
    (hT : S.IsFam β T) (h0 : ∀ i, S.IsAddr β (T i) 0 0) :
    ∃ M d : ℝ, 0 < d ∧ ∃ e : Fin r → Fin r, Function.Injective e ∧
      (∀ j, cf_dpL (T (e j)) (M + d) = cf_mv d (cf_dpL (T j) M)) ∧
      ¬ ∃ e' : Fin r → Fin r, Function.Surjective e' ∧
        ∀ j, cf_dpR (T (e' j)) (M + d) = cf_mv d (cf_dpR (T j) M) := by
  have hTt : ∀ j, S.IsTiling (T j) := fun j => (hT.1 j).1
  have hdisj : ∀ i j, i ≠ j → ∀ τ, τ ∈ T i → τ ∈ T j → False := by
    intro i j hij τ hi hj
    have := hT.2.2 i j hij 0
    simp only [Function.iterate_zero, id_eq] at this
    have hm : τ ∈ T i ∩ T j := ⟨hi, hj⟩
    rw [this] at hm
    exact hm
  obtain ⟨v, d, hdpos, hrc⟩ := cf_exists_pair hS hr hTt h0
  have hmv : ∀ j, cf_dpR (T j) (v + d) = cf_mv d (cf_dpR (T j) v) := by
    intro j
    have h : cf_dpRC T v j = cf_dpRC T (v + d) j := congrFun hrc j
    simp only [cf_dpRC, Tile.mk.injEq] at h
    apply Tile.ext
    · rw [cf_mv_type, h.1]
    · rw [cf_mv_pos]
      linarith [h.2]
  -- tiles covering `v` are matched
  have hcov : ∀ τ : Tile S.A, τ.pos ≤ v → v < S.right τ → ¬ cf_Bad T d τ := by
    intro τ h1 h2 hb
    apply hb
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [← cf_dpR_eq (hTt j) hj h1 h2, ← hmv j]
      exact (cf_dpR_spec (hTt j) (v + d)).1
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      have h3 : cf_mv d τ = cf_dpR (T j) (v + d) :=
        (cf_dpR_eq (hTt j) hj (by rw [cf_mv_pos]; linarith) (by rw [cf_mv_right]; linarith)).symm
      rw [hmv j] at h3
      rw [cf_mv_inj h3]
      exact (cf_dpR_spec (hTt j) v).1
  -- a bad tile to the right of `v`
  have hexbad : ∃ τ : Tile S.A, v ≤ τ.pos ∧ cf_Bad T d τ := by
    by_contra hcon
    push Not at hcon
    apply cf_no_right_period hS hr hTt h0 hdpos v
    intro j τ hτ hτv
    have h := hcon τ hτv
    simp only [cf_Bad, not_not] at h
    exact h.1 ⟨j, hτ⟩
  obtain ⟨τ₁, hτ₁v, hτ₁b⟩ := hexbad
  -- the first bad position
  set P : Set ℝ := {u | v ≤ u ∧ u ≤ τ₁.pos ∧ ∃ τ : Tile S.A, τ.pos = u ∧ cf_Bad T d τ} with hP
  have hPfin : P.Finite := by
    have hR := cf_finite_pos hS h0 (|v| + |τ₁.pos| + |d|)
    refine (hR.union (hR.image (fun u => u - d))).subset ?_
    rintro u ⟨hu1, hu2, τ, rfl, hb⟩
    have hor : (∃ j, τ ∈ T j) ∨ ∃ j, cf_mv d τ ∈ T j := by
      by_contra hno
      push Not at hno
      apply hb
      exact ⟨fun ⟨j, hj⟩ => absurd hj (hno.1 j), fun ⟨j, hj⟩ => absurd hj (hno.2 j)⟩
    have habs : |τ.pos| ≤ |v| + |τ₁.pos| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le v, abs_nonneg τ₁.pos]
      · linarith [le_abs_self τ₁.pos, abs_nonneg v]
    rcases hor with ⟨j, hj⟩ | ⟨j, hj⟩
    · left
      exact ⟨by linarith [abs_nonneg d], j, τ, hj, rfl⟩
    · right
      refine ⟨τ.pos + d, ⟨?_, j, _, hj, rfl⟩, by ring⟩
      calc |τ.pos + d| ≤ |τ.pos| + |d| := abs_add_le _ _
        _ ≤ _ := by linarith
  have hPne : P.Nonempty := ⟨τ₁.pos, hτ₁v, le_rfl, τ₁, rfl, hτ₁b⟩
  obtain ⟨M, hMP, hMmin⟩ := Set.exists_min_image P id hPfin hPne
  obtain ⟨hvM, -, τ₀, hτ₀M, hτ₀b⟩ := hMP
  have hmin : ∀ τ : Tile S.A, cf_Bad T d τ → v ≤ τ.pos → M ≤ τ.pos := by
    intro τ hb hv
    by_cases h : τ.pos ≤ τ₁.pos
    · exact hMmin _ ⟨hv, h, τ, rfl, hb⟩
    · have := hMmin _ ⟨hτ₁v, le_rfl, τ₁, rfl, hτ₁b⟩
      simp only [id] at this
      linarith
  have hvM' : v < M := by
    rcases hvM.lt_or_eq with h | h
    · exact h
    · exfalso
      have := S.len_pos τ₀.type
      exact hcov τ₀ (by rw [hτ₀M, h]) (by simp only [right]; rw [hτ₀M, ← h]; linarith) hτ₀b
  have hgood : ∀ σ : Tile S.A, σ.pos < M → v < S.right σ → ¬ cf_Bad T d σ := by
    intro σ h1 h2 hb
    by_cases h : σ.pos ≤ v
    · exact hcov σ h h2 hb
    · have := hmin σ hb (le_of_lt (lt_of_not_ge h))
      linarith
  -- the matching of the tiles just left of `M`
  have hσgood : ∀ j, ∃ k, cf_mv d (cf_dpL (T j) M) ∈ T k := by
    intro j
    obtain ⟨hm, h1, h2⟩ := cf_dpL_spec (hTt j) M
    have h := hgood _ h1 (by linarith)
    simp only [cf_Bad, not_not] at h
    exact h.1 ⟨j, hm⟩
  choose e he using hσgood
  have heσ : ∀ j, cf_dpL (T (e j)) (M + d) = cf_mv d (cf_dpL (T j) M) := by
    intro j
    obtain ⟨-, h1, h2⟩ := cf_dpL_spec (hTt j) M
    exact cf_dpL_eq (hTt (e j)) (he j) (by rw [cf_mv_pos]; linarith)
      (by rw [cf_mv_right]; linarith)
  have heinj : Function.Injective e := by
    intro j j' hjj
    by_contra hne
    have h1 := heσ j
    have h2 := heσ j'
    rw [hjj] at h1
    rw [h1] at h2
    have h3 := cf_mv_inj h2
    exact hdisj j j' hne _ (cf_dpL_spec (hTt j) M).1
      (by rw [h3]; exact (cf_dpL_spec (hTt j') M).1)
  refine ⟨M, d, hdpos, e, heinj, heσ, ?_⟩
  rintro ⟨e', he's, he'⟩
  apply hτ₀b
  have hl := S.len_pos τ₀.type
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨e' j, ?_⟩
    have h1 : cf_dpR (T j) M = τ₀ :=
      cf_dpR_eq (hTt j) hj hτ₀M.le (by simp only [right]; linarith)
    rw [← h1, ← he' j]
    exact (cf_dpR_spec (hTt _) _).1
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl⟩ := he's k
    refine ⟨j, ?_⟩
    have h1 : cf_dpR (T (e' j)) (M + d) = cf_mv d τ₀ :=
      cf_dpR_eq (hTt _) hk (by rw [cf_mv_pos]; linarith)
        (by rw [cf_mv_right]; simp only [right]; linarith)
    rw [he' j] at h1
    rw [← cf_mv_inj h1]
    exact (cf_dpR_spec (hTt j) M).1

/-- Lemma M at a mismatch point: if all members but `i` agree to the right of `M` (resp. `M + d`)
under `e`, the tiles of `T i` and `T (e i)` starting there give a germ. -/
private theorem cf_germ_of_agree (h2 : 2 ≤ S.cr β)
    {T : Fin (S.cr β) → Set (Tile S.A)} (hT : S.IsFam β T) {M d : ℝ}
    {e : Fin (S.cr β) → Fin (S.cr β)} (he : Function.Injective e) (i : Fin (S.cr β))
    (hag : ∀ j, j ≠ i → cf_dpR (T (e j)) (M + d) = cf_mv d (cf_dpR (T j) M))
    (hp1 : (cf_dpR (T i) M).pos = M) (hp2 : (cf_dpR (T (e i)) (M + d)).pos = M + d) :
    ∃ ε > 0, S.GermR ε (cf_dpR (T i) M).type (cf_dpR (T (e i)) (M + d)).type := by
  have hTt : ∀ j, S.IsTiling (T j) := fun j => (hT.1 j).1
  obtain ⟨ε, hε, hεle⟩ := cf_exists_pos_le
    (fun j => min (S.right (cf_dpR (T j) M) - M) (S.right (cf_dpR (T j) (M + d)) - (M + d)))
    (fun j => lt_min (sub_pos.2 (cf_dpR_spec (hTt j) M).2.2)
      (sub_pos.2 (cf_dpR_spec (hTt j) (M + d)).2.2))
  have hε1 : ∀ j, ε ≤ S.right (cf_dpR (T j) M) - M := fun j => (hεle j).trans (min_le_left _ _)
  have hε2 : ∀ j, ε ≤ S.right (cf_dpR (T j) (M + d)) - (M + d) := fun j =>
    (hεle j).trans (min_le_right _ _)
  have hagree : ∀ j, j ≠ i → ∀ t ∈ Set.Ioo 0 ε,
      S.B0 (S.shift t (S.shift M (T j))) = S.B0 (S.shift t (S.shift (M + d) (T (e j)))) := by
    intro j hj t ht
    obtain ⟨ht1, ht2⟩ := ht
    obtain ⟨hA, hA1, -⟩ := cf_dpR_spec (hTt j) M
    obtain ⟨hB, hB1, -⟩ := cf_dpR_spec (hTt (e j)) (M + d)
    have k1 := hε1 j
    have k2 := hε2 (e j)
    rw [shift_shift, shift_shift, B0_shift_of_interior (hTt j) hA (by linarith) (by linarith),
      B0_shift_of_interior (hTt (e j)) hB (by linarith) (by linarith), hag j hj]
    congr 1
    apply Tile.ext
    · rfl
    · simp only [cf_mv_pos]
      ring
  have hD := dCoinOn_of_maximal hS h2 (isFam_shift hT M) (isFam_shift hT (M + d))
    (i := i) (i' := e i) e (fun j hj => he.ne hj) isOpen_Ioo hagree
  have k1 : ε ≤ S.len (cf_dpR (T i) M).type := by
    have := hε1 i
    simp only [right] at this
    linarith
  have k2 : ε ≤ S.len (cf_dpR (T (e i)) (M + d)).type := by
    have := hε2 (e i)
    simp only [right] at this
    linarith
  refine ⟨ε, hε, fun X hX Y hY hxX hyY => ?_⟩
  intro s hs δ hδ
  obtain ⟨s', hs'I, hs's, hc⟩ := hD s hs δ hδ
  refine ⟨s', hs'I, hs's, ?_⟩
  have hx : (⟨(cf_dpR (T i) M).type, 0⟩ : Tile S.A) ∈ S.shift M (T i) := by
    show (⟨(cf_dpR (T i) M).type, 0 + M⟩ : Tile S.A) ∈ T i
    have : (⟨(cf_dpR (T i) M).type, 0 + M⟩ : Tile S.A) = cf_dpR (T i) M :=
      Tile.ext rfl (by simp only [zero_add, hp1])
    rw [this]
    exact (cf_dpR_spec (hTt i) M).1
  have hy : (⟨(cf_dpR (T (e i)) (M + d)).type, 0⟩ : Tile S.A) ∈ S.shift (M + d) (T (e i)) := by
    show (⟨(cf_dpR (T (e i)) (M + d)).type, 0 + (M + d)⟩ : Tile S.A) ∈ T (e i)
    have : (⟨(cf_dpR (T (e i)) (M + d)).type, 0 + (M + d)⟩ : Tile S.A) =
        cf_dpR (T (e i)) (M + d) := Tile.ext rfl (by simp only [zero_add, hp2])
    rw [this]
    exact (cf_dpR_spec (hTt (e i)) (M + d)).1
  obtain ⟨hs'1, hs'2⟩ := hs'I
  exact (coinPt_congr_interior (S.isTiling_shift M (hTt i)) hX.1
    (S.isTiling_shift (M + d) (hTt (e i))) hY.1 hx hxX hy hyY hs'1
    (by simp only [right, zero_add]; linarith) hs'1
    (by simp only [right, zero_add]; linarith)).1 hc

end CfPisot

end CfGeneral

section CfBarge

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {hP : IsPisot β}

private theorem cf_bl_inj : Function.Injective (bl hP) := (bl_strictMono hP).injective

private theorem cf_br_inj : Function.Injective (br hP) := by
  intro a b h
  have h' : bs hP a.succ = bs hP b.succ := h
  exact Fin.succ_injective _ ((bs_strictMono hP).injective h')

private theorem cf_bl_b0 : bl hP (b0 hP) = 0 := bl_zero' hP _

private theorem cf_bl_caps {k : BT hP} (hk : k ≠ b0 hP) : bl hP k ∈ caps β := by
  rcases (mem_bpts hP).1 (bs_mem hP k.castSucc) with h | h
  · exact absurd (cf_bl_inj (h.trans cf_bl_b0.symm)) hk
  · exact h

private theorem cf_br_caps (k : BT hP) : br hP k ∈ caps β := by
  rcases (mem_bpts hP).1 (bs_mem hP k.succ) with h | h
  · exact absurd h (br_pos hP k).ne'
  · exact h

private theorem cf_typeS_bl (k : BT hP) : typeS hP (bl hP k) = k := by
  apply cf_bl_inj
  apply bl_typeS hP
  rcases (mem_bpts hP).1 (bs_mem hP k.castSucc) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, bl_lt_one hP k⟩

private theorem cf_typeE_br (k : BT hP) : typeE hP (br hP k) = k :=
  cf_br_inj (br_typeE hP (cf_br_caps k))

omit [Fact (IsIntegral ℤ β)] in
private theorem cf_bTm_lt_one (hns : NonSimple β) {c : ℝ} (hc : c ∈ caps β) : bTm β c < 1 := by
  unfold bTm
  have h1 := Int.le_ceil (β * c)
  have h2 : (⌈β * c⌉ : ℝ) ≠ β * c := fun h => hns c hc ⌈β * c⌉ h.symm
  have h3 : β * c < ⌈β * c⌉ := lt_of_le_of_ne h1 h2.symm
  linarith

omit [Fact (IsIntegral ℤ β)] in
/-- The orbit of a cap stays in the caps (with `IsPisot β`). -/
private theorem cf_bTm_mem_caps (hPi : IsPisot β) {c : ℝ} (hc : c ∈ caps β) :
    bTm β c ∈ caps β := by
  have hβ := beta_pos hPi
  have hc0 := (caps_mem hc).1
  have hpos : 0 < β * c := mul_pos hβ hc0
  have hceil : 0 < ⌈β * c⌉ := Int.ceil_pos.mpr hpos
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = ⌈β * c⌉ - 1 := ⟨(⌈β * c⌉ - 1).toNat, by omega⟩
  have hjr : (j : ℝ) = (⌈β * c⌉ : ℝ) - 1 := by exact_mod_cast hj
  have hjlt : (j : ℝ) < β * c := by rw [hjr]; linarith [Int.ceil_lt_add_one (β * c)]
  have hmem := capAfter_mem_caps hc (u := [j]) ⟨hjlt, trivial⟩
  have e : capAfter β c [j] = bTm β c := by
    show min 1 (β * c - j) = _
    rw [min_eq_right]
    · unfold bTm
      rw [hjr]
      ring
    · rw [hjr]
      linarith [Int.le_ceil (β * c)]
  rwa [e] at hmem

omit [Fact (IsIntegral ℤ β)] in
private theorem cf_bTm_iter_caps (hPi : IsPisot β) {c : ℝ} (hc : c ∈ caps β) (n : ℕ) :
    (bTm β)^[n] c ∈ caps β := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact cf_bTm_mem_caps hPi ih

omit [Fact (IsIntegral ℤ β)] in
private theorem cf_bTm_iter (hPi : IsPisot β) (hns : NonSimple β) {c : ℝ} (hc : c ∈ caps β)
    (hc1 : c < 1) (n : ℕ) : (bTm β)^[n] c ∈ caps β ∧ (bTm β)^[n] c < 1 := by
  refine ⟨cf_bTm_iter_caps hPi hc n, ?_⟩
  cases n with
  | zero => exact hc1
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact cf_bTm_lt_one hns (cf_bTm_iter_caps hPi hc n)

omit [Fact (IsIntegral ℤ β)] in
/-- Periodic caps are `< 1` (with `IsPisot β`). -/
private theorem cf_isPer_lt_one (hPi : IsPisot β) (hns : NonSimple β) {c : ℝ} (hc : IsPer β c) :
    c < 1 := by
  obtain ⟨hcm, n, hn, he⟩ := hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, Function.iterate_succ_apply'] at he
  rw [← he]
  exact cf_bTm_lt_one hns (cf_bTm_iter_caps hPi hcm m)

private theorem cf_lastL_iter (k : BT hP) (n : ℕ) :
    (lastL (S := bargeSubst hP))^[n] k = typeE hP ((bTm β)^[n] (br hP k)) := by
  induction n with
  | zero => exact (cf_typeE_br k).symm
  | succ n ih =>
    have e1 : (lastL (S := bargeSubst hP))^[n + 1] k =
        lastL (S := bargeSubst hP) ((lastL (S := bargeSubst hP))^[n] k) :=
      Function.iterate_succ_apply' _ n k
    rw [e1, ih, lastL_barge, br_typeE hP (cf_bTm_iter_caps hP (cf_br_caps k) n),
      Function.iterate_succ_apply']

private theorem cf_firstL_iter_b0 (hns : NonSimple β) (k : BT hP) (n : ℕ) :
    (firstL (S := bargeSubst hP))^[n] k = b0 hP ↔ k = b0 hP := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have e1 : (firstL (S := bargeSubst hP))^[n + 1] k =
        (firstL (S := bargeSubst hP))^[n] (firstL (S := bargeSubst hP) k) :=
      Function.iterate_succ_apply _ n k
    rw [e1]
    exact (ih _).trans (firstL_eq_b0_iff hP hns k)

/-- Barge's Property 1 in terms of end points. -/
private theorem cf_property1 {a b : BT hP} (h : (bargeSubst hP).Legal2 a b) (hb : b ≠ b0 hP) :
    br hP a = bl hP b := by
  obtain ⟨n, c, t, h1, h2⟩ := h
  have hne : b.val ≠ 0 := by
    intro h0
    apply hb
    exact Fin.ext h0
  have key := pred_type_of_adjacent hP (v := 0) h1 h2 (by simp [right]) hne
  show bs hP a.succ = bs hP b.castSucc
  congr 1
  ext
  simp only [Fin.val_succ, Fin.val_castSucc]
  exact key

private theorem cf_left (hns : NonSimple β) {k : BT hP} (hk : k ≠ b0 hP) {ε : ℝ} (hε : 0 < ε)
    (h : (bargeSubst hP).GermR ε k (b0 hP)) :
    ∃ c : ℝ, IsPer β c ∧ ∃ ε > 0, (bargeSubst hP).GermR ε (typeS hP c) (b0 hP) := by
  obtain ⟨n, hn⟩ := eventually_firstL hP hns
  obtain ⟨ε', hε', hg⟩ := cf_germR_iterate (primitive_barge hP) hε h n
  have hb : (firstL (S := bargeSubst hP))^[n] (b0 hP) = b0 hP :=
    (cf_firstL_iter_b0 hns _ n).2 rfl
  rcases hn k with h0 | ⟨c, hc, hck⟩
  · exact absurd ((cf_firstL_iter_b0 hns k n).1 h0) hk
  · rw [hck, hb] at hg
    exact ⟨c, hc, ε', hε', hg⟩

end CfBarge


variable {β : ℝ} [Fact (IsIntegral ℤ β)] {hP : IsPisot β} (hns : NonSimple β)
include hns
variable (hr : ¬ (bargeSubst hP).Rank1 β)
include hr

/-- Barge, Lemma `stably equiv 1` (configuration argument). -/
theorem lemma1 :
    (∃ c : ℝ, IsPer β c ∧ ∃ ε > 0, (bargeSubst hP).GermR ε (typeS hP c) (b0 hP)) ∨
    (∃ c c' : ℝ, IsPer β c ∧ IsPer β c' ∧ c ≠ c' ∧
      ∃ ε > 0, (bargeSubst hP).GermR ε (typeS hP c) (typeS hP c')) := by
  have hS := isPisotOver_barge hP (nonint_of_nonSimple hns)
  have h2 := two_le_cr hS hr
  obtain ⟨-, -, T, hT, h0, -⟩ := exists_fixed_fam hS
  have hTt : ∀ j, (bargeSubst hP).IsTiling (T j) := fun j => (hT.1 j).1
  have hdisj : ∀ i j, i ≠ j → ∀ τ, τ ∈ T i → τ ∈ T j → False := by
    intro i j hij τ hi hj
    have := hT.2.2 i j hij 0
    simp only [Function.iterate_zero, id_eq] at this
    have hm : τ ∈ T i ∩ T j := ⟨hi, hj⟩
    rw [this] at hm
    exact hm
  obtain ⟨M, d, -, e, he, heσ, hng⟩ := cf_first_mismatch hS (by omega) hT h0
  have hes : Function.Surjective e := Finite.surjective_of_injective he
  -- members whose tile covers `M` agree there
  have hmatch : ∀ j, M < (bargeSubst hP).right (cf_dpL (T j) M) →
      cf_dpR (T (e j)) (M + d) = cf_mv d (cf_dpR (T j) M) := by
    intro j hj
    obtain ⟨hL, hL1, -⟩ := cf_dpL_spec (hTt j) M
    have hR : cf_dpR (T j) M = cf_dpL (T j) M := cf_dpR_eq (hTt j) hL hL1.le hj
    have hσ' : cf_mv d (cf_dpL (T j) M) ∈ T (e j) := by
      rw [← heσ j]
      exact (cf_dpL_spec (hTt (e j)) (M + d)).1
    have hR' : cf_dpR (T (e j)) (M + d) = cf_mv d (cf_dpL (T j) M) :=
      cf_dpR_eq (hTt (e j)) hσ' (by rw [cf_mv_pos]; linarith) (by rw [cf_mv_right]; linarith)
    rw [hR, hR']
  -- the members in `D`
  have hDfacts : ∀ j, cf_dpR (T (e j)) (M + d) ≠ cf_mv d (cf_dpR (T j) M) →
      (bargeSubst hP).right (cf_dpL (T j) M) = M ∧ (cf_dpR (T j) M).pos = M ∧
      (cf_dpR (T (e j)) (M + d)).pos = M + d ∧
      (cf_dpR (T j) M).type ≠ (cf_dpR (T (e j)) (M + d)).type ∧
      (bargeSubst hP).Legal2 (cf_dpL (T j) M).type (cf_dpR (T j) M).type ∧
      (bargeSubst hP).Legal2 (cf_dpL (T j) M).type (cf_dpR (T (e j)) (M + d)).type := by
    intro j hj
    obtain ⟨hL, hL1, hL2⟩ := cf_dpL_spec (hTt j) M
    have hrM : (bargeSubst hP).right (cf_dpL (T j) M) = M := by
      rcases hL2.lt_or_eq with h | h
      · exact absurd (hmatch j h) hj
      · exact h.symm
    have hp1 : (cf_dpR (T j) M).pos = M := by
      have := cf_dpR_pos_of_right (hTt j) hL
      rwa [hrM] at this
    have hσ' : cf_mv d (cf_dpL (T j) M) ∈ T (e j) := by
      rw [← heσ j]
      exact (cf_dpL_spec (hTt (e j)) (M + d)).1
    have hrM' : (bargeSubst hP).right (cf_mv d (cf_dpL (T j) M)) = M + d := by
      rw [cf_mv_right, hrM]
    have hp2 : (cf_dpR (T (e j)) (M + d)).pos = M + d := by
      have := cf_dpR_pos_of_right (hTt (e j)) hσ'
      rwa [hrM'] at this
    refine ⟨hrM, hp1, hp2, ?_, ?_, ?_⟩
    · intro htype
      apply hj
      apply Tile.ext
      · rw [cf_mv_type, htype]
      · rw [cf_mv_pos, hp1, hp2]
    · exact legal2_of_adjacent (hT.1 j) hL (cf_dpR_spec (hTt j) M).1 (by rw [hrM, hp1])
    · have := legal2_of_adjacent (hT.1 (e j)) hσ' (cf_dpR_spec (hTt (e j)) (M + d)).1
        (by rw [hrM', hp2])
      exact this
  have hP2 : ∀ j, cf_dpR (T (e j)) (M + d) ≠ cf_mv d (cf_dpR (T j) M) →
      (cf_dpR (T j) M).type = b0 hP ∨ (cf_dpR (T (e j)) (M + d)).type = b0 hP := by
    intro j hj
    obtain ⟨-, -, -, hne, hl1, hl2⟩ := hDfacts j hj
    exact property2 hP hl1 hl2 hne
  have hXu : ∀ j j', cf_dpR (T (e j)) (M + d) ≠ cf_mv d (cf_dpR (T j) M) →
      cf_dpR (T (e j')) (M + d) ≠ cf_mv d (cf_dpR (T j') M) →
      (cf_dpR (T j) M).type = b0 hP → (cf_dpR (T j') M).type = b0 hP → j = j' := by
    intro j j' hj hj' h1 h2
    by_contra hne
    have e1 : cf_dpR (T j) M = cf_dpR (T j') M :=
      Tile.ext (h1.trans h2.symm) ((hDfacts j hj).2.1.trans (hDfacts j' hj').2.1.symm)
    exact hdisj j j' hne _ (cf_dpR_spec (hTt j) M).1
      (by rw [e1]; exact (cf_dpR_spec (hTt j') M).1)
  have hYu : ∀ j j', cf_dpR (T (e j)) (M + d) ≠ cf_mv d (cf_dpR (T j) M) →
      cf_dpR (T (e j')) (M + d) ≠ cf_mv d (cf_dpR (T j') M) →
      (cf_dpR (T (e j)) (M + d)).type = b0 hP → (cf_dpR (T (e j')) (M + d)).type = b0 hP →
      j = j' := by
    intro j j' hj hj' h1 h2
    by_contra hne
    have e1 : cf_dpR (T (e j)) (M + d) = cf_dpR (T (e j')) (M + d) :=
      Tile.ext (h1.trans h2.symm) ((hDfacts j hj).2.2.1.trans (hDfacts j' hj').2.2.1.symm)
    exact hdisj (e j) (e j') (he.ne hne) _ (cf_dpR_spec (hTt (e j)) (M + d)).1
      (by rw [e1]; exact (cf_dpR_spec (hTt (e j')) (M + d)).1)
  -- `D` is not empty
  obtain ⟨i, hi⟩ : ∃ i, cf_dpR (T (e i)) (M + d) ≠ cf_mv d (cf_dpR (T i) M) := by
    by_contra hcon
    push Not at hcon
    exact hng ⟨e, hes, hcon⟩
  by_cases hcase : ∀ j, j ≠ i → cf_dpR (T (e j)) (M + d) = cf_mv d (cf_dpR (T j) M)
  · -- `D = {i}`
    obtain ⟨-, hp1, hp2, hne, -, -⟩ := hDfacts i hi
    obtain ⟨ε, hε, hg⟩ := cf_germ_of_agree hS h2 hT he i hcase hp1 hp2
    left
    rcases hP2 i hi with hx | hy
    · rw [hx] at hg hne
      exact cf_left hns (Ne.symm hne) hε (cf_germR_symm hg)
    · rw [hy] at hg hne
      exact cf_left hns hne hε hg
  · -- `D = {i₁, i₂}`
    push Not at hcase
    obtain ⟨j, hji, hj⟩ := hcase
    obtain ⟨i₁, i₂, h12, hD1, hD2, hx1, hy2⟩ : ∃ i₁ i₂, i₁ ≠ i₂ ∧
        cf_dpR (T (e i₁)) (M + d) ≠ cf_mv d (cf_dpR (T i₁) M) ∧
        cf_dpR (T (e i₂)) (M + d) ≠ cf_mv d (cf_dpR (T i₂) M) ∧
        (cf_dpR (T i₁) M).type = b0 hP ∧ (cf_dpR (T (e i₂)) (M + d)).type = b0 hP := by
      rcases hP2 i hi with hxi | hyi <;> rcases hP2 j hj with hxj | hyj
      · exact absurd (hXu j i hj hi hxj hxi) hji
      · exact ⟨i, j, hji.symm, hi, hj, hxi, hyj⟩
      · exact ⟨j, i, hji, hj, hi, hxj, hyi⟩
      · exact absurd (hYu j i hj hi hyj hyi) hji
    have hx2 : (cf_dpR (T i₂) M).type ≠ b0 hP := fun h => h12 (hXu i₁ i₂ hD1 hD2 hx1 h)
    have hy1 : (cf_dpR (T (e i₁)) (M + d)).type ≠ b0 hP := fun h =>
      h12 (hYu i₁ i₂ hD1 hD2 h hy2)
    have hDonly : ∀ k, k ≠ i₁ → k ≠ i₂ →
        cf_dpR (T (e k)) (M + d) = cf_mv d (cf_dpR (T k) M) := by
      intro k hk1 hk2
      by_contra hk
      rcases hP2 k hk with h | h
      · exact hk1 (hXu k i₁ hk hD1 h hx1)
      · exact hk2 (hYu k i₂ hk hD2 h hy2)
    obtain ⟨hr1, hp11, hp12, -, -, hl12⟩ := hDfacts i₁ hD1
    obtain ⟨hr2, hp21, hp22, -, hl21, -⟩ := hDfacts i₂ hD2
    -- rematch with the swap
    obtain ⟨e', he'def⟩ : ∃ e' : Fin ((bargeSubst hP).cr β) → Fin ((bargeSubst hP).cr β),
        e' = fun k => e (Equiv.swap i₁ i₂ k) := ⟨_, rfl⟩
    have he' : Function.Injective e' := by
      rw [he'def]
      exact he.comp (Equiv.injective _)
    have he'2 : e' i₂ = e i₁ := by rw [he'def]; dsimp only; rw [Equiv.swap_apply_right]
    have he'1 : e' i₁ = e i₂ := by rw [he'def]; dsimp only; rw [Equiv.swap_apply_left]
    have he'k : ∀ k, k ≠ i₁ → k ≠ i₂ → e' k = e k := fun k h1 h2 => by
      rw [he'def]; dsimp only; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hag' : ∀ k, k ≠ i₂ → cf_dpR (T (e' k)) (M + d) = cf_mv d (cf_dpR (T k) M) := by
      intro k hk
      by_cases hk1 : k = i₁
      · rw [hk1, he'1]
        apply Tile.ext
        · rw [cf_mv_type, hy2, hx1]
        · rw [cf_mv_pos, hp22, hp11]
      · rw [he'k k hk1 hk]
        exact hDonly k hk1 hk
    have hq2 : (cf_dpR (T (e' i₂)) (M + d)).pos = M + d := by rw [he'2]; exact hp12
    obtain ⟨ε, hε, hg⟩ := cf_germ_of_agree hS h2 hT he' i₂ hag' hp21 hq2
    rw [he'2] at hg
    -- the two tiles starting at `M` differ
    have hxy : (cf_dpR (T i₂) M).type ≠ (cf_dpR (T (e i₁)) (M + d)).type := by
      intro hxy
      apply hng
      refine ⟨e', Finite.surjective_of_injective he', fun k => ?_⟩
      by_cases hk : k = i₂
      · rw [hk, he'2]
        apply Tile.ext
        · rw [cf_mv_type]
          exact hxy.symm
        · rw [cf_mv_pos, hp12, hp21]
      · exact hag' k hk
    have hz := cf_bl_caps hx2
    have hz' := cf_bl_caps hy1
    have hz1 := bl_lt_one hP (cf_dpR (T i₂) M).type
    have hz1' := bl_lt_one hP (cf_dpR (T (e i₁)) (M + d)).type
    -- the two caps never merge
    have hnm : ∀ n, (bTm β)^[n] (bl hP (cf_dpR (T i₂) M).type) ≠
        (bTm β)^[n] (bl hP (cf_dpR (T (e i₁)) (M + d)).type) := by
      intro n hn
      have hb2 := cf_property1 hl21 hx2
      have hb1 := cf_property1 hl12 hy1
      have hlast : (lastL (S := bargeSubst hP))^[n] (cf_dpL (T i₂) M).type =
          (lastL (S := bargeSubst hP))^[n] (cf_dpL (T i₁) M).type := by
        rw [cf_lastL_iter (cf_dpL (T i₂) M).type n, cf_lastL_iter (cf_dpL (T i₁) M).type n, hb2,
          hb1, hn]
      have m2 := Ψ_iterate_mono n (Set.singleton_subset_iff.mpr (cf_dpL_spec (hTt i₂) M).1)
        (last_mem_iterate n (cf_dpL (T i₂) M))
      have m1 := Ψ_iterate_mono n (Set.singleton_subset_iff.mpr (cf_dpL_spec (hTt i₁) M).1)
        (last_mem_iterate n (cf_dpL (T i₁) M))
      rw [hr2] at m2
      rw [hr1, ← hlast] at m1
      have hm := Set.mem_inter m1 m2
      rw [hT.2.2 i₁ i₂ h12 n] at hm
      exact hm
    -- push forward to periodic caps
    obtain ⟨n, hn⟩ := eventually_firstL hP hns
    obtain ⟨ε', hε', hg'⟩ := cf_germR_iterate (primitive_barge hP) hε hg n
    have hfx := firstL_iterate_typeS hP hns hz hz1 n
    rw [cf_typeS_bl (cf_dpR (T i₂) M).type] at hfx
    have hfy := firstL_iterate_typeS hP hns hz' hz1' n
    rw [cf_typeS_bl (cf_dpR (T (e i₁)) (M + d)).type] at hfy
    rcases hn (cf_dpR (T i₂) M).type with h0x | ⟨c, hc, hcx⟩
    · exact absurd ((cf_firstL_iter_b0 hns _ n).1 h0x) hx2
    rcases hn (cf_dpR (T (e i₁)) (M + d)).type with h0y | ⟨c', hc', hcy⟩
    · exact absurd ((cf_firstL_iter_b0 hns _ n).1 h0y) hy1
    right
    refine ⟨c, c', hc, hc', ?_, ε', hε', ?_⟩
    · intro hcc
      apply hnm n
      have e1 : c = (bTm β)^[n] (bl hP (cf_dpR (T i₂) M).type) := by
        have k1 := bl_typeS hP (Or.inr ⟨hc.1, cf_isPer_lt_one hP hns hc⟩)
        have k2 := bl_typeS hP (Or.inr (cf_bTm_iter hP hns hz hz1 n))
        rw [← hcx, hfx] at k1
        exact k1.symm.trans k2
      have e2 : c' = (bTm β)^[n] (bl hP (cf_dpR (T (e i₁)) (M + d)).type) := by
        have k1 := bl_typeS hP (Or.inr ⟨hc'.1, cf_isPer_lt_one hP hns hc'⟩)
        have k2 := bl_typeS hP (Or.inr (cf_bTm_iter hP hns hz' hz1' n))
        rw [← hcy, hfy] at k1
        exact k1.symm.trans k2
      rw [← e1, ← e2, hcc]
    · rw [hcx, hcy] at hg'
      exact hg'

end

end GelfondSarnak.Barge
