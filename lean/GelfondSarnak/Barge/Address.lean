import GelfondSarnak.Barge.Repetitive
import GelfondSarnak.Barge.Internal

/-!
# Internal addresses of tilings

Replacement for the maximal equicontinuous factor and strong regional proximality in Barge's
papers. For a primitive substitution with Pisot inflation `β` and lengths in `ℤ[β]`
(`IsPisotOver`), the windows `win c` are the closures of the internal coordinates of the
type-`c` positions in the reference set `Ref = ⋃ₙ Ψⁿ{⟨a₀, 0⟩}`. An address of a tiling `X` is a
pair `(x, ω)` with `τ.pos − x ∈ ℤ[β]` and `Φ(τ.pos − x) − ω ∈ win τ.type` for all its tiles
(`IsAddr`). Every tiling of `Ω` has an address (`exists_isAddr`), unique up to the change of base
point (`isAddr_unique`): the internal coordinates of its tiles are dense in the translated windows
(`closure_addr`). Addresses are equivariant (`isAddr_Ψ`, `isAddr_shift`), pass to limits
(`isAddr_limit`), and bounded addresses leave finitely many windows (`finite_windows`, Meyer).
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot Filter Topology

noncomputable section

namespace TSubst

/-- A primitive tile substitution whose inflation is a non-integer Pisot number `β` and whose
lengths lie in `ℤ[β]`. -/
structure IsPisotOver (S : TSubst) (β : ℝ) : Prop where
  infl_eq : S.infl = β
  pisot : IsPisot β
  nonint : ∀ n : ℤ, β ≠ n
  len_mem : ∀ a, S.len a ∈ ZB β
  prim : S.Primitive

variable (S : TSubst)

/-- A self-starting letter (fixed choice). -/
def seedA : S.A := (exists_self_start (S := S)).choose

/-- The reference set: all supertiles of the seed letter at `0`. -/
def Ref : Set (Tile S.A) := ⋃ n : ℕ, S.ST n S.seedA

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- The window of type `c`. -/
def win (c : S.A) : Set (Intl β) := closure (intl β '' {u | (⟨c, u⟩ : Tile S.A) ∈ S.Ref})

/-- `(x, ω)` is an address of `X`. -/
def IsAddr (X : Set (Tile S.A)) (x : ℝ) (ω : Intl β) : Prop :=
  ∀ τ ∈ X, τ.pos - x ∈ ZB β ∧ intl β (τ.pos - x) - ω ∈ S.win β τ.type

/-- Two sets of tiles have a common address. -/
def SameAddr (X Y : Set (Tile S.A)) : Prop := ∃ x ω, S.IsAddr β X x ω ∧ S.IsAddr β Y x ω

/-- Internal coordinates of `β`. -/
def phiB : Intl β := intl β β

variable {S β}

/-! ### Auxiliary lemmas -/

theorem ST_subset_Ref (n : ℕ) : S.ST n S.seedA ⊆ S.Ref :=
  Set.subset_iUnion (fun n => S.ST n S.seedA) n

theorem ST_succ (n : ℕ) (a : S.A) : S.ST (n + 1) a = S.Ψ (S.ST n a) :=
  Function.iterate_succ_apply' _ _ _

omit [Fact (IsIntegral ℤ β)] in
theorem isClosed_win (c : S.A) : IsClosed (S.win β c) := isClosed_closure

omit [Fact (IsIntegral ℤ β)] in
theorem intl_mem_win {c : S.A} {u : ℝ} (hu : (⟨c, u⟩ : Tile S.A) ∈ S.Ref) :
    intl β u ∈ S.win β c :=
  subset_closure ⟨u, hu, rfl⟩

omit [Fact (IsIntegral ℤ β)] in
theorem off_mem_ZB (hlen : ∀ a, S.len a ∈ ZB β) (a : S.A) (k : ℕ) : S.off a k ∈ ZB β := by
  unfold off
  apply list_sum_mem
  intro y hy
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
  exact hlen b

theorem norm_phiB_mul_le (w : Intl β) : ‖phiB β * w‖ ≤ rho β * ‖w‖ := by
  unfold phiB
  rw [intl_beta]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg rho_nonneg (norm_nonneg _))).2 fun σ => ?_
  show ‖σ.1 (gen β) * w σ‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (le_rho σ) (norm_le_pi_norm w σ) (norm_nonneg _) rho_nonneg

theorem norm_phiB_pow_mul_le (n : ℕ) (w : Intl β) : ‖phiB β ^ n * w‖ ≤ rho β ^ n * ‖w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    calc _ ≤ rho β * ‖phiB β ^ n * w‖ := norm_phiB_mul_le _
      _ ≤ rho β * (rho β ^ n * ‖w‖) := mul_le_mul_of_nonneg_left ih rho_nonneg
      _ = _ := by ring

omit [Fact (IsIntegral ℤ β)] in
theorem isAddr_rebase' {X : Set (Tile S.A)} {x : ℝ} {ω : Intl β} (h : S.IsAddr β X x ω)
    {v : ℝ} (hv : v ∈ ZB β) : S.IsAddr β X (x + v) (ω - intl β v) := by
  intro τ hτ
  obtain ⟨h1, h2⟩ := h τ hτ
  have heq : τ.pos - (x + v) = (τ.pos - x) - v := by ring
  refine ⟨by rw [heq]; exact sub_mem h1 hv, ?_⟩
  rw [heq, intl_sub h1 hv]
  convert h2 using 1
  abel

/-- The seed letter starts one of its own supertiles. -/
theorem exists_ST_subset_add : ∃ k, 0 < k ∧ ∀ n, S.ST n S.seedA ⊆ S.ST (n + k) S.seedA := by
  obtain ⟨k, hk, hself⟩ := Classical.choose_spec (exists_self_start (S := S))
  refine ⟨k, hk, fun n => ?_⟩
  have h1 : ({⟨S.seedA, 0⟩} : Set (Tile S.A)) ⊆ S.ST k S.seedA :=
    Set.singleton_subset_iff.2 hself
  have h2 := (Monotone.iterate (fun _ _ h => S.Ψ_mono h) n) h1
  unfold ST at h2 ⊢
  rwa [← Function.iterate_add_apply] at h2

theorem seed_mem_Ref : (⟨S.seedA, 0⟩ : Tile S.A) ∈ S.Ref := by
  exact Set.mem_iUnion.2 ⟨0, Set.mem_singleton _⟩

theorem zero_mem_win_seed : (0 : Intl β) ∈ S.win β S.seedA := by
  have := intl_mem_win (β := β) (S := S) seed_mem_Ref
  rwa [intl_zero] at this

theorem Ψ_Ref_subset : S.Ψ S.Ref ⊆ S.Ref := by
  rintro σ ⟨τ, hτ, hσ⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hτ
  refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [ST_succ]
  exact ⟨τ, hn, hσ⟩

section Pisot

variable (hS : S.IsPisotOver β)
include hS

omit [Fact (IsIntegral ℤ β)] in
theorem pos_mem_ZB_Ψ {X : Set (Tile S.A)} (hX : ∀ τ ∈ X, τ.pos ∈ ZB β) :
    ∀ σ ∈ S.Ψ X, σ.pos ∈ ZB β := by
  rintro σ ⟨ρ, hρ, hσ⟩
  obtain ⟨k, hk, rfl⟩ := S.mem_subTiles.mp hσ
  show S.infl * ρ.pos + S.off ρ.type k ∈ ZB β
  rw [hS.infl_eq]
  exact add_mem (mul_mem beta_mem_ZB (hX ρ hρ)) (off_mem_ZB hS.len_mem _ _)

omit [Fact (IsIntegral ℤ β)] in
theorem pos_mem_ZB_of_mem_ST (n : ℕ) : ∀ τ ∈ S.ST n S.seedA, τ.pos ∈ ZB β := by
  induction n with
  | zero =>
    intro τ hτ
    have : τ = ⟨S.seedA, 0⟩ := hτ
    rw [this]
    exact zero_mem _
  | succ n ih =>
    rw [ST_succ]
    exact pos_mem_ZB_Ψ hS ih

theorem pos_mem_ZB_of_mem_Ref {τ : Tile S.A} (hτ : τ ∈ S.Ref) : τ.pos ∈ ZB β := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hτ
  exact pos_mem_ZB_of_mem_ST hS n τ hn

theorem tendsto_phiB_pow_mul (ω : Intl β) :
    Tendsto (fun n : ℕ => phiB β ^ n * ω) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => norm_phiB_pow_mul_le n ω) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rho_nonneg
    (rho_lt_one hS.pisot)).mul_const ‖ω‖

theorem eq_zero_of_phiB_pow_mul {k : ℕ} (hk : 0 < k) {ω : Intl β} (h : phiB β ^ k * ω = ω) :
    ω = 0 := by
  have h1 := norm_phiB_pow_mul_le k ω
  rw [h] at h1
  have h2 : rho β ^ k < 1 := pow_lt_one₀ rho_nonneg (rho_lt_one hS.pisot) hk.ne'
  have h3 : ‖ω‖ ≤ 0 := by nlinarith [norm_nonneg ω]
  exact norm_le_zero_iff.1 h3

omit hS in
/-- A bound on the internal coordinates of the offsets. -/
theorem exists_off_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (a : S.A) (k : ℕ), k < (S.sub a).length →
    ‖intl β (S.off a k)‖ ≤ C₀ := by
  refine ⟨∑ a : S.A, ∑ k ∈ Finset.range (S.sub a).length, ‖intl β (S.off a k)‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun a k hk => ?_⟩
  calc ‖intl β (S.off a k)‖ ≤ ∑ k ∈ Finset.range (S.sub a).length, ‖intl β (S.off a k)‖ :=
        Finset.single_le_sum (f := fun k => ‖intl β (S.off a k)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.2 hk)
    _ ≤ _ := Finset.single_le_sum
          (f := fun a => ∑ k ∈ Finset.range (S.sub a).length, ‖intl β (S.off a k)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)

/-- A bound on the internal coordinates of the positions of `Ref`. -/
theorem exists_pos_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ S.Ref, ‖intl β τ.pos‖ ≤ B := by
  obtain ⟨C₀, hC₀, hoff⟩ := exists_off_bound (S := S) (β := β)
  have hr := rho_lt_one hS.pisot
  have hr0 : (0 : ℝ) ≤ rho β := rho_nonneg
  refine ⟨C₀ / (1 - rho β), div_nonneg hC₀ (by linarith), ?_⟩
  have hne : 1 - rho β ≠ 0 := by linarith
  have hB : rho β * (C₀ / (1 - rho β)) + C₀ = C₀ / (1 - rho β) := by
    field_simp
    ring
  have key : ∀ n, ∀ τ ∈ S.ST n S.seedA, ‖intl β τ.pos‖ ≤ C₀ / (1 - rho β) := by
    intro n
    induction n with
    | zero =>
      intro τ hτ
      have : τ = ⟨S.seedA, 0⟩ := hτ
      rw [this]
      simp only [intl_zero, norm_zero]
      exact div_nonneg hC₀ (by linarith)
    | succ n ih =>
      rw [ST_succ]
      rintro σ ⟨ρ, hρ, hσ⟩
      obtain ⟨k, hk, rfl⟩ := S.mem_subTiles.mp hσ
      show ‖intl β (S.infl * ρ.pos + S.off ρ.type k)‖ ≤ _
      have hρZ : ρ.pos ∈ ZB β := pos_mem_ZB_of_mem_ST hS n ρ hρ
      rw [hS.infl_eq, intl_add (mul_mem beta_mem_ZB hρZ) (off_mem_ZB hS.len_mem _ _)]
      calc _ ≤ ‖intl β (β * ρ.pos)‖ + ‖intl β (S.off ρ.type k)‖ := norm_add_le _ _
        _ ≤ rho β * ‖intl β ρ.pos‖ + C₀ := add_le_add (norm_intl_mul_le hρZ) (hoff _ _ hk)
        _ ≤ rho β * (C₀ / (1 - rho β)) + C₀ := by gcongr; exact ih ρ hρ
        _ = _ := hB
  intro τ hτ
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hτ
  exact key n τ hn

theorem exists_win_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : S.A, ∀ w ∈ S.win β c, ‖w‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := exists_pos_bound hS
  refine ⟨B, hB0, fun c w hw => ?_⟩
  have hsub : S.win β c ⊆ Metric.closedBall 0 B := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hB ⟨c, u⟩ hu
  have := hsub hw
  rwa [mem_closedBall_zero_iff] at this

theorem isCompact_win (c : S.A) : IsCompact (S.win β c) := by
  obtain ⟨C, -, hC⟩ := exists_win_bound hS
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_iff_forall_norm_le.2 ⟨C, hC c⟩)

/-- Self-similarity of the windows. -/
theorem win_selfsim {τ σ : Tile S.A} (hσ : σ ∈ S.subTiles τ) {w : Intl β}
    (hw : w ∈ S.win β τ.type) :
    phiB β * w + intl β (σ.pos - β * τ.pos) ∈ S.win β σ.type := by
  obtain ⟨k, hk, rfl⟩ := S.mem_subTiles.mp hσ
  have hoff : (S.infl * τ.pos + S.off τ.type k) - β * τ.pos = S.off τ.type k := by
    rw [hS.infl_eq]; ring
  show phiB β * w + intl β ((S.infl * τ.pos + S.off τ.type k) - β * τ.pos) ∈
    S.win β (S.sub τ.type)[k]
  rw [hoff]
  refine map_mem_closure (f := fun w => phiB β * w + intl β (S.off τ.type k))
    (by fun_prop) hw ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨β * u + S.off τ.type k, ?_, ?_⟩
  · apply Ψ_Ref_subset
    refine ⟨⟨τ.type, u⟩, hu, ?_⟩
    rw [S.mem_subTiles]
    refine ⟨k, hk, ?_⟩
    rw [hS.infl_eq]
  · have hu' : u ∈ ZB β := pos_mem_ZB_of_mem_Ref hS (τ := ⟨τ.type, u⟩) hu
    simp only
    rw [intl_add (mul_mem beta_mem_ZB hu') (off_mem_ZB hS.len_mem _ _),
      intl_mul beta_mem_ZB hu']
    rfl

theorem isAddr_Ψ {X : Set (Tile S.A)} {x : ℝ} {ω : Intl β} (h : S.IsAddr β X x ω) :
    S.IsAddr β (S.Ψ X) (β * x) (phiB β * ω) := by
  rintro σ ⟨τ, hτ, hσ⟩
  obtain ⟨h1, h2⟩ := h τ hτ
  have hoff : σ.pos - β * τ.pos ∈ ZB β := by
    obtain ⟨k, hk, rfl⟩ := S.mem_subTiles.mp hσ
    have : (S.infl * τ.pos + S.off τ.type k) - β * τ.pos = S.off τ.type k := by
      rw [hS.infl_eq]; ring
    show (S.infl * τ.pos + S.off τ.type k) - β * τ.pos ∈ ZB β
    rw [this]
    exact off_mem_ZB hS.len_mem _ _
  have heq : σ.pos - β * x = (σ.pos - β * τ.pos) + β * (τ.pos - x) := by ring
  have hb : β * (τ.pos - x) ∈ ZB β := mul_mem beta_mem_ZB h1
  refine ⟨by rw [heq]; exact add_mem hoff hb, ?_⟩
  rw [heq, intl_add hoff hb, intl_mul beta_mem_ZB h1]
  have := win_selfsim hS hσ h2
  convert this using 1
  unfold phiB
  ring

theorem isAddr_Ψ_iterate {X : Set (Tile S.A)} {x : ℝ} {ω : Intl β} (h : S.IsAddr β X x ω)
    (n : ℕ) : S.IsAddr β ((S.Ψ^[n]) X) (β ^ n * x) (phiB β ^ n * ω) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact isAddr_Ψ hS ih

/-- Every tiling of `Ω` has an address. -/
theorem exists_isAddr {X : Set (Tile S.A)} (hX : X ∈ S.Ω) : ∃ x ω, S.IsAddr β X x ω := by
  obtain ⟨p, hp, hST⟩ := tr_ST_subset_ST hS.prim
  -- every window of `X` lies in a translate of `Ref`
  have hwin : ∀ R : ℝ, ∃ s : ℝ, ∀ τ ∈ S.window R X,
      (⟨τ.type, τ.pos - s⟩ : Tile S.A) ∈ S.Ref := by
    intro R
    obtain ⟨a, v, n, hsub⟩ := hX.2 R
    obtain ⟨t, ht⟩ := hST n p le_rfl S.seedA a
    refine ⟨S.infl ^ n * v - t, fun τ hτ => ?_⟩
    have h1 := hsub hτ
    rw [iterate_single_eq_tr, mem_tr] at h1
    have h2 : (⟨τ.type, τ.pos - (S.infl ^ n * v - t)⟩ : Tile S.A) ∈ S.tr t (S.ST n a) := by
      rw [mem_tr]
      have : τ.pos - (S.infl ^ n * v - t) - t = τ.pos - S.infl ^ n * v := by ring
      show (⟨τ.type, τ.pos - (S.infl ^ n * v - t) - t⟩ : Tile S.A) ∈ S.ST n a
      rw [this]
      exact h1
    exact ST_subset_Ref (n + p) (ht h2)
  choose s hs using hwin
  obtain ⟨B, hB0, hB⟩ := exists_pos_bound hS
  -- the tile at `0`
  obtain ⟨τ₀, ⟨hτ₀X, hτ₀1, hτ₀2⟩, -⟩ := hX.1 0
  have hτ₀w : ∀ n : ℕ, τ₀ ∈ S.window ((n : ℝ) + 1) X := by
    intro n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨hτ₀X, by linarith, by linarith⟩
  set ωs : ℕ → Intl β := fun n => -intl β (τ₀.pos - s ((n : ℝ) + 1)) with hωs
  have haddr : ∀ n : ℕ, ∀ τ ∈ S.window ((n : ℝ) + 1) X, τ.pos - τ₀.pos ∈ ZB β ∧
      intl β (τ.pos - τ₀.pos) - ωs n ∈ S.win β τ.type := by
    intro n τ hτ
    have hu := hs _ τ hτ
    have hu₀ := hs _ τ₀ (hτ₀w n)
    have hZ := pos_mem_ZB_of_mem_Ref hS hu
    have hZ₀ := pos_mem_ZB_of_mem_Ref hS hu₀
    simp only at hZ hZ₀
    have heq : τ.pos - τ₀.pos = (τ.pos - s ((n : ℝ) + 1)) - (τ₀.pos - s ((n : ℝ) + 1)) := by
      ring
    refine ⟨by rw [heq]; exact sub_mem hZ hZ₀, ?_⟩
    rw [heq, intl_sub hZ hZ₀, hωs]
    simp only [sub_neg_eq_add, sub_add_cancel]
    exact intl_mem_win hu
  have hbdd : ∀ n, ωs n ∈ Metric.closedBall (0 : Intl β) B := by
    intro n
    rw [mem_closedBall_zero_iff, hωs]
    simp only [norm_neg]
    exact hB ⟨τ₀.type, τ₀.pos - s ((n : ℝ) + 1)⟩ (hs _ τ₀ (hτ₀w n))
  obtain ⟨ω, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbdd
  refine ⟨τ₀.pos, ω, fun τ hτ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (|τ.pos| + 1)
  have hτw : ∀ n, N ≤ n → τ ∈ S.window ((n : ℝ) + 1) X := by
    intro n hn
    have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    exact window_mono (by linarith) X (mem_window_abs_add_one.2 hτ)
  refine ⟨(haddr N τ (hτw N le_rfl)).1, ?_⟩
  refine (isClosed_win τ.type).mem_of_tendsto (tendsto_const_nhds.sub hlim) ?_
  refine eventually_atTop.2 ⟨N, fun k hk => ?_⟩
  exact (haddr (φ k) τ (hτw (φ k) (hk.trans (hφ.id_le k)))).2

/-- Approximate translation invariance forces a small translation: if `K + δ` lies in the
`ε`-neighbourhood of the compact nonempty set `K`, then `‖δ‖ ≤ ε`. -/
theorem norm_le_of_add_mem_thickening {K : Set (Intl β)} (hK : IsCompact K) (hne : K.Nonempty)
    {δ : Intl β} {ε : ℝ} (h : ∀ k ∈ K, ∃ k' ∈ K, ‖k + δ - k'‖ ≤ ε) : ‖δ‖ ≤ ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨k, hk⟩ := hne
    obtain ⟨k', -, hk'⟩ := h k hk
    exact (norm_nonneg _).trans hk'
  refine (pi_norm_le_iff_of_nonneg hε).2 fun σ => ?_
  let ℓ : Intl β → ℝ := fun z => ((starRingEnd ℂ) (δ σ) * z σ).re
  have hℓc : Continuous ℓ := by fun_prop
  have hℓadd : ∀ z₁ z₂, ℓ (z₁ + z₂) = ℓ z₁ + ℓ z₂ := by
    intro z₁ z₂
    simp only [ℓ, Pi.add_apply, mul_add, Complex.add_re]
  have hℓsub : ∀ z₁ z₂, ℓ (z₁ - z₂) = ℓ z₁ - ℓ z₂ := by
    intro z₁ z₂
    simp only [ℓ, Pi.sub_apply, mul_sub, Complex.sub_re]
  have hℓδ : ℓ δ = ‖δ σ‖ ^ 2 := by
    simp only [ℓ, Complex.conj_mul']
    norm_cast
  have hℓle : ∀ z, ℓ z ≤ ‖δ σ‖ * ‖z‖ := by
    intro z
    calc ℓ z ≤ ‖(starRingEnd ℂ) (δ σ) * z σ‖ := Complex.re_le_norm _
      _ = ‖δ σ‖ * ‖z σ‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖δ σ‖ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm z σ) (norm_nonneg _)
  obtain ⟨k, hk, hmax⟩ := hK.exists_isMaxOn hne hℓc.continuousOn
  obtain ⟨k', hk', hkk'⟩ := h k hk
  have h1 : ℓ k' ≤ ℓ k := hmax hk'
  have h2 : ℓ (k + δ - k') ≤ ‖δ σ‖ * ε :=
    (hℓle _).trans (mul_le_mul_of_nonneg_left hkk' (norm_nonneg _))
  rw [hℓsub, hℓadd, hℓδ] at h2
  have h3 : ‖δ σ‖ ^ 2 ≤ ‖δ σ‖ * ε := by linarith
  nlinarith [norm_nonneg (δ σ)]

omit [Fact (IsIntegral ℤ β)] in
/-- Copies of lower-level supertiles inside higher-level supertiles, shifted by `β^m y`. -/
theorem exists_copy : ∃ p : ℕ, ∀ m N, m + p ≤ N → ∃ y, (⟨S.seedA, y⟩ : Tile S.A) ∈ S.Ref ∧
    ∀ τ ∈ S.ST m S.seedA, (⟨τ.type, τ.pos + β ^ m * y⟩ : Tile S.A) ∈ S.ST N S.seedA := by
  obtain ⟨p, -, hmem⟩ := exists_mem_ST hS.prim
  refine ⟨p, fun m N hmN => ?_⟩
  obtain ⟨y, hy⟩ := hmem (N - m) (by omega) S.seedA S.seedA
  refine ⟨y, ST_subset_Ref _ hy, fun τ hτ => ?_⟩
  have h1 : (S.Ψ^[m]) {(⟨S.seedA, y⟩ : Tile S.A)} ⊆ S.ST N S.seedA := by
    have h2 := (Monotone.iterate (fun _ _ h => S.Ψ_mono h) m) (Set.singleton_subset_iff.2 hy)
    have hN : N = m + (N - m) := by omega
    rw [hN]
    unfold ST at h2 ⊢
    rwa [Function.iterate_add_apply]
  apply h1
  rw [iterate_single_eq_tr, mem_tr, hS.infl_eq]
  show (⟨τ.type, τ.pos + β ^ m * y - β ^ m * y⟩ : Tile S.A) ∈ _
  rw [add_sub_cancel_right]
  exact hτ

/-- Every point of `Ref` is approximated by points of all large supertiles. -/
theorem eventually_approx {c : S.A} {u : ℝ} (hu : (⟨c, u⟩ : Tile S.A) ∈ S.Ref) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ N in atTop, ∃ v, (⟨c, v⟩ : Tile S.A) ∈ S.ST N S.seedA ∧
      ‖intl β u - intl β v‖ ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := exists_pos_bound hS
  have hr := rho_lt_one hS.pisot
  have hr0 : (0 : ℝ) ≤ rho β := rho_nonneg
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (B + 1) by positivity) hr
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hu
  obtain ⟨k, hk, hadd⟩ := exists_ST_subset_add (S := S)
  have hmul : ∀ j, S.ST m S.seedA ⊆ S.ST (m + j * k) S.seedA := by
    intro j
    induction j with
    | zero => simp only [zero_mul, add_zero]; exact subset_rfl
    | succ j ih =>
      have : m + (j + 1) * k = (m + j * k) + k := by ring
      rw [this]
      exact ih.trans (hadd _)
  set m' := m + M * k with hm'def
  have hm' : (⟨c, u⟩ : Tile S.A) ∈ S.ST m' S.seedA := hmul M hm
  have hMm' : M ≤ m' := by
    have : M ≤ M * k := Nat.le_mul_of_pos_right M hk
    omega
  obtain ⟨p, hcopy⟩ := exists_copy hS
  refine eventually_atTop.2 ⟨m' + p, fun N hN => ?_⟩
  obtain ⟨y, hyRef, hy⟩ := hcopy m' N hN
  refine ⟨u + β ^ m' * y, hy _ hm', ?_⟩
  have huZ : u ∈ ZB β := pos_mem_ZB_of_mem_Ref hS (τ := ⟨c, u⟩) hu
  have hyZ : y ∈ ZB β := pos_mem_ZB_of_mem_Ref hS (τ := ⟨S.seedA, y⟩) hyRef
  have hbyZ : β ^ m' * y ∈ ZB β := mul_mem (pow_mem beta_mem_ZB _) hyZ
  rw [intl_add huZ hbyZ, sub_add_cancel_left, norm_neg]
  calc ‖intl β (β ^ m' * y)‖ ≤ rho β ^ m' * ‖intl β y‖ := norm_intl_pow_mul_le hyZ m'
    _ ≤ rho β ^ M * B := mul_le_mul (pow_le_pow_of_le_one hr0 hr.le hMm')
        (hB ⟨S.seedA, y⟩ hyRef) (norm_nonneg _) (pow_nonneg hr0 _)
    _ ≤ ε := by
      have : rho β ^ M * (B + 1) < ε := (lt_div_iff₀ (by positivity)).1 hM
      nlinarith [pow_nonneg hr0 M]

/-- The internal coordinates of the seed-type positions of large supertiles are uniformly dense
in the seed window. -/
theorem eventually_dense_seed {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N in atTop, ∀ w ∈ S.win β S.seedA,
    ∃ v, (⟨S.seedA, v⟩ : Tile S.A) ∈ S.ST N S.seedA ∧ ‖w - intl β v‖ < ε := by
  obtain ⟨t, htK, htfin, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_win hS S.seedA) (half_pos hε)
  have hpt : ∀ z ∈ t, ∀ᶠ N in atTop, ∃ v, (⟨S.seedA, v⟩ : Tile S.A) ∈ S.ST N S.seedA ∧
      ‖z - intl β v‖ < ε / 2 := by
    intro z hz
    obtain ⟨_, ⟨u, hu, rfl⟩, hzu⟩ := Metric.mem_closure_iff.1 (htK hz) (ε / 4) (by positivity)
    filter_upwards [eventually_approx hS (c := S.seedA) hu (ε := ε / 4) (by positivity)]
      with N hN
    obtain ⟨v, hv, huv⟩ := hN
    refine ⟨v, hv, ?_⟩
    rw [dist_eq_norm] at hzu
    calc ‖z - intl β v‖ = ‖(z - intl β u) + (intl β u - intl β v)‖ := by congr 1; abel
      _ ≤ ‖z - intl β u‖ + ‖intl β u - intl β v‖ := norm_add_le _ _
      _ < ε / 2 := by linarith
  filter_upwards [(eventually_all_finite htfin).2 hpt] with N hN
  intro w hw
  obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.1 (hcover hw)
  obtain ⟨v, hv, hzv⟩ := hN z hz
  refine ⟨v, hv, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hwz
  calc ‖w - intl β v‖ = ‖(w - z) + (z - intl β v)‖ := by congr 1; abel
    _ ≤ ‖w - z‖ + ‖z - intl β v‖ := norm_add_le _ _
    _ < ε := by linarith

/-- Tightness: the internal coordinates of the type-`c` tiles of a tiling of `Ω` are dense in the
window. -/
theorem closure_addr {X : Set (Tile S.A)} (hX : X ∈ S.Ω) {x : ℝ} {ω : Intl β}
    (h : S.IsAddr β X x ω) (c : S.A) :
    closure ((fun u => intl β (u - x) - ω) '' {u | (⟨c, u⟩ : Tile S.A) ∈ X}) = S.win β c := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_win c)
    rintro _ ⟨u, hu, rfl⟩
    exact (h _ hu).2
  choose t ht using fun N => exists_supertile_occurrence hS.prim hX N S.seedA
  have hmemX : ∀ N c v, (⟨c, v⟩ : Tile S.A) ∈ S.ST N S.seedA →
      (⟨c, v + t N⟩ : Tile S.A) ∈ X := by
    intro N c v hv
    apply ht N
    rw [mem_tr]
    show (⟨c, v + t N - t N⟩ : Tile S.A) ∈ _
    rw [add_sub_cancel_right]
    exact hv
  set δ : ℕ → Intl β := fun N => intl β (t N - x) - ω with hδdef
  have key : ∀ N c v, (⟨c, v⟩ : Tile S.A) ∈ S.ST N S.seedA →
      intl β (v + t N - x) - ω = intl β v + δ N ∧ intl β v + δ N ∈ S.win β c := by
    intro N c v hv
    obtain ⟨h1, h2⟩ := h _ (hmemX N c v hv)
    have h1' : v + t N - x ∈ ZB β := h1
    have h2' : intl β (v + t N - x) - ω ∈ S.win β c := h2
    have hvZ : v ∈ ZB β := pos_mem_ZB_of_mem_Ref hS (τ := ⟨c, v⟩) (ST_subset_Ref N hv)
    have htx : t N - x ∈ ZB β := by
      have : t N - x = (v + t N - x) - v := by ring
      rw [this]
      exact sub_mem h1' hvZ
    have heq : intl β (v + t N - x) - ω = intl β v + δ N := by
      have : v + t N - x = v + (t N - x) := by ring
      rw [this, intl_add hvZ htx]
      show _ = intl β v + (intl β (t N - x) - ω)
      abel
    exact ⟨heq, heq ▸ h2'⟩
  have hδ : ∀ ε > 0, ∀ᶠ N in atTop, ‖δ N‖ ≤ ε := by
    intro ε hε
    filter_upwards [eventually_dense_seed hS hε] with N hN
    apply norm_le_of_add_mem_thickening hS (isCompact_win hS S.seedA) ⟨0, zero_mem_win_seed⟩
    intro w hw
    obtain ⟨v, hv, hwv⟩ := hN w hw
    refine ⟨intl β v + δ N, (key N _ v hv).2, ?_⟩
    have : w + δ N - (intl β v + δ N) = w - intl β v := by abel
    rw [this]
    exact hwv.le
  intro w hw
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨u, hu, rfl⟩, hwu⟩ := Metric.mem_closure_iff.1 hw (ε / 4) (by positivity)
  obtain ⟨N, hN1, hN2⟩ := ((eventually_approx hS (c := c) hu (ε := ε / 4) (by positivity)).and
    (hδ (ε / 4) (by positivity))).exists
  obtain ⟨v, hv, huv⟩ := hN1
  refine ⟨intl β (v + t N - x) - ω, ⟨v + t N, hmemX N c v hv, rfl⟩, ?_⟩
  rw [(key N c v hv).1, dist_eq_norm]
  rw [dist_eq_norm] at hwu
  calc ‖w - (intl β v + δ N)‖ = ‖(w - intl β u) + (intl β u - intl β v) - δ N‖ := by
        congr 1; abel
    _ ≤ ‖(w - intl β u) + (intl β u - intl β v)‖ + ‖δ N‖ := norm_sub_le _ _
    _ ≤ ‖w - intl β u‖ + ‖intl β u - intl β v‖ + ‖δ N‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

/-- Uniqueness of addresses up to the change of base point. -/
theorem isAddr_unique {X : Set (Tile S.A)} (hX : X ∈ S.Ω) {x x' : ℝ} {ω ω' : Intl β}
    (h : S.IsAddr β X x ω) (h' : S.IsAddr β X x' ω') :
    x' - x ∈ ZB β ∧ ω' = ω - intl β (x' - x) := by
  obtain ⟨τ, ⟨hτ, -, -⟩, -⟩ := hX.1 0
  have hxx : x' - x ∈ ZB β := by
    have : x' - x = (τ.pos - x) - (τ.pos - x') := by ring
    rw [this]
    exact sub_mem (h τ hτ).1 (h' τ hτ).1
  refine ⟨hxx, ?_⟩
  set δ := ω - intl β (x' - x) - ω' with hδ
  have hK := closure_addr hS hX h S.seedA
  have hK' := closure_addr hS hX h' S.seedA
  have hshift : ∀ k ∈ S.win β S.seedA, k + δ ∈ S.win β S.seedA := by
    intro k hk
    rw [← hK] at hk
    rw [← hK']
    refine map_mem_closure (f := fun z => z + δ) (by fun_prop) hk ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    have hu1 : u - x ∈ ZB β := (h _ hu).1
    have : u - x' = (u - x) - (x' - x) := by ring
    show intl β (u - x') - ω' = intl β (u - x) - ω + δ
    rw [this, intl_sub hu1 hxx, hδ]
    abel
  have := norm_le_of_add_mem_thickening hS (isCompact_win hS S.seedA) ⟨0, zero_mem_win_seed⟩
    (δ := δ) (ε := 0) (fun k hk => ⟨k + δ, hshift k hk, by simp⟩)
  have hδ0 : δ = 0 := norm_le_zero_iff.1 this
  rw [hδ] at hδ0
  exact (sub_eq_zero.1 hδ0).symm

/-- A tiling fixed by a power of `Ψ` with a tile at a position in `ℤ[β]` has address `(0, 0)`. -/
theorem isAddr_of_fixed {X : Set (Tile S.A)} (hX : X ∈ S.Ω) {k : ℕ} (hk : 0 < k)
    (hfix : (S.Ψ^[k]) X = X) (hpos : ∃ τ ∈ X, τ.pos ∈ ZB β) : S.IsAddr β X 0 0 := by
  obtain ⟨x, ω, h⟩ := exists_isAddr hS hX
  obtain ⟨τ, hτ, hτZ⟩ := hpos
  have hx : x ∈ ZB β := by
    have : x = τ.pos - (τ.pos - x) := by ring
    rw [this]
    exact sub_mem hτZ (h τ hτ).1
  have h0 := isAddr_rebase' h (neg_mem hx)
  rw [add_neg_cancel] at h0
  have h1 := isAddr_Ψ_iterate hS h0 k
  rw [hfix, mul_zero] at h1
  obtain ⟨-, h2⟩ := isAddr_unique hS hX h0 h1
  rw [sub_self, intl_zero, sub_zero] at h2
  have := eq_zero_of_phiB_pow_mul hS hk h2
  rw [this] at h0
  exact h0

theorem sameAddr_trans {X Y Z : Set (Tile S.A)} (hY : Y ∈ S.Ω) (h : S.SameAddr β X Y)
    (h' : S.SameAddr β Y Z) : S.SameAddr β X Z := by
  obtain ⟨x, ω, hX, hY1⟩ := h
  obtain ⟨x', ω', hY2, hZ⟩ := h'
  obtain ⟨hxx, hω⟩ := isAddr_unique hS hY hY1 hY2
  have := isAddr_rebase' hX hxx
  rw [add_sub_cancel, ← hω] at this
  exact ⟨x', ω', this, hZ⟩

theorem sameAddr_Ψ {X Y : Set (Tile S.A)} (h : S.SameAddr β X Y) :
    S.SameAddr β (S.Ψ X) (S.Ψ Y) := by
  obtain ⟨x, ω, h1, h2⟩ := h
  exact ⟨β * x, phiB β * ω, isAddr_Ψ hS h1, isAddr_Ψ hS h2⟩

/-- Bounded addresses with base point `0` leave finitely many windows (Meyer property). -/
theorem finite_windows (C R : ℝ) :
    {W : Set (Tile S.A) | ∃ (X : Set (Tile S.A)) (ω : Intl β),
      S.IsAddr β X 0 ω ∧ ‖ω‖ ≤ C ∧ W = S.window R X}.Finite := by
  obtain ⟨Cw, -, hCw⟩ := exists_win_bound hS
  set L := ∑ a, S.len a
  have hlen : ∀ a, S.len a ≤ L := fun a =>
    Finset.single_le_sum (f := S.len) (fun b _ => (S.len_pos b).le) (Finset.mem_univ a)
  have hF := finite_ZB (β := β) (|R| + L) (C + Cw)
  set T : Set (Tile S.A) := (fun q : S.A × ℝ => (⟨q.1, q.2⟩ : Tile S.A)) ''
    (Set.univ ×ˢ {x | x ∈ ZB β ∧ |x| ≤ |R| + L ∧ ‖intl β x‖ ≤ C + Cw}) with hTdef
  have hT : T.Finite := (Set.finite_univ.prod hF).image _
  refine hT.finite_subsets.subset ?_
  rintro W ⟨X, ω, hX, hω, rfl⟩ τ ⟨hτX, h1, h2⟩
  obtain ⟨hz, hw⟩ := hX τ hτX
  rw [sub_zero] at hz hw
  refine ⟨(τ.type, τ.pos), ⟨Set.mem_univ _, hz, ?_, ?_⟩, rfl⟩
  · show |τ.pos| ≤ |R| + L
    unfold right at h2
    rw [abs_le]
    constructor <;> linarith [hlen τ.type, S.len_pos τ.type, le_abs_self R, neg_abs_le R]
  · show ‖intl β τ.pos‖ ≤ C + Cw
    have := hCw _ _ hw
    calc ‖intl β τ.pos‖ = ‖(intl β τ.pos - ω) + ω‖ := by rw [sub_add_cancel]
      _ ≤ ‖intl β τ.pos - ω‖ + ‖ω‖ := norm_add_le _ _
      _ ≤ C + Cw := by linarith

/-- Offsets between tiles of two sets of tiles with addresses at a common base point. -/
theorem exists_offset_bound : ∃ C : ℝ, ∀ (X Y : Set (Tile S.A)) (x : ℝ) (ω ω' : Intl β)
    (τ σ : Tile S.A), S.IsAddr β X x ω → S.IsAddr β Y x ω' → τ ∈ X → σ ∈ Y →
      τ.pos - σ.pos ∈ ZB β ∧ ‖intl β (τ.pos - σ.pos)‖ ≤ ‖ω - ω'‖ + C := by
  obtain ⟨Cw, -, hCw⟩ := exists_win_bound hS
  refine ⟨2 * Cw, fun X Y x ω ω' τ σ hX hY hτ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := hX τ hτ
  obtain ⟨h3, h4⟩ := hY σ hσ
  have heq : τ.pos - σ.pos = (τ.pos - x) - (σ.pos - x) := by ring
  refine ⟨by rw [heq]; exact sub_mem h1 h3, ?_⟩
  rw [heq, intl_sub h1 h3]
  have e1 := hCw _ _ h2
  have e2 := hCw _ _ h4
  calc ‖intl β (τ.pos - x) - intl β (σ.pos - x)‖
        = ‖(intl β (τ.pos - x) - ω) - (intl β (σ.pos - x) - ω') + (ω - ω')‖ := by
          congr 1; abel
    _ ≤ ‖(intl β (τ.pos - x) - ω) - (intl β (σ.pos - x) - ω')‖ + ‖ω - ω'‖ := norm_add_le _ _
    _ ≤ (‖intl β (τ.pos - x) - ω‖ + ‖intl β (σ.pos - x) - ω'‖) + ‖ω - ω'‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ ‖ω - ω'‖ + 2 * Cw := by linarith

end Pisot

theorem isAddr_subset {X Y : Set (Tile S.A)} (hXY : Y ⊆ X) {x : ℝ} {ω : Intl β}
    (h : S.IsAddr β X x ω) : S.IsAddr β Y x ω := by
  exact fun τ hτ => h τ (hXY hτ)

theorem isAddr_rebase {X : Set (Tile S.A)} {x : ℝ} {ω : Intl β} (h : S.IsAddr β X x ω)
    {v : ℝ} (hv : v ∈ ZB β) : S.IsAddr β X (x + v) (ω - intl β v) := by
  exact isAddr_rebase' h hv

theorem isAddr_shift {X : Set (Tile S.A)} {x : ℝ} {ω : Intl β} (h : S.IsAddr β X x ω)
    (t : ℝ) : S.IsAddr β (S.shift t X) (x - t) ω := by
  intro σ hσ
  have heq : σ.pos - (x - t) = (σ.pos + t) - x := by ring
  rw [heq]
  exact h _ hσ

theorem isAddr_limit {Xs : ℕ → Set (Tile S.A)} {Y : Set (Tile S.A)} (hconv : S.ConvTo Xs Y)
    {x : ℝ} {ωs : ℕ → Intl β} {ω : Intl β} (h : ∀ n, S.IsAddr β (Xs n) x (ωs n))
    (hω : Tendsto ωs atTop (𝓝 ω)) : S.IsAddr β Y x ω := by
  intro τ hτ
  obtain ⟨N, hN⟩ := (mem_of_convTo hconv τ).1 hτ
  refine ⟨(h N τ (hN N le_rfl)).1, ?_⟩
  refine (isClosed_win τ.type).mem_of_tendsto (tendsto_const_nhds.sub hω) ?_
  exact eventually_atTop.2 ⟨N, fun n hn => (h n τ (hN n hn)).2⟩

theorem sameAddr_symm {X Y : Set (Tile S.A)} (h : S.SameAddr β X Y) : S.SameAddr β Y X := by
  obtain ⟨x, ω, h1, h2⟩ := h
  exact ⟨x, ω, h2, h1⟩

theorem sameAddr_shift {X Y : Set (Tile S.A)} (h : S.SameAddr β X Y) (t : ℝ) :
    S.SameAddr β (S.shift t X) (S.shift t Y) := by
  obtain ⟨x, ω, h1, h2⟩ := h
  exact ⟨x - t, ω, isAddr_shift h1 t, isAddr_shift h2 t⟩

end TSubst

end

end GelfondSarnak.Barge
