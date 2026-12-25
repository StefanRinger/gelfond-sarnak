import GelfondSarnak.Barge.Tiling
import GelfondSarnak.Barge.Diagonal

/-!
# Local convergence of tilings

Tilings converge when every window `(-R, R)` is eventually constant (`ConvTo`); no small
translations are allowed; translations are always carried explicitly by `shift`. The tile
substitution and translations are continuous for this convergence (`convTo_Ψ`, `convTo_shift`),
windows of `Ψ X` only depend on windows of `X` (`window_Ψ`), and a sequence of tilings of `Ω`
with finitely many windows at each radius has a convergent subsequence with limit in `Ω`
(`exists_convTo`). This replaces the compactness of the tiling space in Barge's papers.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

noncomputable section

namespace TSubst

variable (S : TSubst)

/-- Local convergence: every window is eventually equal to the window of the limit. -/
def ConvTo (X : ℕ → Set (Tile S.A)) (Y : Set (Tile S.A)) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → S.window R (X n) = S.window R Y

variable {S}

theorem mem_window {R : ℝ} {X : Set (Tile S.A)} {τ : Tile S.A} :
    τ ∈ S.window R X ↔ τ ∈ X ∧ τ.pos < R ∧ -R < S.right τ :=
  Iff.rfl

/-- A tile meets the window of radius `|pos| + 1`. -/
theorem mem_window_abs_add_one {X : Set (Tile S.A)} {τ : Tile S.A} :
    τ ∈ S.window (|τ.pos| + 1) X ↔ τ ∈ X := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · linarith [le_abs_self τ.pos]
  · have := S.len_pos τ.type
    simp only [right]
    linarith [neg_abs_le τ.pos]

theorem window_subset (R : ℝ) (X : Set (Tile S.A)) : S.window R X ⊆ X := by
  intro τ h
  exact h.1

theorem window_window {R R' : ℝ} (h : R ≤ R') (X : Set (Tile S.A)) :
    S.window R (S.window R' X) = S.window R X := by
  ext τ
  simp only [mem_window]
  constructor
  · rintro ⟨⟨hτ, -, -⟩, h1, h2⟩
    exact ⟨hτ, h1, h2⟩
  · rintro ⟨hτ, h1, h2⟩
    exact ⟨⟨hτ, by linarith, by linarith⟩, h1, h2⟩

theorem window_mono {R R' : ℝ} (h : R ≤ R') (X : Set (Tile S.A)) :
    S.window R X ⊆ S.window R' X := by
  rintro τ ⟨hτ, h1, h2⟩
  exact ⟨hτ, by linarith, by linarith⟩

/-- `window_Ψ` for nonnegative radii. -/
theorem window_Ψ_of_nonneg {R : ℝ} (hR : 0 ≤ R) (X : Set (Tile S.A)) :
    S.window R (S.Ψ X) = S.window R (S.Ψ (S.window R X)) := by
  ext σ
  simp only [mem_window, mem_Ψ]
  constructor
  · rintro ⟨⟨τ, hτ, hστ⟩, h1, h2⟩
    obtain ⟨b1, b2⟩ := S.subTile_bounds hστ
    have hl := S.one_lt_infl
    refine ⟨⟨τ, ⟨hτ, ?_, ?_⟩, hστ⟩, h1, h2⟩
    · by_contra! hc
      nlinarith
    · by_contra! hc
      nlinarith
  · rintro ⟨⟨τ, hτ, hστ⟩, h1, h2⟩
    exact ⟨⟨τ, hτ.1, hστ⟩, h1, h2⟩

theorem window_Ψ {R : ℝ} (hR : 0 ≤ R) (X : Set (Tile S.A)) :
    S.window R (S.Ψ X) = S.window R (S.Ψ (S.window R X)) :=
  window_Ψ_of_nonneg hR X

theorem window_shift (R t : ℝ) (X : Set (Tile S.A)) :
    S.window R (S.shift t X) = S.window R (S.shift t (S.window (R + |t|) X)) := by
  ext σ
  simp only [mem_window, mem_shift]
  constructor
  · rintro ⟨hσ, h1, h2⟩
    refine ⟨⟨hσ, ?_, ?_⟩, h1, h2⟩
    · linarith [le_abs_self t]
    · simp only [right] at h2 ⊢
      linarith [neg_abs_le t]
  · rintro ⟨⟨hσ, -, -⟩, h1, h2⟩
    exact ⟨hσ, h1, h2⟩

theorem convTo_subseq {X : ℕ → Set (Tile S.A)} {Y : Set (Tile S.A)} (h : S.ConvTo X Y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : S.ConvTo (X ∘ φ) Y := by
  intro R
  obtain ⟨N, hN⟩ := h R
  exact ⟨N, fun n hn => hN (φ n) (le_trans hn (hφ.id_le n))⟩

theorem convTo_const (Y : Set (Tile S.A)) : S.ConvTo (fun _ => Y) Y := by
  intro R
  exact ⟨0, fun _ _ => rfl⟩

theorem convTo_unique {X : ℕ → Set (Tile S.A)} {Y Y' : Set (Tile S.A)} (h : S.ConvTo X Y)
    (h' : S.ConvTo X Y') : Y = Y' := by
  ext τ
  obtain ⟨N, hN⟩ := h (|τ.pos| + 1)
  obtain ⟨N', hN'⟩ := h' (|τ.pos| + 1)
  rw [← mem_window_abs_add_one (X := Y), ← mem_window_abs_add_one (X := Y'),
    ← hN (max N N') (le_max_left _ _), ← hN' (max N N') (le_max_right _ _)]

theorem convTo_Ψ {X : ℕ → Set (Tile S.A)} {Y : Set (Tile S.A)} (h : S.ConvTo X Y) :
    S.ConvTo (fun n => S.Ψ (X n)) (S.Ψ Y) := by
  intro R
  obtain ⟨N, hN⟩ := h |R|
  refine ⟨N, fun n hn => ?_⟩
  rw [← window_window (le_abs_self R) (S.Ψ (X n)), ← window_window (le_abs_self R) (S.Ψ Y),
    window_Ψ_of_nonneg (abs_nonneg R) (X n), window_Ψ_of_nonneg (abs_nonneg R) Y, hN n hn]

theorem convTo_Ψ_iterate {X : ℕ → Set (Tile S.A)} {Y : Set (Tile S.A)} (h : S.ConvTo X Y)
    (m : ℕ) : S.ConvTo (fun n => (S.Ψ^[m]) (X n)) ((S.Ψ^[m]) Y) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact convTo_Ψ ih

theorem convTo_shift {X : ℕ → Set (Tile S.A)} {Y : Set (Tile S.A)} (h : S.ConvTo X Y)
    (t : ℝ) : S.ConvTo (fun n => S.shift t (X n)) (S.shift t Y) := by
  intro R
  obtain ⟨N, hN⟩ := h (R + |t|)
  refine ⟨N, fun n hn => ?_⟩
  rw [window_shift R t (X n), window_shift R t Y, hN n hn]

/-- A tile lies in the limit iff it eventually lies in the sequence. -/
theorem mem_of_convTo {X : ℕ → Set (Tile S.A)} {Y : Set (Tile S.A)} (h : S.ConvTo X Y)
    (τ : Tile S.A) : τ ∈ Y ↔ ∃ N, ∀ n, N ≤ n → τ ∈ X n := by
  obtain ⟨N, hN⟩ := h (|τ.pos| + 1)
  constructor
  · intro hτ
    refine ⟨N, fun n hn => ?_⟩
    rw [← mem_window_abs_add_one, hN n hn, mem_window_abs_add_one]
    exact hτ
  · rintro ⟨N', hN'⟩
    have h1 := hN' (max N N') (le_max_right _ _)
    rw [← mem_window_abs_add_one, hN (max N N') (le_max_left _ _), mem_window_abs_add_one] at h1
    exact h1

/-- A local limit of tilings of `Ω` lies in `Ω`. -/
theorem mem_Ω_of_convTo {X : ℕ → Set (Tile S.A)} {Y : Set (Tile S.A)} (h : S.ConvTo X Y)
    (hX : ∀ n, X n ∈ S.Ω) : Y ∈ S.Ω := by
  refine ⟨fun x => ?_, fun R => ?_⟩
  · obtain ⟨N, hN⟩ := h (|x| + 1)
    have hw := hN N le_rfl
    obtain ⟨τ, ⟨hτX, hτ1, hτ2⟩, huniq⟩ := (hX N).1 x
    have hx1 := le_abs_self x
    have hx2 := neg_abs_le x
    refine ⟨τ, ⟨?_, hτ1, hτ2⟩, ?_⟩
    · have hτw : τ ∈ S.window (|x| + 1) (X N) := ⟨hτX, by linarith, by linarith⟩
      rw [hw] at hτw
      exact hτw.1
    · rintro σ ⟨hσY, hσ1, hσ2⟩
      have hσw : σ ∈ S.window (|x| + 1) Y := ⟨hσY, by linarith, by linarith⟩
      rw [← hw] at hσw
      exact huniq σ ⟨hσw.1, hσ1, hσ2⟩
  · obtain ⟨N, hN⟩ := h R
    rw [← hN N le_rfl]
    exact (hX N).2 R

/-- Compactness: a sequence in `Ω` with finitely many windows at each radius has a subsequence
converging to a tiling of `Ω`. -/
theorem exists_convTo (X : ℕ → Set (Tile S.A)) (hX : ∀ n, X n ∈ S.Ω)
    (hfin : ∀ R : ℝ, (Set.range fun n => S.window R (X n)).Finite) :
    ∃ (φ : ℕ → ℕ) (Y : Set (Tile S.A)), StrictMono φ ∧ Y ∈ S.Ω ∧ S.ConvTo (X ∘ φ) Y := by
  obtain ⟨φ, hφ, hconst⟩ := exists_subseq_eventually_const
    (fun n (k : ℕ) => S.window (k : ℝ) (X n)) (fun k => hfin k)
  choose N hN using hconst
  -- the limit: the union of the eventual windows at natural radii
  let Y : Set (Tile S.A) := {τ | ∃ k : ℕ, τ ∈ S.window (k : ℝ) (X (φ (N k)))}
  have key : ∀ (k : ℕ) (m : ℕ), N k ≤ m → S.window (k : ℝ) (X (φ m)) = S.window (k : ℝ) Y := by
    intro k m hm
    rw [hN k m hm]
    ext τ
    constructor
    · intro hτ
      exact ⟨⟨k, hτ⟩, hτ.2⟩
    · rintro ⟨⟨j, hj⟩, hτ⟩
      have h1 : τ ∈ S.window (j : ℝ) (X (φ (max (N j) (N k)))) := by
        rw [hN j _ (le_max_left _ _)]
        exact hj
      have h2 : τ ∈ S.window (k : ℝ) (X (φ (max (N j) (N k)))) := ⟨h1.1, hτ⟩
      rwa [hN k _ (le_max_right _ _)] at h2
  have hconv : S.ConvTo (X ∘ φ) Y := by
    intro R
    obtain ⟨k, hk⟩ := exists_nat_ge R
    refine ⟨N k, fun m hm => ?_⟩
    show S.window R (X (φ m)) = S.window R Y
    rw [← window_window hk (X (φ m)), key k m hm, window_window hk]
  exact ⟨φ, Y, hφ, mem_Ω_of_convTo hconv (fun n => hX (φ n)), hconv⟩

end TSubst

end

end GelfondSarnak.Barge
