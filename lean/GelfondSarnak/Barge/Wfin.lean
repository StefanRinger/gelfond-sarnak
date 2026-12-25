import GelfondSarnak.Barge.Rank
import GelfondSarnak.Barge.BargeSubst

/-!
# From coincidences of `T_*` to weak finiteness

`T_*` (`Tstar`) is a `Ψ^k`-fixed tiling of Barge's `β`-substitution whose right half is the half
tiling `T0` of the `β`-integers. A coincidence of `T_*` and its translate by `v` at a point `s > 0`
gives two `β`-integer block starts at distance `β^n v` (`exists_legal_of_mem_U`), whence the weak
finiteness property at `β` follows from coincidences arbitrarily close to `0⁺` (`weakAt_of_U`).

Two sources of such coincidences:
* rank one (`weakAt_of_rank1`): limits of `Ψ^{jk}(T_* − v)` have the address of `T_*`;
* the hypothesis `Star` of arXiv:1403.7826 (a tile densely coincides with small
  translates of itself, `weakAt_of_star`): the main tool of that paper with the periodic
  tiling `Q̄`. Here the step that uses strong regional proximality is replaced by the
  return vectors `βʲ` of `T0`, which give `ℤ[β] ⊆` the good shifts of `Q̄`.

Integer `β` is treated directly (`weakAt_of_int`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot Filter Topology

noncomputable section

/-- The weak finiteness property at one `β`. -/
def WeakAt (β : ℝ) : Prop :=
  ∀ z ∈ ZInv β, 0 ≤ z → ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, FinExp β t ∧ 0 ≤ t ∧ t < ε ∧ FinExp β (z + t)

theorem weakFiniteness_of_weakAt (h : ∀ β : ℝ, IsPisot β → WeakAt β) : WeakFiniteness :=
  fun β hP => h β hP

/-- Elements of `ℤ[1/β]` become elements of `ℤ[β]` after multiplication by a large power of
`β`. -/
theorem pow_mul_mem_ZB_of_mem_ZInv {β : ℝ} {z : ℝ} (hz : z ∈ ZInv β) :
    ∃ n : ℕ, ∀ m, n ≤ m → β ^ m * z ∈ ZB β := by
  unfold ZInv at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, fun m hm => ?_⟩
    by_cases hβ : β = 0
    · subst hβ
      rw [zero_pow (by omega), zero_mul]
      exact zero_mem _
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hβ, mul_one]
      exact pow_mem beta_mem_ZB k
  | algebraMap r =>
    refine ⟨0, fun m _ => ?_⟩
    rw [eq_intCast]
    exact mul_mem (pow_mem beta_mem_ZB m) (intCast_mem_ZB r)
  | add x y _ _ hx hy =>
    obtain ⟨n1, h1⟩ := hx
    obtain ⟨n2, h2⟩ := hy
    refine ⟨max n1 n2, fun m hm => ?_⟩
    rw [mul_add]
    exact add_mem (h1 m (le_of_max_le_left hm)) (h2 m (le_of_max_le_right hm))
  | mul x y _ _ hx hy =>
    obtain ⟨n1, h1⟩ := hx
    obtain ⟨n2, h2⟩ := hy
    refine ⟨n1 + n2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = n1 + k := ⟨m - n1, by omega⟩
    have : β ^ (n1 + k) * (x * y) = (β ^ n1 * x) * (β ^ k * y) := by rw [pow_add]; ring
    rw [this]
    exact mul_mem (h1 n1 le_rfl) (h2 k (by omega))

theorem int_of_mem_ZB_int {β : ℝ} {n : ℤ} (hn : β = n) {x : ℝ} (hx : x ∈ ZB β) :
    ∃ k : ℤ, x = k := by
  refine ZB_induction (p := fun x => ∃ k : ℤ, x = k) ⟨n, hn⟩ (fun k => ⟨k, rfl⟩) ?_ ?_ hx
  · rintro x y - - ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by push_cast; ring⟩
  · rintro x y - - ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by push_cast; ring⟩

theorem hornerR_reverse (β : ℝ) (L : List ℕ) : hornerR β L.reverse = Nat.ofDigits β L := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    rw [List.reverse_cons, hornerR_append, ih]
    simp only [Nat.ofDigits]
    ring

theorem legalFrom_one_of_lt {β : ℝ} {b : ℕ} (hb : β = b) :
    ∀ w : List ℕ, (∀ d ∈ w, d < b) → LegalFrom β 1 w
  | [], _ => trivial
  | d :: w, h => by
    have hd := h d (List.mem_cons_self ..)
    have hd' : (d : ℝ) + 1 ≤ b := by exact_mod_cast hd
    have hc : capStep β 1 d = 1 := by
      unfold capStep
      rw [hb, mul_one]
      exact min_eq_left (by linarith)
    refine ⟨by rw [hb, mul_one]; linarith, ?_⟩
    rw [hc]
    exact legalFrom_one_of_lt hb w (fun d' hd'' => h d' (List.mem_cons_of_mem _ hd''))

/-- Integer `β`: every `z ∈ ℤ[1/β]_{≥0}` has a finite expansion. -/
theorem weakAt_of_int {β : ℝ} (hP : IsPisot β) (n : ℤ) (hn : β = n) : WeakAt β := by
  intro z hz hz0 ε hε
  refine ⟨0, finExp_zero β, le_rfl, hε, ?_⟩
  rw [add_zero]
  obtain ⟨e, he⟩ := pow_mul_mem_ZB_of_mem_ZInv hz
  obtain ⟨k, hk⟩ := int_of_mem_ZB_int hn (he e le_rfl)
  have hβ1 : 1 < β := hP.2.1
  have hβpos : 0 < β ^ e := pow_pos (by linarith) e
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := hk ▸ mul_nonneg hβpos.le hz0
    exact_mod_cast this
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ n := by rw [← hn]; linarith
    exact_mod_cast this
  have hb : β = ((n.toNat : ℕ) : ℝ) := by
    rw [hn]
    exact_mod_cast (Int.toNat_of_nonneg hn0).symm
  have hb2 : 1 < n.toNat := by
    have : (1 : ℝ) < ((n.toNat : ℕ) : ℝ) := hb ▸ hβ1
    exact_mod_cast this
  refine ⟨(Nat.digits n.toNat k.toNat).reverse, e, ?_, ?_⟩
  · exact legalFrom_one_of_lt hb _ (fun d hd => Nat.digits_lt_base hb2 (List.mem_reverse.mp hd))
  · have hh : hornerR β (Nat.digits n.toNat k.toNat).reverse = (k : ℝ) := by
      rw [hornerR_reverse, hb, ← Nat.coe_ofDigits, Nat.ofDigits_digits]
      exact_mod_cast Int.toNat_of_nonneg hk0
    rw [hh, eq_div_iff hβpos.ne', mul_comm, hk]

namespace TSubst

variable {S : TSubst}

/-- The hypothesis of Barge, arXiv:1403.7826: a tile densely coincides with arbitrarily
small translates of itself (on the overlap of the interiors). -/
def Star : Prop := ∃ a : S.A, ∃ xs : ℕ → ℝ, Tendsto xs atTop (𝓝 0) ∧ (∀ m, xs m ≠ 0) ∧
  ∀ m, ∀ X ∈ S.Ω, ∀ Y ∈ S.Ω, (⟨a, 0⟩ : Tile S.A) ∈ X → (⟨a, xs m⟩ : Tile S.A) ∈ Y →
    S.DCoinOn X Y (Set.Ioo (max 0 (xs m)) (min (S.len a) (S.len a + xs m)))

/-! ### Locality and periodization (general substitutions) -/

/-- In a tiling `X` containing a set `Z` that covers `[A, B)`, the tiles whose closed support
contains a point of `(A, B)` belong to `Z`. -/
theorem mem_of_cover {X Z : Set (Tile S.A)} (hX : S.IsTiling X) (hZX : Z ⊆ X) {A B : ℝ}
    (hcov : ∀ x, A ≤ x → x < B → ∃ ρ ∈ Z, ρ.pos ≤ x ∧ x < S.right ρ) {τ : Tile S.A}
    (hτ : τ ∈ X) {t : ℝ} (h1 : τ.pos ≤ t) (h2 : t ≤ S.right τ) (hA : A < t) (hB : t < B) :
    τ ∈ Z := by
  have hlt : τ.pos < S.right τ := by unfold right; linarith [S.len_pos τ.type]
  have hx1 : τ.pos ≤ max τ.pos ((A + t) / 2) := le_max_left _ _
  have hx2 : max τ.pos ((A + t) / 2) < S.right τ := max_lt hlt (by linarith)
  have hx3 : A ≤ max τ.pos ((A + t) / 2) := le_trans (by linarith) (le_max_right _ _)
  have hx4 : max τ.pos ((A + t) / 2) < B := max_lt (by linarith) (by linarith)
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := hcov _ hx3 hx4
  have := S.eq_of_mem_of_mem hX hτ (hZX hρ) _ ⟨hx1, hx2⟩ ⟨hρ1, hρ2⟩
  rw [this]
  exact hρ

theorem mem_iff_of_cover {X X' Z : Set (Tile S.A)} (hX : S.IsTiling X) (hX' : S.IsTiling X')
    (hZX : Z ⊆ X) (hZX' : Z ⊆ X') {A B : ℝ}
    (hcov : ∀ x, A ≤ x → x < B → ∃ ρ ∈ Z, ρ.pos ≤ x ∧ x < S.right ρ) {t : ℝ} (hA : A < t)
    (hB : t < B) : ∀ τ : Tile S.A, τ.pos ≤ t → t ≤ S.right τ → (τ ∈ X ↔ τ ∈ X') :=
  fun _ h1 h2 => ⟨fun h => hZX' (mem_of_cover hX hZX hcov h h1 h2 hA hB),
    fun h => hZX (mem_of_cover hX' hZX' hcov h h1 h2 hA hB)⟩

theorem cover_tr {Z : Set (Tile S.A)} {A B : ℝ}
    (hcov : ∀ x, A ≤ x → x < B → ∃ ρ ∈ Z, ρ.pos ≤ x ∧ x < S.right ρ) (w : ℝ) :
    ∀ x, A + w ≤ x → x < B + w → ∃ ρ ∈ S.tr w Z, ρ.pos ≤ x ∧ x < S.right ρ := by
  intro x h1 h2
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := hcov (x - w) (by linarith) (by linarith)
  refine ⟨⟨ρ.type, ρ.pos + w⟩, ?_, ?_, ?_⟩
  · rw [mem_tr]
    show (⟨ρ.type, ρ.pos + w - w⟩ : Tile S.A) ∈ Z
    rw [add_sub_cancel_right]
    exact hρ
  · show ρ.pos + w ≤ x
    linarith
  · show x < ρ.pos + w + S.len ρ.type
    unfold right at hρ2
    linarith

/-- Two tilings agree on a window if one window is contained in the other tiling. -/
theorem window_eq_of_subset {X X' : Set (Tile S.A)} (hX : S.IsTiling X) (hX' : S.IsTiling X')
    {R : ℝ} (hR : 0 < R) (h : S.window R X ⊆ X') : S.window R X' = S.window R X := by
  ext τ
  constructor
  · rintro ⟨hτ, h1, h2⟩
    have hlt : τ.pos < S.right τ := by unfold right; linarith [S.len_pos τ.type]
    have hm : -R < min (S.right τ) R := lt_min h2 (by linarith)
    have hmr : min (S.right τ) R ≤ S.right τ := min_le_left _ _
    have hmR : min (S.right τ) R ≤ R := min_le_right _ _
    have hx1 : τ.pos ≤ max τ.pos ((-R + min (S.right τ) R) / 2) := le_max_left _ _
    have hx2 : max τ.pos ((-R + min (S.right τ) R) / 2) < S.right τ := max_lt hlt (by linarith)
    have hx3 : -R < max τ.pos ((-R + min (S.right τ) R) / 2) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hx4 : max τ.pos ((-R + min (S.right τ) R) / 2) < R := max_lt h1 (by linarith)
    obtain ⟨σ, ⟨hσ, hσ1, hσ2⟩, -⟩ := hX (max τ.pos ((-R + min (S.right τ) R) / 2))
    have hσw : σ ∈ S.window R X := ⟨hσ, by linarith, by linarith⟩
    have := S.eq_of_mem_of_mem hX' hτ (h hσw) _ ⟨hx1, hx2⟩ ⟨hσ1, hσ2⟩
    rw [this]
    exact hσw
  · rintro ⟨hτ, h1, h2⟩
    exact ⟨h ⟨hτ, h1, h2⟩, h1, h2⟩

theorem mem_U_shift {w d s : ℝ} {X : Set (Tile S.A)} :
    s ∈ S.U w (S.shift d X) ↔ s + d ∈ S.U w X := by
  show S.CoinPt (S.shift d X) (S.shift w (S.shift d X)) s ↔ S.CoinPt X (S.shift w X) (s + d)
  rw [S.shift_shift, add_comm w d, ← S.shift_shift]
  exact coinPt_shift d s

theorem dense_U_shift {w : ℝ} {X : Set (Tile S.A)} (h : Dense (S.U w X)) (d : ℝ) :
    Dense (S.U w (S.shift d X)) := by
  have : S.U w (S.shift d X) = (fun s => s + d) ⁻¹' S.U w X := by
    ext s
    exact mem_U_shift
  rw [this]
  exact h.preimage (isOpenMap_add_right d)

/-- A set invariant under translation by `L` that is dense in an interval longer than `L` is
dense. -/
theorem dense_of_periodic {V : Set ℝ} {L : ℝ} (hL : 0 < L)
    (hper : ∀ (k : ℤ) (s : ℝ), s ∈ V → s - k * L ∈ V) {A L' : ℝ} (hL' : L < L')
    (hdense : ∀ t, A < t → t < A + L' → ∀ δ > 0, ∃ t' ∈ V, |t' - t| < δ) : Dense V := by
  rw [Metric.dense_iff]
  intro x r hr
  have hk1 : (A - x) / L < ((⌊(A - x) / L⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one _
  have hk2 : (((⌊(A - x) / L⌋ + 1 : ℤ)) : ℝ) ≤ (A - x) / L + 1 := by
    push_cast
    linarith [Int.floor_le ((A - x) / L)]
  set k : ℤ := ⌊(A - x) / L⌋ + 1
  have ht1 : A < x + k * L := by
    rw [div_lt_iff₀ hL] at hk1
    linarith
  have ht2 : x + k * L < A + L' := by
    have := mul_le_mul_of_nonneg_right hk2 hL.le
    rw [add_mul, div_mul_cancel₀ _ hL.ne'] at this
    linarith
  obtain ⟨t', ht', hdist⟩ := hdense _ ht1 ht2 r hr
  refine ⟨t' - k * L, ?_, hper k t' ht'⟩
  rw [Metric.mem_ball, Real.dist_eq, show t' - k * L - x = t' - (x + k * L) by ring]
  exact hdist

/-- The periodization of the tiles of `M` starting in `[p, p + L)`. -/
def perT (M : Set (Tile S.A)) (p L : ℝ) : Set (Tile S.A) :=
  {σ | ∃ k : ℤ, (⟨σ.type, σ.pos + k * L⟩ : Tile S.A) ∈ M ∧ p ≤ σ.pos + k * L ∧
    σ.pos + k * L < p + L}

/-- A period of `perT` together with the first tile of the next period. -/
def perZ (M : Set (Tile S.A)) (p L : ℝ) (b : S.A) : Set (Tile S.A) :=
  {τ | τ ∈ M ∧ p ≤ τ.pos ∧ τ.pos < p + L} ∪ {⟨b, p + L⟩}

theorem mem_perT {M : Set (Tile S.A)} {p L : ℝ} {σ : Tile S.A} :
    σ ∈ perT M p L ↔ ∃ k : ℤ, (⟨σ.type, σ.pos + k * L⟩ : Tile S.A) ∈ M ∧
      p ≤ σ.pos + k * L ∧ σ.pos + k * L < p + L := Iff.rfl

theorem shift_perT (M : Set (Tile S.A)) (p L : ℝ) (j : ℤ) :
    S.shift (j * L) (perT M p L) = perT M p L := by
  ext σ
  rw [mem_shift, mem_perT, mem_perT]
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    have e : σ.pos + ((k + j : ℤ) : ℝ) * L = σ.pos + j * L + k * L := by push_cast; ring
    exact ⟨k + j, by rw [e]; exact h1, by rw [e]; exact h2, by rw [e]; exact h3⟩
  · rintro ⟨k, h1, h2, h3⟩
    have e : σ.pos + j * L + ((k - j : ℤ) : ℝ) * L = σ.pos + k * L := by push_cast; ring
    exact ⟨k - j, by simp only []; rw [e]; exact h1, by simp only []; rw [e]; exact h2,
      by simp only []; rw [e]; exact h3⟩

theorem perZ_subset_M {M : Set (Tile S.A)} {p L : ℝ} {b : S.A}
    (hb2 : (⟨b, p + L⟩ : Tile S.A) ∈ M) : perZ M p L b ⊆ M := by
  rintro τ (⟨hτ, -, -⟩ | hτ)
  · exact hτ
  · rw [Set.mem_singleton_iff] at hτ
    rw [hτ]
    exact hb2

theorem perZ_subset_perT {M : Set (Tile S.A)} {p L : ℝ} {b : S.A}
    (hb1 : (⟨b, p⟩ : Tile S.A) ∈ M) (hL : 0 < L) : perZ M p L b ⊆ perT M p L := by
  rintro τ (⟨hτ, h1, h2⟩ | hτ)
  · refine ⟨0, ?_, ?_, ?_⟩ <;> simp only [Int.cast_zero, zero_mul, add_zero]
    · exact hτ
    · exact h1
    · exact h2
  · rw [Set.mem_singleton_iff] at hτ
    rw [hτ]
    refine ⟨-1, ?_, ?_, ?_⟩ <;> simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      add_neg_cancel_right]
    · exact hb1
    · exact le_rfl
    · linarith

section Periodize

variable {M : Set (Tile S.A)} {A E p L : ℝ} {b : S.A}
  (hM : ∀ x, A ≤ x → x < E → ∃! ρ, ρ ∈ M ∧ ρ.pos ≤ x ∧ x < S.right ρ)
  (hb1 : (⟨b, p⟩ : Tile S.A) ∈ M) (hb2 : (⟨b, p + L⟩ : Tile S.A) ∈ M) (hA : A ≤ p) (hL : 0 < L)
  (hE : p + L + S.len b ≤ E)
include hM

include hb1 hA in
theorem perT_pos_ge (hpE : p < E) {ρ : Tile S.A} (hρ : ρ ∈ M) {x : ℝ} (_h1 : ρ.pos ≤ x)
    (h2 : x < S.right ρ) (hpx : p ≤ x) : p ≤ ρ.pos := by
  by_contra hc
  have hc' := not_le.mp hc
  have hlb := S.len_pos b
  obtain ⟨σ, -, hσu⟩ := hM p hA hpE
  have e1 := hσu ρ ⟨hρ, hc'.le, by linarith⟩
  have e2 := hσu ⟨b, p⟩ ⟨hb1, le_rfl, by show p < p + S.len b; linarith⟩
  have : ρ = ⟨b, p⟩ := e1.trans e2.symm
  rw [this] at hc'
  exact lt_irrefl _ hc'

include hb2 hA hL hE in
theorem perT_right_le {ρ : Tile S.A} (hρ : ρ ∈ M) (h : ρ.pos < p + L) :
    S.right ρ ≤ p + L := by
  by_contra hc
  have hc' := not_le.mp hc
  have hlb := S.len_pos b
  obtain ⟨σ, -, hσu⟩ := hM (p + L) (by linarith) (by linarith)
  have e1 := hσu ρ ⟨hρ, h.le, hc'⟩
  have e2 := hσu ⟨b, p + L⟩ ⟨hb2, le_rfl, by show p + L < p + L + S.len b; linarith⟩
  have : ρ = ⟨b, p + L⟩ := e1.trans e2.symm
  rw [this] at h
  exact lt_irrefl _ h

include hb1 hb2 hA hL hE in
theorem isTiling_perT : S.IsTiling (perT M p L) := by
  have hlb := S.len_pos b
  intro x
  have hk1 : (⌊(x - p) / L⌋ : ℝ) * L ≤ x - p := by
    have := Int.floor_le ((x - p) / L)
    rwa [le_div_iff₀ hL] at this
  have hk2 : x - p < ((⌊(x - p) / L⌋ : ℝ) + 1) * L := by
    have := Int.lt_floor_add_one ((x - p) / L)
    rwa [div_lt_iff₀ hL] at this
  set k₀ : ℤ := ⌊(x - p) / L⌋ with hk₀
  obtain ⟨ρ, ⟨hρ, hρ1, hρ2⟩, hρu⟩ := hM (x - k₀ * L) (by linarith) (by linarith)
  have hpρ : p ≤ ρ.pos := perT_pos_ge hM hb1 hA (by linarith) hρ hρ1 hρ2 (by linarith)
  refine ⟨⟨ρ.type, ρ.pos + k₀ * L⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_perT]
    refine ⟨-k₀, ?_, ?_, ?_⟩ <;> simp only [Int.cast_neg, neg_mul, add_neg_cancel_right]
    · exact hρ
    · exact hpρ
    · linarith
  · show ρ.pos + k₀ * L ≤ x
    linarith
  · show x < ρ.pos + k₀ * L + S.len ρ.type
    unfold right at hρ2
    linarith
  · rintro σ ⟨hσ, hσ1, hσ2⟩
    rw [mem_perT] at hσ
    obtain ⟨k, h1, h2, h3⟩ := hσ
    have hr := perT_right_le hM hb2 hA hL hE h1 h3
    unfold right at hr hσ2
    simp only at hr
    have hfl : k₀ = -k := by
      rw [hk₀, Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_div_iff₀ hL]
        linarith
      · rw [div_lt_iff₀ hL]
        linarith
    have e2 := hρu ⟨σ.type, σ.pos + k * L⟩ ⟨h1,
      by show σ.pos + k * L ≤ x - k₀ * L; rw [hfl]; push_cast; linarith,
      by show x - k₀ * L < σ.pos + k * L + S.len σ.type; rw [hfl]; push_cast; linarith⟩
    rw [← e2]
    ext
    · rfl
    · show σ.pos = σ.pos + k * L + k₀ * L
      rw [hfl]
      push_cast
      ring

include hb1 hA hL hE in
theorem cover_perZ : ∀ x, p ≤ x → x < p + L + S.len b →
    ∃ ρ ∈ perZ M p L b, ρ.pos ≤ x ∧ x < S.right ρ := by
  have hlb := S.len_pos b
  intro x h1 h2
  by_cases hx : x < p + L
  · obtain ⟨ρ, ⟨hρ, hρ1, hρ2⟩, -⟩ := hM x (by linarith) (by linarith)
    exact ⟨ρ, Or.inl ⟨hρ, perT_pos_ge hM hb1 hA (by linarith) hρ hρ1 hρ2 h1, by linarith⟩,
      hρ1, hρ2⟩
  · exact ⟨⟨b, p + L⟩, Or.inr rfl, not_lt.mp hx, h2⟩

end Periodize

/-- The main tool of Barge, arXiv:1403.7826, the density step: the coincidences of `Star`,
pushed forward by `Ψⁿ`, give dense good shifts `−βⁿ x` of the periodization of a supertile.
-/
theorem dense_U_perT_of_star (hP : S.Primitive) {a : S.A} {x : ℝ}
    (hD : ∀ X ∈ S.Ω, ∀ Y ∈ S.Ω, (⟨a, 0⟩ : Tile S.A) ∈ X → (⟨a, x⟩ : Tile S.A) ∈ Y →
      S.DCoinOn X Y (Set.Ioo (max 0 x) (min (S.len a) (S.len a + x))))
    {X₀ : Set (Tile S.A)} (hX₀ : X₀ ∈ S.Ω) (n : ℕ) {b : S.A} {q L : ℝ}
    (hb1 : (⟨b, q⟩ : Tile S.A) ∈ S.ST n a) (hb2 : (⟨b, q + L⟩ : Tile S.A) ∈ S.ST n a)
    (hq : 0 ≤ q) (hL : 0 < L) (hE : q + L + S.len b ≤ S.infl ^ n * S.right ⟨a, 0⟩)
    (hw : |S.infl ^ n * x| < S.len b / 2) :
    Dense (S.U (-(S.infl ^ n * x)) (perT (S.ST n a) q L)) := by
  set M := S.ST n a with hMdef
  set F := S.infl ^ n with hFdef
  set w := F * x with hwdef
  have hF : 0 < F := pow_pos S.infl_pos n
  have hra : S.right (⟨a, 0⟩ : Tile S.A) = S.len a := zero_add _
  have hM : ∀ x', 0 ≤ x' → x' < F * S.right ⟨a, 0⟩ →
      ∃! ρ, ρ ∈ M ∧ ρ.pos ≤ x' ∧ x' < S.right ρ := fun x' h1 h2 =>
    S.existsUnique_iterate_single n ⟨a, 0⟩ x' ⟨by show F * 0 ≤ x'; rw [mul_zero]; exact h1, h2⟩
  have hlb := S.len_pos b
  have hwabs : |w| = F * |x| := by rw [hwdef, abs_mul, abs_of_pos hF]
  -- two tilings of `Ω` through `⟨a, 0⟩` and `⟨a, x⟩`
  obtain ⟨t₀, ht₀⟩ := exists_supertile_occurrence hP hX₀ 0 a
  have hat : (⟨a, t₀⟩ : Tile S.A) ∈ X₀ := ht₀ (by
    rw [mem_tr]
    show (⟨a, t₀ - t₀⟩ : Tile S.A) ∈ (S.Ψ^[0]) {⟨a, 0⟩}
    rw [sub_self]
    exact Set.mem_singleton _)
  have hXΩ : S.shift t₀ X₀ ∈ S.Ω := S.shift_mem_Ω _ hX₀
  have hYΩ : S.shift (t₀ - x) X₀ ∈ S.Ω := S.shift_mem_Ω _ hX₀
  have hX0 : (⟨a, 0⟩ : Tile S.A) ∈ S.shift t₀ X₀ := by
    show (⟨a, 0 + t₀⟩ : Tile S.A) ∈ X₀
    rw [zero_add]
    exact hat
  have hYx : (⟨a, x⟩ : Tile S.A) ∈ S.shift (t₀ - x) X₀ := by
    show (⟨a, x + (t₀ - x)⟩ : Tile S.A) ∈ X₀
    rw [add_sub_cancel]
    exact hat
  have hDXY := hD _ hXΩ _ hYΩ hX0 hYx
  have hMX : M ⊆ (S.Ψ^[n]) (S.shift t₀ X₀) :=
    Ψ_iterate_mono n (Set.singleton_subset_iff.mpr hX0)
  have hMY : S.tr w M ⊆ (S.Ψ^[n]) (S.shift (t₀ - x) X₀) := by
    rw [hwdef, hFdef, hMdef, ← iterate_single_eq_tr]
    exact Ψ_iterate_mono n (Set.singleton_subset_iff.mpr hYx)
  have hTX : S.IsTiling ((S.Ψ^[n]) (S.shift t₀ X₀)) := (S.Ψ_iterate_mem_Ω hXΩ n).1
  have hTY : S.IsTiling ((S.Ψ^[n]) (S.shift (t₀ - x) X₀)) := (S.Ψ_iterate_mem_Ω hYΩ n).1
  have hTQ : S.IsTiling (perT M q L) := isTiling_perT hM hb1 hb2 hq hL hE
  have hTQw : S.IsTiling (S.shift (-w) (perT M q L)) := S.isTiling_shift _ hTQ
  have hcov := cover_perZ hM hb1 hq hL hE
  have hZM := perZ_subset_M hb2
  have hZQ := perZ_subset_perT hb1 hL
  refine dense_of_periodic hL ?_ (A := q + |w|) (L' := L + S.len b - 2 * |w|) (by linarith) ?_
  · intro k s hs
    have := (mem_U_shift (w := -w) (d := (k : ℝ) * L) (s := s - k * L)
      (X := perT M q L)).mpr (by rw [sub_add_cancel]; exact hs)
    rwa [shift_perT] at this
  · intro t ht1 ht2 δ hδ
    have hJ'I : Set.Ioo ((q + |w|) / F) ((q + L + S.len b - |w|) / F) ⊆
        Set.Ioo (max 0 x) (min (S.len a) (S.len a + x)) := by
      rintro u ⟨hu1, hu2⟩
      rw [div_lt_iff₀ hF] at hu1
      rw [lt_div_iff₀ hF] at hu2
      rw [hra] at hE
      have hxu : |x| < u := by
        have : F * |x| < F * u := by nlinarith
        exact lt_of_mul_lt_mul_left this hF.le
      have hxu2 : u < S.len a - |x| := by
        have : F * u < F * (S.len a - |x|) := by nlinarith
        exact lt_of_mul_lt_mul_left this hF.le
      exact ⟨max_lt (lt_of_le_of_lt (abs_nonneg x) hxu) (lt_of_le_of_lt (le_abs_self x) hxu),
        lt_min (by linarith [abs_nonneg x]) (by linarith [neg_abs_le x])⟩
    have hD' := dCoinOn_mono isOpen_Ioo hJ'I hDXY isOpen_Ioo
    have hs₀ : t / F ∈ Set.Ioo ((q + |w|) / F) ((q + L + S.len b - |w|) / F) :=
      ⟨(div_lt_div_iff_of_pos_right hF).mpr ht1, (div_lt_div_iff_of_pos_right hF).mpr
        (by linarith)⟩
    obtain ⟨s', ⟨hs'1, hs'2⟩, hs'd, hs'c⟩ := hD' (t / F) hs₀ (δ / F) (div_pos hδ hF)
    rw [div_lt_iff₀ hF] at hs'1
    rw [lt_div_iff₀ hF] at hs'2
    refine ⟨F * s', ?_, ?_⟩
    · have hc := (coinPt_Ψ_iterate n s').mpr hs'c
      show S.CoinPt (perT M q L) (S.shift (-w) (perT M q L)) (F * s')
      refine (coinPt_congr ?_ ?_).mp hc
      · exact mem_iff_of_cover hTX hTQ (hZM.trans hMX) hZQ hcov
          (by linarith [abs_nonneg w]) (by linarith [abs_nonneg w])
      · exact mem_iff_of_cover hTY hTQw ((tr_mono w hZM).trans hMY) (tr_mono w hZQ)
          (cover_tr hcov w) (by linarith [le_abs_self w]) (by linarith [neg_abs_le w])
    · have e : F * s' - t = F * (s' - t / F) := by field_simp
      rw [e, abs_mul, abs_of_pos hF]
      rw [lt_div_iff₀ hF] at hs'd
      linarith

/-- The main tool of Barge, arXiv:1403.7826: for every window of a tiling of `Ω` there is a
tiling containing it that has arbitrarily small dense good shifts (a periodization of a
large supertile). -/
theorem exists_periodic_approx (hP : S.Primitive) (hStar : S.Star) {X₀ : Set (Tile S.A)}
    (hX₀ : X₀ ∈ S.Ω) (R : ℝ) :
    ∃ Y : Set (Tile S.A), S.IsTiling Y ∧
      (∀ ε > 0, ∃ w : ℝ, w ≠ 0 ∧ |w| < ε ∧ Dense (S.U w Y)) ∧ S.window R X₀ ⊆ Y := by
  obtain ⟨a, xs, hxs, hxs0, hD⟩ := hStar
  obtain ⟨c, y, N, hwin⟩ := hX₀.2 R
  obtain ⟨pt, -, htr⟩ := tr_ST_subset_ST hP
  obtain ⟨pm, -, hmem⟩ := exists_mem_ST hP
  obtain ⟨Lm, -, hLmle⟩ := exists_len_le (S := S)
  have hi := S.one_lt_infl
  have hi0 := S.infl_pos
  have hla := S.len_pos a
  obtain ⟨m₂, hm₂⟩ := pow_unbounded_of_one_lt (Lm / S.len a) hi
  have hm₂' : Lm < S.infl ^ m₂ * S.len a := by rwa [div_lt_iff₀ hla] at hm₂
  obtain ⟨⟨ρ't, ρ'p⟩, hρ'mem, hρ'pos⟩ : ∃ ρ' ∈ S.ST m₂ a,
      S.infl ^ m₂ * (⟨a, 0⟩ : Tile S.A).pos < ρ'.pos := by
    refine ⟨_, last_mem_iterate m₂ (⟨a, 0⟩ : Tile S.A), ?_⟩
    show S.infl ^ m₂ * 0 < S.infl ^ m₂ * (0 + S.len a) - S.len (lastL^[m₂] a)
    rw [mul_zero, zero_add]
    linarith [hLmle (lastL^[m₂] a)]
  obtain ⟨⟨ρt, ρp⟩, hρmem, hρr⟩ := exists_pred_mem_iterate m₂ (⟨a, 0⟩ : Tile S.A) hρ'mem hρ'pos
  have hMsplit : S.ST (N + (pt + pm) + m₂) a = (S.Ψ^[N + (pt + pm)]) (S.ST m₂ a) :=
    Function.iterate_add_apply _ _ _ _
  have hρM : (S.Ψ^[N + (pt + pm)]) {(⟨ρt, ρp⟩ : Tile S.A)} ⊆ S.ST (N + (pt + pm) + m₂) a := by
    rw [hMsplit]
    exact Ψ_iterate_mono _ (Set.singleton_subset_iff.mpr hρmem)
  have hρ'M : (S.Ψ^[N + (pt + pm)]) {(⟨ρ't, ρ'p⟩ : Tile S.A)} ⊆
      S.ST (N + (pt + pm) + m₂) a := by
    rw [hMsplit]
    exact Ψ_iterate_mono _ (Set.singleton_subset_iff.mpr hρ'mem)
  obtain ⟨t, ht⟩ := htr N (pt + pm) (by omega) ρt c
  set n₁ := N + (pt + pm) with hn₁
  set q := S.infl ^ n₁ * ρp + t with hq
  have hcopy : S.tr q (S.ST N c) ⊆ (S.Ψ^[n₁]) {(⟨ρt, ρp⟩ : Tile S.A)} := by
    rw [iterate_single_eq_tr, hq, ← tr_tr]
    exact tr_mono _ ht
  set b := firstL^[N] c with hb
  have hbq : (⟨b, q⟩ : Tile S.A) ∈ S.tr q (S.ST N c) := by
    rw [mem_tr]
    have h := first_mem_iterate N (⟨c, 0⟩ : Tile S.A)
    show (⟨firstL^[N] c, q - q⟩ : Tile S.A) ∈ (S.Ψ^[N]) {⟨c, 0⟩}
    rw [sub_self]
    have e : S.infl ^ N * (⟨c, 0⟩ : Tile S.A).pos = 0 := mul_zero _
    rw [e] at h
    exact h
  have hcopyb : ∀ σ ∈ S.tr q (S.ST N c), q ≤ σ.pos ∧ S.right σ ≤ S.infl ^ n₁ * ρ'p := by
    intro σ hσ
    constructor
    · have h1 := (S.iterate_single_bounds N (⟨c, 0⟩ : Tile S.A) (mem_tr.mp hσ)).1
      have e : S.infl ^ N * (⟨c, 0⟩ : Tile S.A).pos = 0 := mul_zero _
      rw [e] at h1
      change 0 ≤ σ.pos - q at h1
      linarith
    · have h2 := (S.iterate_single_bounds n₁ _ (hcopy hσ)).2
      rw [hρr] at h2
      exact h2
  obtain ⟨y', hy'⟩ := hmem n₁ (by omega) ρ't b
  have hy'0 : 0 ≤ y' := by
    have h1 := (S.iterate_single_bounds n₁ (⟨ρ't, 0⟩ : Tile S.A) hy').1
    have e : S.infl ^ n₁ * (⟨ρ't, 0⟩ : Tile S.A).pos = 0 := mul_zero _
    rw [e] at h1
    exact h1
  have hp₂ : (⟨b, S.infl ^ n₁ * ρ'p + y'⟩ : Tile S.A) ∈
      (S.Ψ^[n₁]) {(⟨ρ't, ρ'p⟩ : Tile S.A)} := by
    rw [iterate_single_eq_tr, mem_tr]
    show (⟨b, S.infl ^ n₁ * ρ'p + y' - S.infl ^ n₁ * ρ'p⟩ : Tile S.A) ∈ S.ST n₁ ρ't
    rw [add_sub_cancel_left]
    exact hy'
  set L := S.infl ^ n₁ * ρ'p + y' - q with hL
  have hb2 : (⟨b, q + L⟩ : Tile S.A) ∈ S.ST (n₁ + m₂) a := by
    rw [hL, add_sub_cancel]
    exact hρ'M hp₂
  have hb1 : (⟨b, q⟩ : Tile S.A) ∈ S.ST (n₁ + m₂) a := hρM (hcopy hbq)
  have hlb := S.len_pos b
  have hq0 : 0 ≤ q := by
    have h1 := (S.iterate_single_bounds (n₁ + m₂) (⟨a, 0⟩ : Tile S.A) hb1).1
    have e : S.infl ^ (n₁ + m₂) * (⟨a, 0⟩ : Tile S.A).pos = 0 := mul_zero _
    rw [e] at h1
    exact h1
  have hL0 : 0 < L := by
    have h1 := (hcopyb _ hbq).2
    change q + S.len b ≤ _ at h1
    rw [hL]
    linarith
  have hE : q + L + S.len b ≤ S.infl ^ (n₁ + m₂) * S.right ⟨a, 0⟩ := by
    have h1 := (S.iterate_single_bounds (n₁ + m₂) (⟨a, 0⟩ : Tile S.A) (hρ'M hp₂)).2
    change S.infl ^ n₁ * ρ'p + y' + S.len b ≤ _ at h1
    rw [hL]
    linarith
  refine ⟨S.shift (q - S.infl ^ N * y) (perT (S.ST (n₁ + m₂) a) q L),
    S.isTiling_shift _ (isTiling_perT (fun x' h1 h2 => S.existsUnique_iterate_single (n₁ + m₂)
      ⟨a, 0⟩ x' ⟨by show S.infl ^ (n₁ + m₂) * 0 ≤ x'; rw [mul_zero]; exact h1, h2⟩)
      hb1 hb2 hq0 hL0 hE), ?_, ?_⟩
  · intro ε hε
    set F := S.infl ^ (n₁ + m₂)
    have hF : 0 < F := pow_pos hi0 _
    have hη : 0 < min ε (S.len b / 2) / F := div_pos (lt_min hε (by linarith)) hF
    obtain ⟨m, hm⟩ := (hxs.eventually (Metric.ball_mem_nhds 0 hη)).exists
    rw [Real.dist_eq, sub_zero, lt_div_iff₀ hF] at hm
    have hwabs : |F * xs m| = |xs m| * F := by rw [abs_mul, abs_of_pos hF, mul_comm]
    refine ⟨-(F * xs m), neg_ne_zero.mpr (mul_ne_zero hF.ne' (hxs0 m)), ?_, ?_⟩
    · rw [abs_neg, hwabs]
      exact lt_of_lt_of_le hm (min_le_left _ _)
    · apply dense_U_shift
      exact dense_U_perT_of_star hP (hD m) hX₀ (n₁ + m₂) hb1 hb2 hq0 hL0 hE
        (by rw [hwabs]; exact lt_of_lt_of_le hm (min_le_right _ _))
  · intro τ hτ
    have h1 := hwin hτ
    rw [iterate_single_eq_tr, mem_tr] at h1
    have h2 : (⟨τ.type, τ.pos + (q - S.infl ^ N * y)⟩ : Tile S.A) ∈ S.tr q (S.ST N c) := by
      rw [mem_tr]
      show (⟨τ.type, τ.pos + (q - S.infl ^ N * y) - q⟩ : Tile S.A) ∈ _
      rw [show τ.pos + (q - S.infl ^ N * y) - q = τ.pos - S.infl ^ N * y by ring]
      exact h1
    have hb' := hcopyb _ h2
    have hlt := S.len_pos τ.type
    show (⟨τ.type, τ.pos + (q - S.infl ^ N * y)⟩ : Tile S.A) ∈ perT _ q L
    rw [mem_perT]
    refine ⟨0, ?_, ?_, ?_⟩ <;> simp only [Int.cast_zero, zero_mul, add_zero]
    · exact hρM (hcopy h2)
    · exact hb'.1
    · have h3 := hb'.2
      change τ.pos + (q - S.infl ^ N * y) + S.len τ.type ≤ _ at h3
      rw [hL]
      linarith

/-- Transfer of density from tilings that contain arbitrarily large windows of `X`. -/
theorem dense_U_of_windows {X : Set (Tile S.A)} (hX : S.IsTiling X) {v R₀ : ℝ}
    (h : ∀ R : ℝ, R₀ < R → ∃ Y, S.IsTiling Y ∧ Dense (S.U v Y) ∧ S.window R X ⊆ Y) :
    Dense (S.U v X) := by
  rw [Metric.dense_iff]
  intro x r hr
  have hR1 : R₀ < max (R₀ + 1) (|x| + r + |v| + 1) :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR2 : |x| + r + |v| + 1 ≤ max (R₀ + 1) (|x| + r + |v| + 1) := le_max_right _ _
  set R := max (R₀ + 1) (|x| + r + |v| + 1)
  have hR0 : 0 < R := by linarith [abs_nonneg x, abs_nonneg v]
  obtain ⟨Y, hY, hd, hsub⟩ := h R hR1
  have hwin := window_eq_of_subset hX hY hR0 hsub
  obtain ⟨s, hs1, hs2⟩ := Metric.dense_iff.mp hd x r hr
  refine ⟨s, hs1, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hs1
  have hsR : |s| < R - |v| := by
    have := abs_sub_abs_le_abs_sub s x
    linarith
  have hR' : R - |v| ≤ R := by linarith [abs_nonneg v]
  have hXw : S.window (R - |v|) Y = S.window (R - |v|) X := by
    rw [← window_window hR' Y, hwin, window_window hR']
  have hYw : S.window (R - |v|) (S.shift v Y) = S.window (R - |v|) (S.shift v X) := by
    rw [window_shift (X := Y), window_shift (X := X), sub_add_cancel, hwin]
  exact (coinPt_iff_of_window hsR hXw hYw).mp hs2

theorem dense_U_intMul {X : Set (Tile S.A)} (hX : S.IsTiling X) {v : ℝ} (hv : Dense (S.U v X))
    (c : ℤ) : Dense (S.U (c * v) X) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero, zero_mul, U_zero]
    exact dense_univ
  · intro i ih
    have := dense_U_add hX ih hv
    rwa [show ((i : ℤ) : ℝ) * v + v = (((i : ℤ) + 1 : ℤ) : ℝ) * v by push_cast; ring] at this
  · intro i ih
    have := dense_U_add hX ih (dense_U_neg hv)
    rwa [show ((-(i : ℤ) : ℤ) : ℝ) * v + -v = ((-(i : ℤ) - 1 : ℤ) : ℝ) * v by push_cast; ring]
      at this

theorem dense_U_of_mem_ZB {β : ℝ} {X : Set (Tile S.A)} (hX : S.IsTiling X)
    (h : ∀ j : ℕ, Dense (S.U (β ^ j) X)) {v : ℝ} (hv : v ∈ ZB β) : Dense (S.U v X) := by
  have hv' : v ∈ (Polynomial.aeval β : Polynomial ℤ →ₐ[ℤ] ℝ).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact Subalgebra.mem_toSubring.mp hv
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).mp hv'
  clear hv hv'
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact dense_U_add hX hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, eq_intCast]
    exact dense_U_intMul hX (h n) c

end TSubst

variable {β : ℝ} [Fact (IsIntegral ℤ β)] (hP : IsPisot β)

theorem exists_tstar : ∃ (b : BT hP) (k : ℕ), 0 < k ∧ (bargeSubst hP).Legal2 b (b0 hP) ∧
    (⟨b, -(bargeSubst hP).len b⟩ : Tile (BT hP)) ∈
      ((bargeSubst hP).Ψ^[k]) {⟨b, -(bargeSubst hP).len b⟩} := by
  obtain ⟨b₀, hb₀⟩ := legal2_pred_b0 hP
  have ha : (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ ((bargeSubst hP).Ψ^[1]) {⟨b0 hP, 0⟩} := by
    rw [Function.iterate_one]
    exact start_mem_Ψ hP
  obtain ⟨b, k, hk, -, hl, hm⟩ := TSubst.exists_fixedTiling (S := bargeSubst hP) one_pos ha hb₀
  exact ⟨b, k, hk, hl, hm⟩

/-- The left letter of the seed of `T_*`. -/
def tsB : BT hP := (exists_tstar hP).choose

/-- The fixing period of `T_*`. -/
def tsK : ℕ := (exists_tstar hP).choose_spec.choose

/-- `T_*`. -/
def Tstar : Set (Tile (BT hP)) := (bargeSubst hP).fixedTiling (tsB hP) (b0 hP) (tsK hP)

theorem tsK_pos : 0 < tsK hP := (exists_tstar hP).choose_spec.choose_spec.1

theorem tsB_legal : (bargeSubst hP).Legal2 (tsB hP) (b0 hP) :=
  (exists_tstar hP).choose_spec.choose_spec.2.1

theorem tsB_mem : (⟨tsB hP, -(bargeSubst hP).len (tsB hP)⟩ : Tile (BT hP)) ∈
    ((bargeSubst hP).Ψ^[tsK hP]) {⟨tsB hP, -(bargeSubst hP).len (tsB hP)⟩} :=
  (exists_tstar hP).choose_spec.choose_spec.2.2

theorem b0_mem_iterate_tsK : (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈
    ((bargeSubst hP).Ψ^[tsK hP]) {⟨b0 hP, 0⟩} := by
  have := TSubst.mem_iterate_mul (S := bargeSubst hP) (k := 1) (τ := ⟨b0 hP, 0⟩)
    (by rw [Function.iterate_one]; exact start_mem_Ψ hP) (tsK hP)
  rwa [one_mul] at this

theorem Tstar_mem_Ω : Tstar hP ∈ (bargeSubst hP).Ω :=
  TSubst.fixedTiling_mem_Ω (tsK_pos hP) (tsB_legal hP) (b0_mem_iterate_tsK hP) (tsB_mem hP)

theorem Tstar_fixed : ((bargeSubst hP).Ψ^[tsK hP]) (Tstar hP) = Tstar hP :=
  TSubst.fixedTiling_fixed (tsK_pos hP) (b0_mem_iterate_tsK hP) (tsB_mem hP)

theorem Tstar_fixed_mul (j : ℕ) : ((bargeSubst hP).Ψ^[j * tsK hP]) (Tstar hP) = Tstar hP := by
  induction j with
  | zero => rw [Nat.zero_mul]; rfl
  | succ j ih =>
    have h1 := Function.iterate_add_apply (bargeSubst hP).Ψ (j * tsK hP) (tsK hP) (Tstar hP)
    rw [Nat.succ_mul]
    exact h1.trans ((congrArg _ (Tstar_fixed hP)).trans ih)

theorem T0_subset_Tstar : T0 hP ⊆ Tstar hP := by
  intro τ hτ
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hτ
  exact TSubst.iterate_subset_fixedTiling_of_start (tsK_pos hP) (start_mem_Ψ hP) n hn

theorem mem_T0_of_mem_Tstar {τ : Tile (BT hP)} (hτ : τ ∈ Tstar hP) (h0 : 0 ≤ τ.pos) :
    τ ∈ T0 hP := by
  obtain ⟨σ, ⟨hσ, h1, h2⟩, -⟩ := existsUnique_T0 hP h0
  have hT := (Tstar_mem_Ω hP).1
  have hl := (bargeSubst hP).len_pos τ.type
  have : σ = τ := (bargeSubst hP).eq_of_mem_of_mem hT (T0_subset_Tstar hP hσ) hτ τ.pos ⟨h1, h2⟩
    ⟨le_rfl, by unfold TSubst.right; linarith⟩
  rw [← this]
  exact hσ

theorem zero_mem_T0 : (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ T0 hP :=
  Set.mem_iUnion.mpr ⟨0, rfl⟩

theorem pos_mem_ZB_iterate (X : Set (Tile (bargeSubst hP).A)) (hX : ∀ τ ∈ X, τ.pos ∈ ZB β)
    (n : ℕ) : ∀ τ ∈ ((bargeSubst hP).Ψ^[n]) X, τ.pos ∈ ZB β := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    intro σ hσ
    rw [Function.iterate_succ_apply'] at hσ
    obtain ⟨τ, hτ, hσ⟩ := hσ
    obtain ⟨k, hk, rfl⟩ := (bargeSubst hP).mem_subTiles.mp hσ
    exact add_mem (mul_mem beta_mem_ZB (ih τ hτ)) (TSubst.off_mem_ZB (len_mem_ZB hP) _ _)

theorem pos_mem_ZB_Tstar {τ : Tile (BT hP)} (hτ : τ ∈ Tstar hP) : τ.pos ∈ ZB β := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hτ
  refine pos_mem_ZB_iterate hP _ ?_ _ τ hj
  intro σ hσ
  simp only [TSubst.seed2, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  · exact neg_mem (len_mem_ZB hP _)
  · exact zero_mem _

theorem isAddr_Tstar : (bargeSubst hP).IsAddr β (Tstar hP) 0 0 := by
  by_cases hβ : ∀ n : ℤ, β ≠ n
  · exact TSubst.isAddr_of_fixed (isPisotOver_barge hP hβ) (Tstar_mem_Ω hP) (tsK_pos hP)
      (Tstar_fixed hP) ⟨_, T0_subset_Tstar hP (zero_mem_T0 hP), zero_mem _⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, β = n := by
      by_contra hc
      exact hβ fun n hn => hc ⟨n, hn⟩
    have hemb : ∀ ψ : Emb β, ψ = realEmb β := by
      intro ψ
      apply eq_realEmb_of_gen
      have hgen : gen β = ((n : ℤ) : Fld β) := Subtype.ext (by simp [hn])
      rw [hgen, map_intCast, hn]
      push_cast
      rfl
    have : IsEmpty (Emb' β) := ⟨fun σ => σ.2 (hemb σ.1)⟩
    intro τ hτ
    refine ⟨by rw [sub_zero]; exact pos_mem_ZB_Tstar hP hτ, ?_⟩
    obtain ⟨p, -, hp⟩ := TSubst.exists_mem_ST (primitive_barge hP)
    obtain ⟨y, hy⟩ := hp p le_rfl (bargeSubst hP).seedA τ.type
    have hw := TSubst.intl_mem_win (β := β) (TSubst.ST_subset_Ref p hy)
    rwa [Subsingleton.elim (intl β (τ.pos - 0) - 0) (intl β y)]

theorem len_le_one (k : BT hP) : (bargeSubst hP).len k ≤ 1 := by
  rw [bargeSubst_len]
  linarith [br_le_one hP k, bl_nonneg hP k]

theorem Ψ_iterate_shift_Tstar (j : ℕ) (t : ℝ) :
    ((bargeSubst hP).Ψ^[j * tsK hP]) ((bargeSubst hP).shift t (Tstar hP)) =
      (bargeSubst hP).shift (β ^ (j * tsK hP) * t) (Tstar hP) :=
  ((bargeSubst hP).Ψ_iterate_shift _ t (Tstar hP)).trans
    (congrArg ((bargeSubst hP).shift (β ^ (j * tsK hP) * t)) (Tstar_fixed_mul hP j))

/-- Scaling of the good-shift sets of `T_*` by `β^{jk}`. -/
theorem mem_U_scale (j : ℕ) (z s : ℝ) : s ∈ (bargeSubst hP).U z (Tstar hP) ↔
    β ^ (j * tsK hP) * s ∈ (bargeSubst hP).U (β ^ (j * tsK hP) * z) (Tstar hP) := by
  have h := TSubst.coinPt_Ψ_iterate (S := bargeSubst hP) (X := Tstar hP)
    (Y := (bargeSubst hP).shift z (Tstar hP)) (j * tsK hP) s
  rw [Ψ_iterate_shift_Tstar, Tstar_fixed_mul] at h
  exact h.symm

/-- A coincidence of `T_*` with its translate by `v` at `s > 0` (with `s + v > 0`) gives two
`β`-integers at distance `β^n v`, the smaller one at most `β^n s`. -/
theorem exists_legal_of_mem_U {v s : ℝ} (hs : 0 < s) (hsv : 0 < s + v)
    (h : s ∈ (bargeSubst hP).U v (Tstar hP)) :
    ∃ (n : ℕ) (l l' : List ℕ), Legal β l ∧ Legal β l' ∧ hornerR β l ≤ β ^ n * s ∧
      β ^ n * v = hornerR β l' - hornerR β l := by
  obtain ⟨n₀, hn₀⟩ := TSubst.mem_U.mp h
  have hβ1 : 1 < β := hP.2.1
  have hmin : 0 < min s (s + v) := lt_min hs hsv
  obtain ⟨j₁, hj₁⟩ := pow_unbounded_of_one_lt (1 / min s (s + v)) hβ1
  have hk := tsK_pos hP
  have hnge : j₁ + n₀ ≤ (j₁ + n₀) * tsK hP := Nat.le_mul_of_pos_right _ hk
  have hcoin := TSubst.coinAt_mono (by omega : n₀ ≤ (j₁ + n₀) * tsK hP) hn₀
  unfold TSubst.CoinAt at hcoin
  rw [Ψ_iterate_shift_Tstar, Ψ_iterate_shift_Tstar] at hcoin
  set n := (j₁ + n₀) * tsK hP with hn
  have hpow : 1 / min s (s + v) < β ^ n :=
    lt_of_lt_of_le hj₁ (pow_le_pow_right₀ hβ1.le (by omega))
  have hpm : 1 < β ^ n * min s (s + v) := by
    rw [div_lt_iff₀ hmin] at hpow
    linarith
  have hβn : 0 < β ^ n := pow_pos (by linarith) n
  have hA : 1 < β ^ n * s :=
    lt_of_lt_of_le hpm (mul_le_mul_of_nonneg_left (min_le_left _ _) hβn.le)
  have hB : 1 < β ^ n * (s + v) :=
    lt_of_lt_of_le hpm (mul_le_mul_of_nonneg_left (min_le_right _ _) hβn.le)
  obtain ⟨σ, ⟨hσ, h1, h2⟩, -⟩ :=
    (bargeSubst hP).isTiling_shift (β ^ n * s) (Tstar_mem_Ω hP).1 0
  have hσB : σ ∈ (bargeSubst hP).B0 ((bargeSubst hP).shift (β ^ n * s) (Tstar hP)) :=
    ⟨hσ, h1, h2.le⟩
  rw [hcoin] at hσB
  have hσ' := hσB.1
  have hσlen : -1 < σ.pos := by
    have := len_le_one hP σ.type
    unfold TSubst.right at h2
    linarith
  have hT1 : (⟨σ.type, σ.pos + β ^ n * s⟩ : Tile (BT hP)) ∈ T0 hP :=
    mem_T0_of_mem_Tstar hP hσ (by show 0 ≤ σ.pos + β ^ n * s; linarith)
  have hT2 : (⟨σ.type, σ.pos + β ^ n * (s + v)⟩ : Tile (BT hP)) ∈ T0 hP :=
    mem_T0_of_mem_Tstar hP hσ' (by show 0 ≤ σ.pos + β ^ n * (s + v); linarith)
  obtain ⟨l, hl, hl1, -⟩ := exists_legal_of_mem_T0 hP hT1
  obtain ⟨l', hl', hl1', -⟩ := exists_legal_of_mem_T0 hP hT2
  simp only at hl1 hl1'
  refine ⟨n, l, l', hl, hl', ?_, ?_⟩
  · rw [← hl1]
    linarith [bl_nonneg hP σ.type]
  · rw [← hl1, ← hl1']
    ring

theorem weakAt_of_U
    (h : ∀ z ∈ ZInv β, 0 ≤ z → ∀ ε : ℝ, 0 < ε → ∃ s ∈ (bargeSubst hP).U z (Tstar hP), 0 < s ∧ s < ε) :
    WeakAt β := by
  intro z hz hz0 ε hε
  obtain ⟨s, hsU, hs0, hsε⟩ := h z hz hz0 ε hε
  obtain ⟨n, l, l', hl, hl', hle, heq⟩ := exists_legal_of_mem_U hP hs0 (by linarith) hsU
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have hβpos : 0 < β ^ n := pow_pos hβ0 n
  refine ⟨hornerR β l / β ^ n, ⟨l, n, hl, rfl⟩,
    div_nonneg (hornerR_nonneg hβ0.le l) hβpos.le, ?_, ⟨l', n, hl', ?_⟩⟩
  · rw [div_lt_iff₀ hβpos]
    calc hornerR β l ≤ β ^ n * s := hle
      _ < ε * β ^ n := by nlinarith
  · rw [eq_div_iff hβpos.ne', add_mul, div_mul_cancel₀ _ hβpos.ne']
    linarith

theorem exists_pow_mul_mem_ZB {z : ℝ} (hz : z ∈ ZInv β) : ∃ n : ℕ, ∀ m, n ≤ m → β ^ m * z ∈ ZB β :=
  pow_mul_mem_ZB_of_mem_ZInv hz

/-- From small positive good shifts of a rescaled target to small positive good shifts of the
target. -/
theorem exists_small_of_scaled {z : ℝ} (n : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ (bargeSubst hP).U (β ^ (n * tsK hP) * z) (Tstar hP),
      0 < s ∧ s < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ s ∈ (bargeSubst hP).U z (Tstar hP), 0 < s ∧ s < ε := by
  intro ε hε
  obtain ⟨s', hs'U, hs'0, hs'ε⟩ := h ε hε
  have hβ1 : 1 < β := hP.2.1
  have hβpos : 0 < β ^ (n * tsK hP) := pow_pos (by linarith) _
  have hβge : 1 ≤ β ^ (n * tsK hP) := one_le_pow₀ hβ1.le
  refine ⟨s' / β ^ (n * tsK hP), ?_, div_pos hs'0 hβpos, ?_⟩
  · rw [mem_U_scale hP n, mul_div_cancel₀ _ hβpos.ne']
    exact hs'U
  · rw [div_lt_iff₀ hβpos]
    nlinarith

/-- Rank one gives weak finiteness. -/
theorem weakAt_of_rank1 (hβ : ∀ n : ℤ, β ≠ n) (h : (bargeSubst hP).Rank1 β) : WeakAt β := by
  have hS := isPisotOver_barge hP hβ
  have hk := tsK_pos hP
  apply weakAt_of_U hP
  intro z hz _
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_ZB hz
  have hv : β ^ (n * tsK hP) * z ∈ ZB β := hn _ (Nat.le_mul_of_pos_right n hk)
  apply exists_small_of_scaled hP n
  intro ε hε
  set v := β ^ (n * tsK hP) * z with hvdef
  let Xs : Fin 1 → ℕ → Set (Tile (bargeSubst hP).A) := fun _ j =>
    ((bargeSubst hP).Ψ^[j * tsK hP]) ((bargeSubst hP).shift v (Tstar hP))
  let ωs : Fin 1 → ℕ → Intl β := fun _ j => TSubst.phiB β ^ (j * tsK hP) * (0 - intl β v)
  have hXs : ∀ i p, Xs i p ∈ (bargeSubst hP).Ω := fun _ p =>
    (bargeSubst hP).Ψ_iterate_mem_Ω ((bargeSubst hP).shift_mem_Ω v (Tstar_mem_Ω hP)) _
  have hω : ∀ i p, (bargeSubst hP).IsAddr β (Xs i p) 0 (ωs i p) := by
    intro i p
    have h1 := TSubst.isAddr_rebase (TSubst.isAddr_shift (isAddr_Tstar hP) v) hv
    rw [zero_sub, neg_add_cancel] at h1
    have h2 := TSubst.isAddr_Ψ_iterate hS h1 (p * tsK hP)
    rwa [mul_zero] at h2
  have hlim : ∀ i, Tendsto (ωs i) atTop (𝓝 0) := by
    intro i
    exact (TSubst.tendsto_phiB_pow_mul hS (0 - intl β v)).comp
      (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hk) tendsto_id)
  obtain ⟨φ, -, W, hWΩ, hconv, hWaddr⟩ := TSubst.exists_convTo_family hS Xs hXs ωs hω hlim
  have hd : (bargeSubst hP).DCoin (Tstar hP) (W 0) :=
    h _ (Tstar_mem_Ω hP) _ (hWΩ 0) ⟨0, 0, isAddr_Tstar hP, hWaddr 0⟩
  obtain ⟨e, hcoin, he⟩ := (TSubst.dCoin_iff_dense.mp hd).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hε)
  have hcoin' : (bargeSubst hP).CoinPt (Tstar hP) (W 0) e := hcoin
  have hev := TSubst.eventually_coinPt_of_convTo (TSubst.convTo_const (Tstar hP)) (hconv 0) hcoin'
  obtain ⟨p, hp⟩ := hev.exists
  have hp' : e ∈ (bargeSubst hP).U (β ^ (φ p * tsK hP) * v) (Tstar hP) := by
    have : (Xs 0 ∘ φ) p = (bargeSubst hP).shift (β ^ (φ p * tsK hP) * v) (Tstar hP) :=
      Ψ_iterate_shift_Tstar hP (φ p) v
    rw [this] at hp
    exact hp
  have hβpos : 0 < β ^ (φ p * tsK hP) := pow_pos (beta_pos hP) _
  have hβge : 1 ≤ β ^ (φ p * tsK hP) := one_le_pow₀ hP.2.1.le
  refine ⟨e / β ^ (φ p * tsK hP), ?_, div_pos he.1 hβpos, ?_⟩
  · rw [mem_U_scale hP (φ p), mul_div_cancel₀ _ hβpos.ne']
    exact hp'
  · rw [div_lt_iff₀ hβpos]
    nlinarith [he.1, he.2]

theorem pow_mem_T0 (j : ℕ) : (⟨b0 hP, β ^ j⟩ : Tile (BT hP)) ∈ T0 hP := by
  have hβ1 : 1 < β := hP.2.1
  have h1 : ((1 : ℕ) : ℝ) < β * 1 := by rw [Nat.cast_one, mul_one]; exact hβ1
  have hl : Legal β (1 :: List.replicate j 0) :=
    ⟨h1, legalFrom_zeros (by linarith) (capStep_mem h1).1 j⟩
  have := b0_mem_T0 hP hl
  rwa [hornerR_cons, hornerR_replicate_zero, List.length_replicate, Nat.cast_one, one_mul,
    add_zero] at this

/-- `Star` makes the good shifts `βʲ` of `T_*` dense. -/
theorem dense_U_pow (h : (bargeSubst hP).Star) (j : ℕ) :
    Dense ((bargeSubst hP).U (β ^ j) (Tstar hP)) := by
  have hT : (bargeSubst hP).IsTiling (Tstar hP) := (Tstar_mem_Ω hP).1
  have hβj : 0 < β ^ j := pow_pos (beta_pos hP) j
  refine TSubst.dense_U_of_windows (S := bargeSubst hP) (X := Tstar hP) hT (R₀ := β ^ j + 2) ?_
  intro R hR
  obtain ⟨Y, hY, hG, hsub⟩ :=
    TSubst.exists_periodic_approx (primitive_barge hP) h (Tstar_mem_Ω hP) R
  have hl0 := (bargeSubst hP).len_pos (b0 hP)
  have h0 : (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ (bargeSubst hP).window R (Tstar hP) :=
    ⟨T0_subset_Tstar hP (zero_mem_T0 hP), by show (0 : ℝ) < R; linarith,
      by show -R < 0 + (bargeSubst hP).len (b0 hP); linarith⟩
  have h1 : (⟨b0 hP, 0 + β ^ j⟩ : Tile (BT hP)) ∈ (bargeSubst hP).window R (Tstar hP) :=
    ⟨T0_subset_Tstar hP (by rw [zero_add]; exact pow_mem_T0 hP j),
      by show 0 + β ^ j < R; linarith,
      by show -R < 0 + β ^ j + (bargeSubst hP).len (b0 hP); linarith⟩
  have hne := TSubst.nonempty_U_of_return hY (hsub h0) (v := β ^ j) (hsub h1)
  exact ⟨Y, hY, TSubst.dense_U_of_nonempty' hY hG hne, hsub⟩

/-- The main tool of Barge, arXiv:1403.7826, for Barge's substitution: `Star` gives weak
finiteness. -/
theorem weakAt_of_star (hβ : ∀ n : ℤ, β ≠ n) (h : (bargeSubst hP).Star) : WeakAt β := by
  apply weakAt_of_U hP
  intro z hz _
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_ZB hz
  have hv : β ^ (n * tsK hP) * z ∈ ZB β := hn _ (Nat.le_mul_of_pos_right n (tsK_pos hP))
  apply exists_small_of_scaled hP n
  intro ε hε
  have hd := TSubst.dense_U_of_mem_ZB (S := bargeSubst hP) (X := Tstar hP) (Tstar_mem_Ω hP).1 (dense_U_pow hP h) hv
  obtain ⟨s, hs, hs'⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hε)
  exact ⟨s, hs, hs'.1, hs'.2⟩

end

end GelfondSarnak.Barge
