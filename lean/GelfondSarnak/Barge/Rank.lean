import GelfondSarnak.Barge.Address
import GelfondSarnak.Barge.Coincidence
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Coincidence rank via addresses

Replacement for the coincidence rank of Barge–Kellendonk. A *family* is a finite collection of
tilings of `Ω` with a common address that are pairwise *totally disjoint* (no common tile after any
number of substitution steps). Meyer finiteness bounds the size of families (`exists_fam_bound`);
`cr` is the largest size. If some pair with a common address is not densely eventually coincident
(`¬ Rank1`), then `2 ≤ cr` (`two_le_cr`). Families can be replaced by families of `Ψ^k`-fixed
tilings with address `(0, 0)` (`exists_fixed_fam`). The basic tool for Barge's configuration
arguments is `dCoinOn_of_maximal`: if two maximal families agree on an open set except for one
member each, these two members are densely eventually coincident there.

We also record the single-tiling form of the good-shift group of Barge, arXiv:1403.7826
(`dense_U_add`, `dense_U_of_nonempty'`), used for periodic tilings that are not in `Ω`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot Filter Topology

noncomputable section

namespace TSubst

variable {S : TSubst}

/-- Totally disjoint: no common tile after any number of substitution steps. -/
def TDisj (X Y : Set (Tile S.A)) : Prop := ∀ n : ℕ, (S.Ψ^[n]) X ∩ (S.Ψ^[n]) Y = ∅

/-! ### Locality of coincidence -/

theorem B0_shift_eq_of_window {X X' : Set (Tile S.A)} {R s : ℝ} (hs : |s| < R)
    (h : S.window R X = S.window R X') : S.B0 (S.shift s X) = S.B0 (S.shift s X') := by
  have key : ∀ τ : Tile S.A, τ.pos ≤ s → s ≤ S.right τ → (τ ∈ X ↔ τ ∈ X') := by
    intro τ h1 h2
    have hs1 := le_abs_self s
    have hs2 := neg_abs_le s
    have e1 : τ ∈ X ↔ τ ∈ S.window R X :=
      ⟨fun hτ => ⟨hτ, by linarith, by linarith⟩, fun hτ => hτ.1⟩
    have e2 : τ ∈ X' ↔ τ ∈ S.window R X' :=
      ⟨fun hτ => ⟨hτ, by linarith, by linarith⟩, fun hτ => hτ.1⟩
    rw [e1, e2, h]
  rw [B0_shift, B0_shift]
  congr 1
  ext τ
  constructor
  · rintro ⟨hτ, h1, h2⟩
    exact ⟨(key τ h1 h2).mp hτ, h1, h2⟩
  · rintro ⟨hτ, h1, h2⟩
    exact ⟨(key τ h1 h2).mpr hτ, h1, h2⟩

theorem coinPt_iff_of_window {X X' Y Y' : Set (Tile S.A)} {R s : ℝ} (hs : |s| < R)
    (hX : S.window R X = S.window R X') (hY : S.window R Y = S.window R Y') :
    S.CoinPt X Y s ↔ S.CoinPt X' Y' s :=
  coin_congr (B0_shift_eq_of_window hs hX) (B0_shift_eq_of_window hs hY)

/-- Coincidence at a point passes to the members of convergent sequences. -/
theorem eventually_coinPt_of_convTo {Xs Ys : ℕ → Set (Tile S.A)} {X Y : Set (Tile S.A)}
    (hX : S.ConvTo Xs X) (hY : S.ConvTo Ys Y) {s : ℝ} (h : S.CoinPt X Y s) :
    ∀ᶠ p in atTop, S.CoinPt (Xs p) (Ys p) s := by
  obtain ⟨N, hN⟩ := hX (|s| + 1)
  obtain ⟨N', hN'⟩ := hY (|s| + 1)
  refine eventually_atTop.2 ⟨max N N', fun p hp => ?_⟩
  exact (coinPt_iff_of_window (by linarith) (hN p (le_of_max_le_left hp))
    (hN' p (le_of_max_le_right hp))).2 h

theorem coinPt_of_convTo {Xs Ys : ℕ → Set (Tile S.A)} {X Y : Set (Tile S.A)}
    (hX : S.ConvTo Xs X) (hY : S.ConvTo Ys Y) {s : ℝ}
    (h : ∃ᶠ p in atTop, S.CoinPt (Xs p) (Ys p) s) : S.CoinPt X Y s := by
  obtain ⟨N, hN⟩ := hX (|s| + 1)
  obtain ⟨N', hN'⟩ := hY (|s| + 1)
  obtain ⟨p, hc, hp⟩ := (h.and_eventually (eventually_ge_atTop (max N N'))).exists
  exact (coinPt_iff_of_window (by linarith) (hN p (le_of_max_le_left hp))
    (hN' p (le_of_max_le_right hp))).1 hc

/-! ### Total disjointness -/

theorem tDisj_symm {X Y : Set (Tile S.A)} (h : S.TDisj X Y) : S.TDisj Y X := by
  intro n
  rw [Set.inter_comm]
  exact h n

private theorem rk_isTiling_iterate {X : Set (Tile S.A)} (hX : S.IsTiling X) (n : ℕ) :
    S.IsTiling ((S.Ψ^[n]) X) := by
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S.isTiling_Ψ ih

theorem tDisj_iff {X Y : Set (Tile S.A)} (hX : S.IsTiling X) (hY : S.IsTiling Y) :
    S.TDisj X Y ↔ ∀ s, ¬ S.CoinPt X Y s := by
  constructor
  · intro h s hc
    obtain ⟨n, hn⟩ := hc
    have hn' : S.B0 ((S.Ψ^[n]) (S.shift s X)) = S.B0 ((S.Ψ^[n]) (S.shift s Y)) := hn
    obtain ⟨σ, ⟨hσ, h1, h2⟩, -⟩ := rk_isTiling_iterate (S.isTiling_shift s hX) n 0
    have hσB : σ ∈ S.B0 ((S.Ψ^[n]) (S.shift s X)) := ⟨hσ, h1, h2.le⟩
    rw [hn'] at hσB
    have hX' := hσ
    have hY' := hσB.1
    rw [Ψ_iterate_shift] at hX' hY'
    have hm : (⟨σ.type, σ.pos + S.infl ^ n * s⟩ : Tile S.A) ∈ (S.Ψ^[n]) X ∩ (S.Ψ^[n]) Y :=
      ⟨hX', hY'⟩
    rw [h n] at hm
    exact hm
  · intro h n
    by_contra hne
    obtain ⟨τ, hτX, hτY⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hl := S.len_pos τ.type
    have er : S.right τ = τ.pos + S.len τ.type := rfl
    have hc := coinPt_of_mem (rk_isTiling_iterate hX n) (rk_isTiling_iterate hY n) hτX hτY
      (s := τ.pos + S.len τ.type / 2) (by linarith) (by linarith)
    have hp : 0 < S.infl ^ n := pow_pos S.infl_pos n
    have e : S.infl ^ n * ((τ.pos + S.len τ.type / 2) / S.infl ^ n) =
        τ.pos + S.len τ.type / 2 := mul_div_cancel₀ _ hp.ne'
    rw [← e, coinPt_Ψ_iterate] at hc
    exact h _ hc

theorem tDisj_shift {X Y : Set (Tile S.A)} (t : ℝ) :
    S.TDisj (S.shift t X) (S.shift t Y) ↔ S.TDisj X Y := by
  have key : ∀ (u : ℝ) (A B : Set (Tile S.A)), S.shift u A ∩ S.shift u B = ∅ ↔ A ∩ B = ∅ := by
    intro u A B
    simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, mem_shift]
    constructor
    · rintro h τ ⟨h1, h2⟩
      apply h ⟨τ.type, τ.pos - u⟩
      simp only [sub_add_cancel]
      exact ⟨h1, h2⟩
    · rintro h σ ⟨h1, h2⟩
      exact h _ ⟨h1, h2⟩
  unfold TDisj
  simp only [Ψ_iterate_shift, key]

theorem tDisj_Ψ_iterate {X Y : Set (Tile S.A)} (h : S.TDisj X Y) (n : ℕ) :
    S.TDisj ((S.Ψ^[n]) X) ((S.Ψ^[n]) Y) := by
  intro m
  rw [← Ψ_iterate_add, ← Ψ_iterate_add]
  exact h (m + n)

theorem tDisj_of_convTo {Xs Ys : ℕ → Set (Tile S.A)} {X Y : Set (Tile S.A)}
    (hX : S.ConvTo Xs X) (hY : S.ConvTo Ys Y) (h : ∀ p, S.TDisj (Xs p) (Ys p)) :
    S.TDisj X Y := by
  intro n
  rw [Set.eq_empty_iff_forall_notMem]
  rintro σ ⟨h1, h2⟩
  obtain ⟨N, hN⟩ := (mem_of_convTo (convTo_Ψ_iterate hX n) σ).1 h1
  obtain ⟨N', hN'⟩ := (mem_of_convTo (convTo_Ψ_iterate hY n) σ).1 h2
  have hm : σ ∈ (S.Ψ^[n]) (Xs (max N N')) ∩ (S.Ψ^[n]) (Ys (max N N')) :=
    ⟨hN _ (le_max_left _ _), hN' _ (le_max_right _ _)⟩
  rw [h (max N N') n] at hm
  exact hm

/-! ### Single-tiling good shifts (Barge, arXiv:1403.7826, proof of the main tool) -/

theorem U_zero (X : Set (Tile S.A)) : S.U 0 X = Set.univ := by
  ext s
  simp only [Set.mem_univ, iff_true]
  show S.CoinPt X (S.shift 0 X) s
  rw [shift_zero]
  exact coin_refl _

theorem U_of_periodic {X : Set (Tile S.A)} {L : ℝ} (h : S.shift L X = X) : S.U L X = Set.univ := by
  ext s
  simp only [Set.mem_univ, iff_true]
  show S.CoinPt X (S.shift L X) s
  rw [h]
  exact coin_refl _

theorem U_add_subset (v w : ℝ) (X : Set (Tile S.A)) :
    S.U v X ∩ {s | s + v ∈ S.U w X} ⊆ S.U (v + w) X := by
  rintro s ⟨h1, h2⟩
  have h2' : s + v ∈ S.U w X := h2
  rw [mem_U] at h1 h2' ⊢
  rw [← add_assoc]
  exact coin_trans h1 h2'

theorem dense_U_add {X : Set (Tile S.A)} (hX : S.IsTiling X) {v w : ℝ} (hv : Dense (S.U v X))
    (hw : Dense (S.U w X)) : Dense (S.U (v + w) X) := by
  have hpre : Dense {s | s + v ∈ S.U w X} := hw.preimage (Homeomorph.addRight v).isOpenMap
  exact (hv.inter_of_isOpen_left hpre (isOpen_U hX)).mono (U_add_subset v w X)

theorem dense_U_neg {X : Set (Tile S.A)} {v : ℝ} (hv : Dense (S.U v X)) :
    Dense (S.U (-v) X) := by
  have key : {s | s + -v ∈ S.U v X} ⊆ S.U (-v) X := by
    intro s hs
    have hs' : s + -v ∈ S.U v X := hs
    rw [mem_U] at hs' ⊢
    rw [neg_add_cancel_right] at hs'
    exact coin_symm hs'
  exact (hv.preimage (Homeomorph.addRight (-v)).isOpenMap).mono key

/-- Barge, arXiv:1403.7826, main tool, claim: if the shifts with dense `U` accumulate at
`0`, every nonempty `U v X` is dense. -/
theorem dense_U_of_nonempty' {X : Set (Tile S.A)} (hX : S.IsTiling X)
    (hG : ∀ ε > 0, ∃ w : ℝ, w ≠ 0 ∧ |w| < ε ∧ Dense (S.U w X)) {v : ℝ}
    (hv : (S.U v X).Nonempty) : Dense (S.U v X) := by
  let G : AddSubgroup ℝ :=
    { carrier := {w | Dense (S.U w X)}
      add_mem' := fun ha hb => dense_U_add hX ha hb
      zero_mem' := by
        show Dense (S.U 0 X)
        rw [U_zero]
        exact dense_univ
      neg_mem' := fun ha => dense_U_neg ha }
  have hD : Dense {w | Dense (S.U w X)} := by
    show Dense (G : Set ℝ)
    apply AddSubgroup.dense_of_not_isolated_zero
    intro ε hε
    obtain ⟨w, hw0, hwε, hwd⟩ := hG ε hε
    refine ⟨|w|, ?_, abs_pos.mpr hw0, hwε⟩
    show Dense (S.U |w| X)
    rcases abs_choice w with h | h <;> rw [h]
    · exact hwd
    · exact dense_U_neg hwd
  obtain ⟨x, hx⟩ := hv
  have hε2 : ∀ ε : ℝ, 0 < ε → 0 < ε / 2 := fun ε hε => half_pos hε
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨g, hg1, hg⟩ := Metric.dense_iff.mp hD (y - x) (ε / 2) (hε2 ε hε)
  have hUg : Dense (S.U g X) := hg
  have hUo : IsOpen (S.U v X) := isOpen_U hX
  have hUgo : IsOpen (S.U g X) := isOpen_U hX
  have hV : IsOpen (Metric.ball x (ε / 2) ∩ S.U v X) := Metric.isOpen_ball.inter hUo
  obtain ⟨x1, ⟨hx1b, hx1w⟩, hx1g⟩ :=
    hUg.inter_open_nonempty _ hV ⟨x, Metric.mem_ball_self (hε2 ε hε), hx⟩
  have hV2 : IsOpen ((fun z => z - v) ⁻¹' (Metric.ball x (ε / 2) ∩ S.U v X ∩ S.U g X)) :=
    ((Metric.isOpen_ball.inter hUo).inter hUgo).preimage (continuous_sub_right v)
  obtain ⟨z, hz, hzg⟩ := hUg.inter_open_nonempty _ hV2 ⟨x1 + v, by
    show x1 + v - v ∈ Metric.ball x (ε / 2) ∩ S.U v X ∩ S.U g X
    rw [add_sub_cancel_right]
    exact ⟨⟨hx1b, hx1w⟩, hx1g⟩⟩
  have hz' : z - v ∈ Metric.ball x (ε / 2) ∩ S.U v X ∩ S.U g X := hz
  obtain ⟨⟨hzb, hzw⟩, hzg'⟩ := hz'
  refine ⟨z - v + g, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq] at hzb hg1 ⊢
    have h1 := abs_lt.mp hzb
    have h2 := abs_lt.mp hg1
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [mem_U] at hzw hzg' hzg ⊢
    have e1 : z - v + v = z := sub_add_cancel z v
    have e2 : z - v + g + v = z + g := by ring
    rw [e1] at hzw
    rw [e2]
    exact coin_trans (coin_symm hzg') (coin_trans hzw hzg)

/-! ### Families and the coincidence rank -/

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- Stable equivalence `≈_s`: common address and dense eventual coincidence. -/
def SEq (X Y : Set (Tile S.A)) : Prop := S.SameAddr β X Y ∧ S.DCoin X Y

/-- Rank one (replacement for pure discrete spectrum): tilings with a common address are densely
eventually coincident. -/
def Rank1 : Prop := ∀ X ∈ S.Ω, ∀ Y ∈ S.Ω, S.SameAddr β X Y → S.DCoin X Y

/-- A family: tilings of `Ω` with a common address, pairwise totally disjoint. -/
def IsFam {r : ℕ} (T : Fin r → Set (Tile S.A)) : Prop :=
  (∀ i, T i ∈ S.Ω) ∧ (∃ x ω, ∀ i, S.IsAddr β (T i) x ω) ∧ ∀ i j, i ≠ j → S.TDisj (T i) (T j)

/-- The coincidence rank: the largest size of a family. -/
def cr : ℕ := sSup {r | ∃ T : Fin r → Set (Tile S.A), S.IsFam β T}

variable {β}

theorem isFam_shift {r : ℕ} {T : Fin r → Set (Tile S.A)} (hT : S.IsFam β T) (t : ℝ) :
    S.IsFam β (fun i => S.shift t (T i)) := by
  obtain ⟨hΩ, ⟨x, ω, ha⟩, hTD⟩ := hT
  exact ⟨fun i => S.shift_mem_Ω t (hΩ i), ⟨x - t, ω, fun i => isAddr_shift (ha i) t⟩,
    fun i j hij => (tDisj_shift t).2 (hTD i j hij)⟩

/-! ### Auxiliary lemmas: limits, local agreement, unions of iterates -/

/-- Limits of totally disjoint sequences are totally disjoint. -/
private theorem rk_tDisj_lim {X Y W W' : Set (Tile S.A)} {t : ℝ} {χ : ℕ → ℕ}
    (h : S.TDisj X Y) (hc : S.ConvTo (fun p => (S.Ψ^[χ p]) (S.shift t X)) W)
    (hc' : S.ConvTo (fun p => (S.Ψ^[χ p]) (S.shift t Y)) W') : S.TDisj W W' :=
  tDisj_of_convTo hc hc' (fun p => tDisj_Ψ_iterate ((tDisj_shift t).2 h) (χ p))

/-- Limits of inflated translates of two tilings without coincidences near the translation
point are totally disjoint. -/
private theorem rk_tDisj_lim_of_not_coin {X Y W W' : Set (Tile S.A)} (hW : S.IsTiling W)
    (hW' : S.IsTiling W') {t δ : ℝ} (hδ : 0 < δ)
    (hno : ∀ u, |u| < δ → ¬ S.CoinPt X Y (u + t)) {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hc : S.ConvTo (fun p => (S.Ψ^[χ p]) (S.shift t X)) W)
    (hc' : S.ConvTo (fun p => (S.Ψ^[χ p]) (S.shift t Y)) W') : S.TDisj W W' := by
  rw [tDisj_iff hW hW']
  intro e he
  have hev := eventually_coinPt_of_convTo hc hc' he
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|e| / δ) S.one_lt_infl
  obtain ⟨p, hp1, hp2⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hpow : 0 < S.infl ^ χ p := pow_pos S.infl_pos _
  have hle : S.infl ^ N ≤ S.infl ^ χ p :=
    pow_le_pow_right₀ S.one_lt_infl.le (hp2.trans (hχ.id_le p))
  have e1 : S.infl ^ χ p * (e / S.infl ^ χ p) = e := mul_div_cancel₀ _ hpow.ne'
  have h1 : S.CoinPt (S.shift t X) (S.shift t Y) (e / S.infl ^ χ p) := by
    rw [← coinPt_Ψ_iterate (χ p), e1]
    exact hp1
  rw [coinPt_shift] at h1
  apply hno _ _ h1
  rw [abs_div, abs_of_pos hpow, div_lt_iff₀ hpow]
  rw [div_lt_iff₀ hδ] at hN
  calc |e| < S.infl ^ N * δ := hN
    _ ≤ S.infl ^ χ p * δ := mul_le_mul_of_nonneg_right hle hδ.le
    _ = δ * S.infl ^ χ p := mul_comm _ _

/-- Local agreement of the `B0`'s near `0` propagates under `Ψⁿ` with radius `inflⁿ δ`. -/
private theorem rk_locAgree_Ψ_iterate {X X' : Set (Tile S.A)} {δ : ℝ}
    (h : ∀ u, |u| < δ → S.B0 (S.shift u X) = S.B0 (S.shift u X')) (n : ℕ) :
    ∀ u, |u| < S.infl ^ n * δ →
      S.B0 (S.shift u ((S.Ψ^[n]) X)) = S.B0 (S.shift u ((S.Ψ^[n]) X')) := by
  intro u hu
  have hp : 0 < S.infl ^ n := pow_pos S.infl_pos n
  have e : ∀ Z : Set (Tile S.A),
      S.shift u ((S.Ψ^[n]) Z) = (S.Ψ^[n]) (S.shift (u / S.infl ^ n) Z) := by
    intro Z
    rw [Ψ_iterate_shift, mul_div_cancel₀ _ hp.ne']
  have hu' : |u / S.infl ^ n| < δ := by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith
  rw [e, e, B0_Ψ_iterate, h _ hu', ← B0_Ψ_iterate]

private theorem rk_mem_of_locAgree {X X' : Set (Tile S.A)} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u, |u| < δ → S.B0 (S.shift u X) = S.B0 (S.shift u X')) {τ : Tile S.A}
    (hτ : τ ∈ S.window δ X) : τ ∈ X' := by
  obtain ⟨hτX, h1, h2⟩ := hτ
  have hl := S.len_pos τ.type
  have er : S.right τ = τ.pos + S.len τ.type := rfl
  set u := max τ.pos (min (S.right τ) 0) with hu
  have hu1 : τ.pos ≤ u := le_max_left _ _
  have hu2 : u ≤ S.right τ := max_le (by linarith) (min_le_left _ _)
  have hu3 : |u| < δ := by
    rw [abs_lt]
    constructor
    · have := le_max_right τ.pos (min (S.right τ) 0)
      have h4 : -δ < min (S.right τ) 0 := lt_min h2 (by linarith)
      linarith
    · exact max_lt h1 (lt_of_le_of_lt (min_le_right _ _) hδ)
  have hmem : (⟨τ.type, τ.pos - u⟩ : Tile S.A) ∈ S.B0 (S.shift u X) := by
    refine ⟨?_, ?_, ?_⟩
    · show (⟨τ.type, τ.pos - u + u⟩ : Tile S.A) ∈ X
      rw [sub_add_cancel]
      exact hτX
    · show τ.pos - u ≤ 0
      linarith
    · show 0 ≤ τ.pos - u + S.len τ.type
      linarith
  rw [h u hu3] at hmem
  have hm := hmem.1
  change (⟨τ.type, τ.pos - u + u⟩ : Tile S.A) ∈ X' at hm
  rw [sub_add_cancel] at hm
  exact hm

/-- Local agreement of the `B0`'s on `(-δ, δ)` gives equal windows of radius `δ`. -/
private theorem rk_window_eq_of_locAgree {X X' : Set (Tile S.A)} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u, |u| < δ → S.B0 (S.shift u X) = S.B0 (S.shift u X')) :
    S.window δ X = S.window δ X' := by
  ext τ
  constructor
  · intro hτ
    exact ⟨rk_mem_of_locAgree hδ h hτ, hτ.2⟩
  · intro hτ
    exact ⟨rk_mem_of_locAgree hδ (fun u hu => (h u hu).symm) hτ, hτ.2⟩

private theorem rk_exists_len_lb : ∃ m > 0, ∀ a : S.A, m ≤ S.len a := by
  obtain ⟨a0, -, ha0⟩ := Finset.univ.exists_min_image S.len Finset.univ_nonempty
  exact ⟨S.len a0, S.len_pos a0, fun a => ha0 a (Finset.mem_univ a)⟩

/-- The tiles of `B0 Y` cover a neighbourhood of `0`. -/
private theorem rk_exists_B0_cover {Y : Set (Tile S.A)} (hY : S.IsTiling Y) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∃ τ ∈ S.B0 Y, τ.pos ≤ e ∧ e < S.right τ := by
  obtain ⟨τ₀, ⟨h0Y, h01, h02⟩, h0u⟩ := hY 0
  have e0 : S.right τ₀ = τ₀.pos + S.len τ₀.type := rfl
  have hB0 : τ₀ ∈ S.B0 Y := ⟨h0Y, h01, h02.le⟩
  rcases h01.lt_or_eq with hlt | heq
  · refine ⟨min (-τ₀.pos) (S.right τ₀), lt_min (by linarith) h02, fun e he => ⟨τ₀, hB0, ?_, ?_⟩⟩
    · have := abs_lt.1 (lt_of_lt_of_le he (min_le_left _ _))
      linarith
    · have := abs_lt.1 (lt_of_lt_of_le he (min_le_right _ _))
      linarith
  · obtain ⟨m, hm, hle⟩ := rk_exists_len_lb (S := S)
    obtain ⟨τ₁, ⟨h1Y, h11, h12⟩, -⟩ := hY (-(m / 2))
    have e1 : S.right τ₁ = τ₁.pos + S.len τ₁.type := rfl
    have hτ1l := S.len_pos τ₁.type
    have hr1 : S.right τ₁ = 0 := by
      rcases lt_trichotomy (S.right τ₁) 0 with hneg | hz | hpos
      · exfalso
        obtain ⟨ρ, ⟨hρY, hρ1, hρ2⟩, -⟩ := hY (S.right τ₁)
        have eρ : S.right ρ = ρ.pos + S.len ρ.type := rfl
        have hρl := hle ρ.type
        have hρpos : ρ.pos = S.right τ₁ := by
          by_contra hne
          have hlt' : ρ.pos < S.right τ₁ := lt_of_le_of_ne hρ1 hne
          have := S.eq_of_mem_of_mem hY hρY h1Y (max ρ.pos τ₁.pos)
            ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
            ⟨le_max_right _ _, max_lt hlt' (by linarith)⟩
          rw [this] at hρ2
          exact lt_irrefl _ hρ2
        have := h0u ρ ⟨hρY, by linarith, by linarith⟩
        rw [this] at hρpos
        linarith
      · exact hz
      · exfalso
        have := h0u τ₁ ⟨h1Y, by linarith, hpos⟩
        rw [this] at h11
        linarith
    refine ⟨min m (S.right τ₀), lt_min hm h02, fun e he => ?_⟩
    have ha := abs_lt.1 (lt_of_lt_of_le he (min_le_left _ _))
    have hb := abs_lt.1 (lt_of_lt_of_le he (min_le_right _ _))
    rcases lt_or_ge e 0 with hneg | hnn
    · have hl1 := hle τ₁.type
      refine ⟨τ₁, ⟨h1Y, by linarith, hr1.ge⟩, by linarith, ?_⟩
      rw [hr1]
      exact hneg
    · exact ⟨τ₀, hB0, by linarith, hb.2⟩

/-- Coverage of a neighbourhood of `0` propagates under `Ψⁿ`. -/
private theorem rk_cover_iterate {b : Set (Tile S.A)} {δ : ℝ}
    (hb : ∀ e : ℝ, |e| < δ → ∃ τ ∈ b, τ.pos ≤ e ∧ e < S.right τ) (n : ℕ) :
    ∀ e : ℝ, |e| < S.infl ^ n * δ → ∃ σ ∈ (S.Ψ^[n]) b, σ.pos ≤ e ∧ e < S.right σ := by
  intro e he
  have hp : 0 < S.infl ^ n := pow_pos S.infl_pos n
  obtain ⟨τ, hτ, h1, h2⟩ := hb (e / S.infl ^ n) (by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith)
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  obtain ⟨σ, ⟨hσ, hσ1, hσ2⟩, -⟩ := S.existsUnique_iterate_single n τ e
    ⟨by linarith, by linarith⟩
  exact ⟨σ, Ψ_iterate_mono n (Set.singleton_subset_iff.2 hτ) hσ, hσ1, hσ2⟩

/-- An increasing union of patches of tilings of `Ω` that covers every bounded interval at some
level is a tiling of `Ω`. -/
private theorem rk_mem_Ω_iUnion {P : ℕ → Set (Tile S.A)} (hmono : Monotone P)
    {Z : ℕ → Set (Tile S.A)} (hZ : ∀ j, Z j ∈ S.Ω) (hPZ : ∀ j, P j ⊆ Z j)
    (hcov : ∀ R : ℝ, ∃ j, ∀ x : ℝ, |x| ≤ R → ∃ τ ∈ P j, τ.pos ≤ x ∧ x < S.right τ) :
    (⋃ j, P j) ∈ S.Ω := by
  have huniq : ∀ σ ∈ (⋃ j, P j), ∀ σ' ∈ (⋃ j, P j), ∀ x : ℝ,
      (σ.pos ≤ x ∧ x < S.right σ) → (σ'.pos ≤ x ∧ x < S.right σ') → σ = σ' := by
    intro σ hσ σ' hσ' x h1 h2
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hσ
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hσ'
    exact S.eq_of_mem_of_mem (hZ (max j j')).1 (hPZ _ (hmono (le_max_left j j') hj))
      (hPZ _ (hmono (le_max_right j j') hj')) x h1 h2
  refine ⟨fun x => ?_, fun R => ?_⟩
  · obtain ⟨j, hj⟩ := hcov |x|
    obtain ⟨τ, hτ, h1, h2⟩ := hj x le_rfl
    refine ⟨τ, ⟨Set.mem_iUnion.2 ⟨j, hτ⟩, h1, h2⟩, ?_⟩
    rintro σ ⟨hσ, h1', h2'⟩
    exact huniq σ hσ τ (Set.mem_iUnion.2 ⟨j, hτ⟩) x ⟨h1', h2'⟩ ⟨h1, h2⟩
  · obtain ⟨j, hj⟩ := hcov |R|
    obtain ⟨a, v, n, hsub⟩ := (hZ j).2 R
    refine ⟨a, v, n, fun σ hσ => hsub ?_⟩
    obtain ⟨hσU, hσ1, hσ2⟩ := hσ
    have hl := S.len_pos σ.type
    have eσ : S.right σ = σ.pos + S.len σ.type := rfl
    have hR1 := le_abs_self R
    have hR2 := neg_abs_le R
    obtain ⟨τ, hτ, h1, h2⟩ := hj (max σ.pos (-|R|)) (by
      rw [abs_le]
      exact ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩)
    have e : σ = τ := huniq σ hσU τ (Set.mem_iUnion.2 ⟨j, hτ⟩) _
      ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩ ⟨h1, h2⟩
    rw [← e] at hτ
    exact ⟨hPZ j hτ, hσ1, hσ2⟩

private theorem rk_fixU_mono {b : Set (Tile S.A)} {k : ℕ} (hb : b ⊆ (S.Ψ^[k]) b) :
    Monotone (fun j : ℕ => (S.Ψ^[j * k]) b) := by
  apply monotone_nat_of_le_succ
  intro j
  show (S.Ψ^[j * k]) b ⊆ (S.Ψ^[(j + 1) * k]) b
  rw [Nat.succ_mul, Ψ_iterate_add]
  exact Ψ_iterate_mono _ hb

private theorem rk_fixU_fixed {b : Set (Tile S.A)} {k : ℕ} (hb : b ⊆ (S.Ψ^[k]) b) :
    (S.Ψ^[k]) (⋃ j : ℕ, (S.Ψ^[j * k]) b) = ⋃ j : ℕ, (S.Ψ^[j * k]) b := by
  have hstep : ∀ j : ℕ, (S.Ψ^[k]) ((S.Ψ^[j * k]) b) = (S.Ψ^[(j + 1) * k]) b := by
    intro j
    rw [← Ψ_iterate_add, show k + j * k = (j + 1) * k by ring]
  rw [Ψ_iterate_iUnion]
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun j => ?_
    rw [hstep]
    exact Set.subset_iUnion_of_subset (j + 1) le_rfl
  · refine Set.iUnion_subset fun j => ?_
    refine Set.subset_iUnion_of_subset j ?_
    rw [hstep]
    exact rk_fixU_mono hb (Nat.le_succ j)

private theorem rk_tDisj_iUnion {P P' Z Z' : ℕ → Set (Tile S.A)} (hP : Monotone P)
    (hP' : Monotone P') (hZ : ∀ j, P j ⊆ Z j) (hZ' : ∀ j, P' j ⊆ Z' j)
    (hTD : ∀ j, S.TDisj (Z j) (Z' j)) : S.TDisj (⋃ j, P j) (⋃ j, P' j) := by
  intro m
  rw [Ψ_iterate_iUnion, Ψ_iterate_iUnion, Set.eq_empty_iff_forall_notMem]
  rintro σ ⟨h1, h2⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1
  obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 h2
  have a1 := Ψ_iterate_mono m (hZ _) (Ψ_iterate_mono m (hP (le_max_left j j')) hj)
  have a2 := Ψ_iterate_mono m (hZ' _) (Ψ_iterate_mono m (hP' (le_max_right j j')) hj')
  have hm : σ ∈ (S.Ψ^[m]) (Z (max j j')) ∩ (S.Ψ^[m]) (Z' (max j j')) := ⟨a1, a2⟩
  rw [hTD (max j j') m] at hm
  exact hm

section Pisot

variable (hS : S.IsPisotOver β)
include hS

/-- Translating to a point of `x + ℤ[β]` and inflating gives addresses at base point `0`. -/
private theorem rk_isAddr_base0 {X : Set (Tile S.A)} {x : ℝ} {ω : Intl β}
    (h : S.IsAddr β X x ω) {t : ℝ} (ht : t - x ∈ ZB β) (n : ℕ) :
    S.IsAddr β ((S.Ψ^[n]) (S.shift t X)) 0 (phiB β ^ n * (ω - intl β (t - x))) := by
  have h1 := isAddr_rebase (isAddr_shift h t) ht
  rw [show x - t + (t - x) = 0 by ring] at h1
  have h2 := isAddr_Ψ_iterate hS h1 n
  rwa [mul_zero] at h2

theorem sEq_refl {X : Set (Tile S.A)} (hX : X ∈ S.Ω) : S.SEq β X X := by
  obtain ⟨x, ω, h⟩ := exists_isAddr hS hX
  refine ⟨⟨x, ω, h, h⟩, fun s _ ε hε => ⟨s, Set.mem_univ _, ?_, coin_refl _⟩⟩
  rw [sub_self, abs_zero]
  exact hε

theorem sEq_symm {X Y : Set (Tile S.A)} (h : S.SEq β X Y) : S.SEq β Y X := by
  have _ := hS
  exact ⟨sameAddr_symm h.1, dCoinOn_symm h.2⟩

theorem sEq_trans {X Y Z : Set (Tile S.A)} (hX : X ∈ S.Ω) (hY : Y ∈ S.Ω) (hZ : Z ∈ S.Ω)
    (h : S.SEq β X Y) (h' : S.SEq β Y Z) : S.SEq β X Z :=
  ⟨sameAddr_trans hS hY h.1 h'.1, dCoinOn_trans hX.1 hY.1 hZ.1 isOpen_univ h.2 h'.2⟩

theorem sEq_shift {X Y : Set (Tile S.A)} (h : S.SEq β X Y) (t : ℝ) :
    S.SEq β (S.shift t X) (S.shift t Y) := by
  have _ := hS
  refine ⟨sameAddr_shift h.1 t, fun s _ ε hε => ?_⟩
  obtain ⟨s', -, hs', hc⟩ := h.2 (s + t) (Set.mem_univ _) ε hε
  refine ⟨s' - t, Set.mem_univ _, ?_, ?_⟩
  · rw [show s' - t - s = s' - (s + t) by ring]
    exact hs'
  · rw [coinPt_shift, sub_add_cancel]
    exact hc

theorem sEq_Ψ {X Y : Set (Tile S.A)} (h : S.SEq β X Y) : S.SEq β (S.Ψ X) (S.Ψ Y) := by
  refine ⟨sameAddr_Ψ hS h.1, fun s _ ε hε => ?_⟩
  have hi := S.infl_pos
  obtain ⟨s', -, hs', hc⟩ := h.2 (s / S.infl) (Set.mem_univ _) (ε / S.infl) (div_pos hε hi)
  refine ⟨S.infl * s', Set.mem_univ _, ?_, (coinPt_Ψ s').2 hc⟩
  have e : S.infl * s' - s = S.infl * (s' - s / S.infl) := by
    rw [mul_sub, mul_div_cancel₀ s hi.ne']
  rw [e, abs_mul, abs_of_pos hi]
  rw [lt_div_iff₀ hi] at hs'
  linarith

/-- `ℤ[β]` is dense in `ℝ` (`β` is irrational). -/
theorem dense_ZB : Dense {x : ℝ | x ∈ ZB β} := by
  have hirr : Irrational β := by
    rintro ⟨q, hq⟩
    have hint : IsIntegral ℤ q := by
      have h0 : IsIntegral ℤ ((Algebra.ofId ℚ ℝ).restrictScalars ℤ q) := by
        have := hS.pisot.1
        rw [← hq] at this
        exact this
      exact (isIntegral_algHom_iff _ (algebraMap ℚ ℝ).injective).mp h0
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    apply hS.nonint n
    rw [← hq, ← hn]
    simp
  have hd : Dense (AddSubgroup.closure {β, 1} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, div_one]
    exact hirr
  refine hd.mono ?_
  have hle : AddSubgroup.closure {β, 1} ≤ (ZB β).toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact beta_mem_ZB
    · exact one_mem (ZB β)
  exact fun y hy => hle hy

theorem exists_fam_bound : ∃ M : ℕ, ∀ (r : ℕ) (T : Fin r → Set (Tile S.A)), S.IsFam β T → r ≤ M := by
  obtain ⟨C, hC⟩ := exists_offset_bound hS
  obtain ⟨L, -, hL⟩ := exists_len_le (S := S)
  have hF := finite_ZB (β := β) L C
  have hPf : (Set.univ ×ˢ {v : ℝ | v ∈ ZB β ∧ |v| ≤ L ∧ ‖intl β v‖ ≤ C} :
      Set (S.A × ℝ)).Finite := Set.finite_univ.prod hF
  refine ⟨hPf.toFinset.card, fun r T hT => ?_⟩
  obtain ⟨hΩ, ⟨x, ω, ha⟩, hTD⟩ := hT
  rcases Nat.eq_zero_or_pos r with hr | hr
  · rw [hr]
    exact Nat.zero_le _
  choose τ hτ using fun i => ((hΩ i).1 x).exists
  have hinj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have h := hTD i j hne 0
    have hm : τ i ∈ (S.Ψ^[0]) (T i) ∩ (S.Ψ^[0]) (T j) := ⟨(hτ i).1, hij ▸ (hτ j).1⟩
    rw [h] at hm
    exact hm
  let i₀ : Fin r := ⟨0, hr⟩
  let g : Fin r → S.A × ℝ := fun i => ((τ i).type, (τ i).pos - (τ i₀).pos)
  have hg : Set.MapsTo g (Finset.univ : Finset (Fin r)) hPf.toFinset := by
    intro i _
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    obtain ⟨h1, h2⟩ := hC (T i) (T i₀) x ω ω (τ i) (τ i₀) (ha i) (ha i₀) (hτ i).1 (hτ i₀).1
    refine ⟨Set.mem_univ _, h1, ?_, ?_⟩
    · have a1 := (hτ i).2
      have a2 := (hτ i₀).2
      have l1 := hL (τ i).type
      have l2 := hL (τ i₀).type
      have e1 : S.right (τ i) = (τ i).pos + S.len (τ i).type := rfl
      have e2 : S.right (τ i₀) = (τ i₀).pos + S.len (τ i₀).type := rfl
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · rw [sub_self, norm_zero, zero_add] at h2
      exact h2
  have hginj : Set.InjOn g (Finset.univ : Finset (Fin r)) := by
    intro i _ j _ hij
    apply hinj
    simp only [g, Prod.mk.injEq] at hij
    exact Tile.ext hij.1 (by linarith [hij.2])
  have := Finset.card_le_card_of_injOn g hg hginj
  simpa using this

private theorem rk_bddAbove : BddAbove {r | ∃ T : Fin r → Set (Tile S.A), S.IsFam β T} := by
  obtain ⟨M, hM⟩ := exists_fam_bound hS
  refine ⟨M, fun r hr => ?_⟩
  obtain ⟨T, hT⟩ := hr
  exact hM r T hT

theorem exists_fam_cr : ∃ T : Fin (S.cr β) → Set (Tile S.A), S.IsFam β T := by
  have hne : {r | ∃ T : Fin r → Set (Tile S.A), S.IsFam β T}.Nonempty :=
    ⟨0, Fin.elim0, fun i => i.elim0, ⟨0, 0, fun i => i.elim0⟩, fun i => i.elim0⟩
  exact Nat.sSup_mem hne (rk_bddAbove hS)

theorem le_cr {r : ℕ} {T : Fin r → Set (Tile S.A)} (hT : S.IsFam β T) : r ≤ S.cr β :=
  le_csSup (rk_bddAbove hS) ⟨T, hT⟩

theorem one_le_cr : 1 ≤ S.cr β := by
  obtain ⟨X, hX⟩ := nonempty_Ω hS.prim
  obtain ⟨x, ω, h⟩ := exists_isAddr hS hX
  exact le_cr hS (T := fun _ : Fin 1 => X)
    ⟨fun _ => hX, ⟨x, ω, fun _ => h⟩, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- Sequences of tilings with addresses at base point `0` and contracting internal coordinates
have convergent subsequences, simultaneously for finitely many sequences; the limits have address
`(0, 0)`. -/
theorem exists_convTo_family {r : ℕ} (Xs : Fin r → ℕ → Set (Tile S.A))
    (hXs : ∀ i p, Xs i p ∈ S.Ω) (ωs : Fin r → ℕ → Intl β)
    (hω : ∀ i p, S.IsAddr β (Xs i p) 0 (ωs i p)) (hlim : ∀ i, Tendsto (ωs i) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : Fin r → Set (Tile S.A), (∀ i, W i ∈ S.Ω) ∧
      (∀ i, S.ConvTo (Xs i ∘ φ) (W i)) ∧ ∀ i, S.IsAddr β (W i) 0 0 := by
  have hbd : ∀ i, ∃ C, ∀ p, ‖ωs i p‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto (ωs i) (hlim i))
    exact ⟨C, fun p => hC _ ⟨p, rfl⟩⟩
  choose C hC using hbd
  have hfin : ∀ i (ψ : ℕ → ℕ) (R : ℝ), (Set.range fun p => S.window R (Xs i (ψ p))).Finite := by
    intro i ψ R
    refine (finite_windows hS (C i) R).subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨Xs i (ψ p), ωs i (ψ p), hω i (ψ p), hC i (ψ p), rfl⟩
  have key : ∀ s : Finset (Fin r), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∃ W, W ∈ S.Ω ∧ S.ConvTo (Xs i ∘ φ) W := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a s ha ih =>
      obtain ⟨φ, hφ, hW⟩ := ih
      obtain ⟨ψ, Y, hψ, hY, hconv⟩ :=
        exists_convTo (fun p => Xs a (φ p)) (fun p => hXs a _) (hfin a φ)
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨Y, hY, hconv⟩
      · obtain ⟨W, hW', hc⟩ := hW i hi
        exact ⟨W, hW', convTo_subseq hc hψ⟩
  obtain ⟨φ, hφ, hW⟩ := key Finset.univ
  choose W hWΩ hWc using fun i => hW i (Finset.mem_univ i)
  refine ⟨φ, hφ, W, hWΩ, hWc, fun i => ?_⟩
  exact isAddr_limit (hWc i) (fun p => hω i (φ p)) ((hlim i).comp hφ.tendsto_atTop)

/-- Without rank one there are two totally disjoint tilings with a common address. -/
theorem two_le_cr (h : ¬ S.Rank1 β) : 2 ≤ S.cr β := by
  unfold Rank1 at h
  push Not at h
  obtain ⟨X, hX, Y, hY, ⟨x, ω, hXa, hYa⟩, hnd⟩ := h
  unfold DCoin DCoinOn at hnd
  push Not at hnd
  obtain ⟨s, -, ε, hε, hno⟩ := hnd
  obtain ⟨z, hz, hzd⟩ := (dense_ZB hS).exists_dist_lt (s - x) (half_pos hε)
  have hz' : z ∈ ZB β := hz
  have htx : x + z - x ∈ ZB β := by
    rw [add_sub_cancel_left]
    exact hz'
  have hts : |x + z - s| < ε / 2 := by
    rw [Real.dist_eq] at hzd
    rw [show x + z - s = -(s - x - z) by ring, abs_neg]
    exact hzd
  let Z : Fin 2 → Set (Tile S.A) := ![X, Y]
  have hZΩ : ∀ i, Z i ∈ S.Ω := Fin.forall_fin_two.2 ⟨hX, hY⟩
  have hZa : ∀ i, S.IsAddr β (Z i) x ω := Fin.forall_fin_two.2 ⟨hXa, hYa⟩
  obtain ⟨φ, hφ, W, hWΩ, hconv, hWa⟩ := exists_convTo_family hS
    (fun i p => (S.Ψ^[p]) (S.shift (x + z) (Z i)))
    (fun i p => S.Ψ_iterate_mem_Ω (S.shift_mem_Ω (x + z) (hZΩ i)) p)
    (fun i p => phiB β ^ p * (ω - intl β (x + z - x)))
    (fun i p => rk_isAddr_base0 hS (hZa i) htx p) (fun i => tendsto_phiB_pow_mul hS _)
  have hno' : ∀ u, |u| < ε / 2 → ¬ S.CoinPt X Y (u + (x + z)) := by
    intro u hu
    apply hno (u + (x + z)) (Set.mem_univ _)
    have := abs_add_le u (x + z - s)
    rw [show u + (x + z) - s = u + (x + z - s) by ring]
    linarith
  have h01 : S.TDisj (W 0) (W 1) :=
    rk_tDisj_lim_of_not_coin (X := X) (Y := Y) (hWΩ 0).1 (hWΩ 1).1 (half_pos hε) hno' hφ
      (hconv 0) (hconv 1)
  have hfam : S.IsFam β W := by
    refine ⟨hWΩ, ⟨0, 0, hWa⟩, ?_⟩
    have key : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
    intro i j hij
    rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01
    · exact tDisj_symm h01
  exact le_cr hS hfam

/-- Every family can be replaced by a family of `Ψ^k`-fixed tilings with address `(0, 0)`. -/
theorem exists_fixed_of_fam {r : ℕ} {T : Fin r → Set (Tile S.A)} (hT : S.IsFam β T) :
    ∃ k : ℕ, 0 < k ∧ ∃ T' : Fin r → Set (Tile S.A), S.IsFam β T' ∧
      (∀ i, S.IsAddr β (T' i) 0 0) ∧ ∀ i, (S.Ψ^[k]) (T' i) = T' i := by
  obtain ⟨hΩ, ⟨x, ω, ha⟩, hTD⟩ := hT
  obtain ⟨Cw, -, hCw⟩ := exists_win_bound hS
  obtain ⟨L, -, hL⟩ := exists_len_le (S := S)
  -- translate to base point `0`
  have hY0Ω : ∀ i, S.shift x (T i) ∈ S.Ω := fun i => S.shift_mem_Ω x (hΩ i)
  have hY0a : ∀ i n, S.IsAddr β ((S.Ψ^[n]) (S.shift x (T i))) 0 (phiB β ^ n * ω) := by
    intro i n
    have h1 := isAddr_shift (ha i) x
    rw [sub_self] at h1
    have h2 := isAddr_Ψ_iterate hS h1 n
    rwa [mul_zero] at h2
  -- the `B0`'s range over a finite set
  have hFfin : {τ : Tile S.A | τ.pos ∈ ZB β ∧ |τ.pos| ≤ L ∧ ‖intl β τ.pos‖ ≤ ‖ω‖ + Cw}.Finite := by
    refine ((Set.finite_univ.prod (finite_ZB (β := β) L (‖ω‖ + Cw))).image
      (fun q : S.A × ℝ => (⟨q.1, q.2⟩ : Tile S.A))).subset ?_
    rintro τ ⟨h1, h2, h3⟩
    exact ⟨(τ.type, τ.pos), ⟨Set.mem_univ _, h1, h2, h3⟩, rfl⟩
  have hB0F : ∀ i n, S.B0 ((S.Ψ^[n]) (S.shift x (T i))) ⊆
      {τ : Tile S.A | τ.pos ∈ ZB β ∧ |τ.pos| ≤ L ∧ ‖intl β τ.pos‖ ≤ ‖ω‖ + Cw} := by
    rintro i n τ ⟨hτ, h1, h2⟩
    obtain ⟨hz, hw⟩ := hY0a i n τ hτ
    rw [sub_zero] at hz hw
    refine ⟨hz, ?_, ?_⟩
    · have := hL τ.type
      have er : S.right τ = τ.pos + S.len τ.type := rfl
      rw [abs_le]
      constructor <;> linarith
    · have hb := hCw _ _ hw
      have hn : ‖phiB β ^ n * ω‖ ≤ ‖ω‖ :=
        calc ‖phiB β ^ n * ω‖ ≤ rho β ^ n * ‖ω‖ := norm_phiB_pow_mul_le n ω
          _ ≤ 1 * ‖ω‖ := mul_le_mul_of_nonneg_right
              (pow_le_one₀ rho_nonneg (rho_lt_one hS.pisot).le) (norm_nonneg _)
          _ = ‖ω‖ := one_mul _
      calc ‖intl β τ.pos‖ = ‖(intl β τ.pos - phiB β ^ n * ω) + phiB β ^ n * ω‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖intl β τ.pos - phiB β ^ n * ω‖ + ‖phiB β ^ n * ω‖ := norm_add_le _ _
        _ ≤ ‖ω‖ + Cw := by linarith
  -- pigeonhole: the tuple of `B0`'s repeats
  obtain ⟨n₀, n₁, hlt, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => fun i : Fin r => S.B0 ((S.Ψ^[n]) (S.shift x (T i))))
    (t := {f : Fin r → Set (Tile S.A) | ∀ i, f i ∈
      {b | b ⊆ {τ : Tile S.A | τ.pos ∈ ZB β ∧ |τ.pos| ≤ L ∧ ‖intl β τ.pos‖ ≤ ‖ω‖ + Cw}}})
    (fun n i => hB0F i n) (Set.Finite.pi' fun _ => hFfin.finite_subsets)
  obtain ⟨k, hk⟩ : ∃ k, n₁ = k + n₀ := ⟨n₁ - n₀, (Nat.sub_add_cancel hlt.le).symm⟩
  have hk0 : 0 < k := by omega
  have hYΩ : ∀ i, (S.Ψ^[n₀]) (S.shift x (T i)) ∈ S.Ω := fun i => S.Ψ_iterate_mem_Ω (hY0Ω i) n₀
  have hper : ∀ i, S.B0 ((S.Ψ^[k]) ((S.Ψ^[n₀]) (S.shift x (T i)))) =
      S.B0 ((S.Ψ^[n₀]) (S.shift x (T i))) := by
    intro i
    have := congrFun heq i
    rw [← Ψ_iterate_add, ← hk]
    exact this.symm
  have hbsub : ∀ i, S.B0 ((S.Ψ^[n₀]) (S.shift x (T i))) ⊆
      (S.Ψ^[k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i)))) := by
    intro i
    calc S.B0 ((S.Ψ^[n₀]) (S.shift x (T i)))
        = S.B0 ((S.Ψ^[k]) ((S.Ψ^[n₀]) (S.shift x (T i)))) := (hper i).symm
      _ = S.B0 ((S.Ψ^[k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i))))) := B0_Ψ_iterate k _
      _ ⊆ _ := B0_subset _
  have hmono : ∀ i, Monotone (fun j : ℕ => (S.Ψ^[j * k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i))))) :=
    fun i => rk_fixU_mono (hbsub i)
  have hlev : ∀ i j, (S.Ψ^[j * k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i)))) ⊆
      (S.Ψ^[j * k]) ((S.Ψ^[n₀]) (S.shift x (T i))) :=
    fun i j => Ψ_iterate_mono _ (B0_subset _)
  have hT'Ω : ∀ i, (⋃ j : ℕ, (S.Ψ^[j * k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i))))) ∈ S.Ω := by
    intro i
    obtain ⟨δ, hδ, hcov⟩ := rk_exists_B0_cover (hYΩ i).1
    refine rk_mem_Ω_iUnion (hmono i) (fun j => S.Ψ_iterate_mem_Ω (hYΩ i) (j * k)) (hlev i)
      (fun R => ?_)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / δ) S.one_lt_infl
    refine ⟨N, fun y hy => rk_cover_iterate hcov (N * k) y ?_⟩
    have h1 : S.infl ^ N ≤ S.infl ^ (N * k) :=
      pow_le_pow_right₀ S.one_lt_infl.le (Nat.le_mul_of_pos_right N hk0)
    rw [div_lt_iff₀ hδ] at hN
    calc |y| ≤ R := hy
      _ < S.infl ^ N * δ := hN
      _ ≤ S.infl ^ (N * k) * δ := mul_le_mul_of_nonneg_right h1 hδ.le
  have hfix : ∀ i, (S.Ψ^[k]) (⋃ j : ℕ, (S.Ψ^[j * k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i))))) =
      ⋃ j : ℕ, (S.Ψ^[j * k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i)))) :=
    fun i => rk_fixU_fixed (hbsub i)
  have hT'a : ∀ i, S.IsAddr β
      (⋃ j : ℕ, (S.Ψ^[j * k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i))))) 0 0 := by
    intro i
    refine isAddr_of_fixed hS (hT'Ω i) hk0 (hfix i) ?_
    obtain ⟨τ, ⟨hτ, h1, h2⟩, -⟩ := (hYΩ i).1 0
    refine ⟨τ, Set.mem_iUnion.2 ⟨0, ?_⟩, ?_⟩
    · show τ ∈ (S.Ψ^[0 * k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i))))
      rw [zero_mul]
      exact ⟨hτ, h1, h2.le⟩
    · have := (hY0a i n₀ τ hτ).1
      rwa [sub_zero] at this
  refine ⟨k, hk0, fun i => ⋃ j : ℕ, (S.Ψ^[j * k]) (S.B0 ((S.Ψ^[n₀]) (S.shift x (T i)))),
    ⟨hT'Ω, ⟨0, 0, hT'a⟩, fun i j hij => ?_⟩, hT'a, hfix⟩
  refine rk_tDisj_iUnion (hmono i) (hmono j) (hlev i) (hlev j) (fun J => ?_)
  exact tDisj_Ψ_iterate (tDisj_Ψ_iterate ((tDisj_shift x).2 (hTD i j hij)) n₀) (J * k)

theorem exists_fixed_fam : ∃ k : ℕ, 0 < k ∧ ∃ T : Fin (S.cr β) → Set (Tile S.A),
    S.IsFam β T ∧ (∀ i, S.IsAddr β (T i) 0 0) ∧ ∀ i, (S.Ψ^[k]) (T i) = T i := by
  obtain ⟨T, hT⟩ := exists_fam_cr hS
  exact exists_fixed_of_fam hS hT

/-- The tool for configuration arguments: two maximal families that agree on an open set `I`
except for the members `T i` and `T' i'` (the others matched by `e`): then `T i` and `T' i'` are
densely eventually coincident on `I`. -/
theorem dCoinOn_of_maximal (h2 : 2 ≤ S.cr β) {T T' : Fin (S.cr β) → Set (Tile S.A)}
    (hT : S.IsFam β T) (hT' : S.IsFam β T') {i i' : Fin (S.cr β)}
    (e : Fin (S.cr β) → Fin (S.cr β)) (he : ∀ j, j ≠ i → e j ≠ i') {I : Set ℝ} (hI : IsOpen I)
    (hagree : ∀ j, j ≠ i → ∀ t ∈ I, S.B0 (S.shift t (T j)) = S.B0 (S.shift t (T' (e j)))) :
    S.DCoinOn (T i) (T' i') I := by
  by_contra hcon
  unfold DCoinOn at hcon
  push Not at hcon
  obtain ⟨s, hsI, ε, hε, hno⟩ := hcon
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hI s hsI
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min δ₀ ε / 2 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδdef]; exact half_pos (lt_min hδ₀ hε)
  have hnear : ∀ u, |u - s| < 2 * δ → u ∈ I ∧ |u - s| < ε := by
    intro u hu
    have h2δ : 2 * δ = min δ₀ ε := by rw [hδdef]; ring
    rw [h2δ] at hu
    refine ⟨hball ?_, lt_of_lt_of_le hu (min_le_right _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le hu (min_le_left _ _)
  obtain ⟨hΩ, ⟨x, ω, ha⟩, hTD⟩ := hT
  obtain ⟨hΩ', ⟨x', ω', ha'⟩, hTD'⟩ := hT'
  have : Nontrivial (Fin (S.cr β)) := Fin.nontrivial_iff_two_le.2 h2
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  -- the base points differ by an element of `ℤ[β]` (common tile of `T j₀`, `T' (e j₀)`)
  have hxx : x' - x ∈ ZB β := by
    obtain ⟨σ, ⟨hσ, h1, h2'⟩, -⟩ := S.isTiling_shift s (hΩ j₀).1 0
    have hσB : σ ∈ S.B0 (S.shift s (T j₀)) := ⟨hσ, h1, h2'.le⟩
    rw [hagree j₀ hj₀ s hsI] at hσB
    have a1 := (ha j₀ ⟨σ.type, σ.pos + s⟩ hσ).1
    have a2 := (ha' (e j₀) ⟨σ.type, σ.pos + s⟩ hσB.1).1
    have e1 : x' - x = (σ.pos + s - x) - (σ.pos + s - x') := by ring
    rw [e1]
    exact sub_mem a1 a2
  -- a translation point in `x + ℤ[β]` close to `s`
  obtain ⟨z, hz, hzd⟩ := (dense_ZB hS).exists_dist_lt (s - x) hδpos
  have hz' : z ∈ ZB β := hz
  have ht₁x : x + z - x ∈ ZB β := by
    rw [add_sub_cancel_left]
    exact hz'
  have ht₁x' : x + z - x' ∈ ZB β := by
    have e1 : x + z - x' = (x + z - x) - (x' - x) := by ring
    rw [e1]
    exact sub_mem ht₁x hxx
  have ht₁s : |x + z - s| < δ := by
    rw [Real.dist_eq] at hzd
    rw [show x + z - s = -(s - x - z) by ring, abs_neg]
    exact hzd
  have hnear' : ∀ u, |u| < δ → u + (x + z) ∈ I ∧ |u + (x + z) - s| < ε := by
    intro u hu
    apply hnear
    have := abs_add_le u (x + z - s)
    rw [show u + (x + z) - s = u + (x + z - s) by ring]
    linarith
  -- limits along a common subsequence
  obtain ⟨φ, hφ, W, hWΩ, hWc, hWa⟩ := exists_convTo_family hS
    (fun j p => (S.Ψ^[p]) (S.shift (x + z) (T j)))
    (fun j p => S.Ψ_iterate_mem_Ω (S.shift_mem_Ω (x + z) (hΩ j)) p)
    (fun j p => phiB β ^ p * (ω - intl β (x + z - x)))
    (fun j p => rk_isAddr_base0 hS (ha j) ht₁x p) (fun j => tendsto_phiB_pow_mul hS _)
  obtain ⟨ψ, hψ, W', hW'Ω, hW'c, hW'a⟩ := exists_convTo_family hS
    (fun j p => (S.Ψ^[φ p]) (S.shift (x + z) (T' j)))
    (fun j p => S.Ψ_iterate_mem_Ω (S.shift_mem_Ω (x + z) (hΩ' j)) (φ p))
    (fun j p => phiB β ^ (φ p) * (ω' - intl β (x + z - x')))
    (fun j p => rk_isAddr_base0 hS (ha' j) ht₁x' (φ p))
    (fun j => (tendsto_phiB_pow_mul hS _).comp hφ.tendsto_atTop)
  have hχ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hc : ∀ j, S.ConvTo (fun p => (S.Ψ^[(φ ∘ ψ) p]) (S.shift (x + z) (T j))) (W j) :=
    fun j => convTo_subseq (hWc j) hψ
  have hc' : ∀ j, S.ConvTo (fun p => (S.Ψ^[(φ ∘ ψ) p]) (S.shift (x + z) (T' j))) (W' j) :=
    hW'c
  -- the matched members have equal limits
  have hWeq : ∀ j, j ≠ i → W j = W' (e j) := by
    intro j hj
    have hloc : ∀ u, |u| < δ → S.B0 (S.shift u (S.shift (x + z) (T j))) =
        S.B0 (S.shift u (S.shift (x + z) (T' (e j)))) := by
      intro u hu
      rw [shift_shift, shift_shift]
      exact hagree j hj (u + (x + z)) (hnear' u hu).1
    refine convTo_unique (hc j) ?_
    intro R
    obtain ⟨N, hN⟩ := hc' (e j) R
    obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (R / δ) S.one_lt_infl
    refine ⟨max N N₂, fun p hp => ?_⟩
    have hpN : N ≤ p := le_of_max_le_left hp
    have hpN₂ : N₂ ≤ (φ ∘ ψ) p := (le_of_max_le_right hp).trans (hχ.id_le p)
    have hR : R ≤ S.infl ^ ((φ ∘ ψ) p) * δ := by
      have h1 := pow_le_pow_right₀ S.one_lt_infl.le hpN₂
      rw [div_lt_iff₀ hδpos] at hN₂
      calc R ≤ S.infl ^ N₂ * δ := hN₂.le
        _ ≤ S.infl ^ ((φ ∘ ψ) p) * δ := mul_le_mul_of_nonneg_right h1 hδpos.le
    have hw := rk_window_eq_of_locAgree (mul_pos (pow_pos S.infl_pos _) hδpos)
      (rk_locAgree_Ψ_iterate hloc ((φ ∘ ψ) p))
    show S.window R ((S.Ψ^[(φ ∘ ψ) p]) (S.shift (x + z) (T j))) = S.window R (W' (e j))
    rw [← window_window hR ((S.Ψ^[(φ ∘ ψ) p]) (S.shift (x + z) (T j))), hw, window_window hR]
    exact hN p hpN
  -- the two exceptional members have totally disjoint limits
  have hii' : S.TDisj (W i) (W' i') :=
    rk_tDisj_lim_of_not_coin (hWΩ i).1 (hW'Ω i').1 hδpos
      (fun u hu => hno (u + (x + z)) (hnear' u hu).1 (hnear' u hu).2) hχ (hc i) (hc' i')
  have hWTD : ∀ j j', j ≠ j' → S.TDisj (W j) (W j') :=
    fun j j' hjj' => rk_tDisj_lim (hTD j j' hjj') (hc j) (hc j')
  have hWi' : ∀ j, S.TDisj (W j) (W' i') := by
    intro j
    by_cases hj : j = i
    · rw [hj]
      exact hii'
    · rw [hWeq j hj]
      exact rk_tDisj_lim (hTD' (e j) i' (he j hj)) (hc' (e j)) (hc' i')
  -- a family of size `cr + 1`
  let F : Fin (S.cr β + 1) → Set (Tile S.A) := fun k =>
    if hk : k.val < S.cr β then W ⟨k.val, hk⟩ else W' i'
  have hFfam : S.IsFam β F := by
    refine ⟨fun k => ?_, ⟨0, 0, fun k => ?_⟩, fun k l hkl => ?_⟩
    · simp only [F]
      split_ifs
      · exact hWΩ _
      · exact hW'Ω _
    · simp only [F]
      split_ifs
      · exact hWa _
      · exact hW'a _
    · have hk := k.isLt
      have hl := l.isLt
      simp only [F]
      split_ifs with h1 h2 h3
      · refine hWTD _ _ fun heq => hkl (Fin.ext ?_)
        exact Fin.mk.inj heq
      · exact hWi' _
      · exact tDisj_symm (hWi' _)
      · exfalso
        apply hkl
        ext
        omega
  have := le_cr hS hFfam
  omega

end Pisot

end TSubst

end

end GelfondSarnak.Barge
