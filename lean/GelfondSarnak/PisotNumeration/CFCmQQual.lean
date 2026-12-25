import GelfondSarnak.PisotNumeration.CFCmQScale
import GelfondSarnak.PisotNumeration.CFCmQCut
import GelfondSarnak.PisotNumeration.CFCmpFromBox

/-!
# The `o(X)` clause of `c:finite-state-comparison`

Paper, proof of Proposition `c:finite-state-comparison`, last paragraph: "For bounded
multiplicative weights let `b` range over fixed positive values below its allowed upper bound.
For each, `L = o(log X)` eventually implies `L ≤ εbζ₂ log_β X/4`. The normalized Type II average
over all integer multiplier pairs is then `O(X^{−bζ₂σ/2}) = o_b((log X)^{−2})`.
Lemma `ccost:pair-transfer`, first at fixed `b` and then as `b ↓ 0`, gives `o(X)`. The local
bounds are uniform in added polynomial phases, and progression Fourier coefficients again have
absolute mass one."

## The input from the power part (a hypothesis in this file)

The averaged Type II pair bounds of the halved comparison summand, for every small Type II
exponent `bexp` (the `b` of the paper), with a saving `Z^{-κ}` and a cut range `L ≤ ζ_b log_β Z`
depending on `bexp`:

* `CFCmQTypeIIAt g Z bexp κ Cb`: exactly the Type II half of `CFCmpBoxAt g Z bexp κ Cb`;
* `CFCmQTypeIIBounds … bexp κ Cb Z₀ ζb`: it holds for the halved summand at all scales
  `Z ≥ Z₀`, uniformly in `L ≤ ζb log_β Z`, the shift, the bounded lower rule and twists of
  degree `≤ k` (the Type II half of `CFCmpBoxBounds`);
* `CFCmQFamily … k …`: there is `b₀ > 0` such that for every `0 < bexp ≤ b₀` there are
  `κ, ζb > 0`, `Cb`, `Z₀` with `CFCmQTypeIIBounds`;
* `CFCmQFamilyAll β`: `CFCmQFamily` with twist degree `max k 1` for all data of
  `CFCmpQualStatement`.

`cfcmq_family_of_box` derives `CFCmQFamily` from the same family stated with `CFCmpBoxBounds`
(Type I and Type II), which is what the power-part sampling produces.

## Results

* `cfcmq_qual_data`: `CFCmQFamily` (twist degree `max k 1`) ⇒ the `o(X)` conclusion of
  `CFCmpQualStatement` for these data;
* `cfcmq_qual`: `1 < β`, `CFCmQFamilyAll β` ⇒ `CFCmpQualStatement β`;
* `cfcmq_qual_of_family`: under `WeakFiniteness`, the statement `CFCmpQualStatement β` for
  every algebraic integer `β` that is a Pisot number and not a rational integer, from the
  same statement with `CFCmQFamilyAll β` as conclusion.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Arithmetic GelfondSarnak.Targets
  GelfondSarnak.Transfer
  Finset

open scoped ComplexConjugate

/-- The averaged Type II bound of `CFCmpBoxAt` alone. -/
def CFCmQTypeIIAt (g : ℕ → ℂ) (Z bexp κ Cb : ℝ) : Prop :=
  ∀ (interval : SummationInterval Z) (M Y : ℕ), 1 ≤ M → 1 ≤ Y →
    Z ^ bexp / 2 < (M : ℝ) → Z ^ bexp / 2 < (Y : ℝ) → Z / 4 < (M : ℝ) * Y →
    (M : ℝ) * Y < 2 * Z →
    ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices, g (m₁ * n) * conj (g (m₂ * n))‖ ≤
      Cb * (M : ℝ) ^ 2 * Y * Z ^ (-κ)

theorem cfcmq_typeIIAt_of_boxAt {g : ℕ → ℂ} {Z bexp κ Cb : ℝ}
    (h : CFCmpBoxAt g Z bexp κ Cb) : CFCmQTypeIIAt g Z bexp κ Cb := h.2

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The Type II half of `CFCmpBoxBounds`. -/
def CFCmQTypeIIBounds (c : Fld β) (Fr : PisotFrame Nm β) (P : Polynomial ℚ) (k : ℕ) {nτ : ℕ}
    (τ : Fin nτ → ℕ) (D₁ : ℕ) (bexp κ Cb Z₀ ζb : ℝ) : Prop :=
  ∀ Z : ℝ, Z₀ ≤ Z → ∀ L : ℕ, (L : ℝ) ≤ ζb * Real.logb β Z →
  ∀ (b : ℕ) (R : CFCmpRule nτ Q), R.Bounded → ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
    CFCmQTypeIIAt (fun n => (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n) Z bexp κ Cb

/-- Paper, proof of `c:finite-state-comparison` (input of the `o(X)` clause): Type II box
bounds for every small Type II exponent `bexp`, with `κ, ζ_b` depending on `bexp`. -/
def CFCmQFamily (c : Fld β) (Fr : PisotFrame Nm β) (P : Polynomial ℚ) (k : ℕ) {nτ : ℕ}
    (τ : Fin nτ → ℕ) (D₁ : ℕ) : Prop :=
  ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ bexp : ℝ, 0 < bexp → bexp ≤ b₀ →
    ∃ κ Cb Z₀ ζb : ℝ, 0 < κ ∧ 0 < ζb ∧ CFCmQTypeIIBounds c Fr P k τ D₁ bexp κ Cb Z₀ ζb

/-- The same family stated with the full box bounds `CFCmpBoxBounds` (Type I and Type II). -/
def CFCmQBoxFamily (c : Fld β) (Fr : PisotFrame Nm β) (P : Polynomial ℚ) (k : ℕ) {nτ : ℕ}
    (τ : Fin nτ → ℕ) (D₁ : ℕ) : Prop :=
  ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ bexp : ℝ, 0 < bexp → bexp ≤ b₀ →
    ∃ κ Cb Z₀ ζb : ℝ, 0 < κ ∧ 0 < ζb ∧ CFCmpBoxBounds c Fr P k τ D₁ bexp κ Cb Z₀ ζb

omit [Fact (IsIntegral ℤ β)] in
theorem cfcmq_family_of_box {c : Fld β} {Fr : PisotFrame Nm β} {P : Polynomial ℚ} {k : ℕ}
    {nτ : ℕ} {τ : Fin nτ → ℕ} {D₁ : ℕ} (h : CFCmQBoxFamily c Fr P k τ D₁) :
    CFCmQFamily c Fr P k τ D₁ := by
  obtain ⟨b₀, hb₀, h⟩ := h
  refine ⟨b₀, hb₀, fun bexp hb hbb => ?_⟩
  obtain ⟨κ, Cb, Z₀, ζb, hκ, hζ, hbox⟩ := h bexp hb hbb
  exact ⟨κ, Cb, Z₀, ζb, hκ, hζ, fun Z hZ L hL b R hR Q₀ hQ₀ =>
    cfcmq_typeIIAt_of_boxAt (hbox Z hZ L hL b R hR Q₀ hQ₀)⟩

/-- A multiplicative function on coprime arguments splits off a prime not dividing the rest. -/
theorem cfcmq_split_prime {u : ℕ → ℂ} (hu : Morphic.CoprimeMultiplicative u) :
    ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y := fun p y hp hy hdvd =>
  hu p y hp.pos hy ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdvd)

set_option maxHeartbeats 1000000 in
/-- Paper: c:finite-state-comparison, the `o(X)` clause for fixed data, from the Type II
family (twist degree `max k 1`): for every `B` and `ε' > 0` there are `δ > 0` and `X₀` such
that for `X ≥ X₀`, every `u` multiplicative on coprime arguments with `|u| ≤ B`, every
progression cut in `[1, X]`, every cut `L ≤ δ log_β X`, shift, bounded lower rule and twist of
degree `≤ k`: `|∑_n u(n) e(Q₀(n)) (F_L − F̄_L^{orb})(P(n) + b)| ≤ ε' X`.
Proof: choose the Type II exponent `bexp ≤ ε'/(400 C²)`, apply Lemma `ccost:pair-transfer`
(`cfcmq_scale_le`) on every dyadic block above `θX`, `θ = min(ε'/(16C), 1)`, after the
progression Fourier expansion (`cfcmq_cut_bound`); `δ = ζ_b/2`. -/
theorem cfcmq_qual_data (hβ : 1 < β) (c : Fld β) (Fr : PisotFrame Nm β) (P : Polynomial ℚ)
    (k : ℕ) {nτ : ℕ} (τ : Fin nτ → ℕ) (D₁ : ℕ) (hfam : CFCmQFamily c Fr P (max k 1) τ D₁)
    (B ε' : ℝ) (hε' : 0 < ε') :
    ∃ δ X₀ : ℝ, 0 < δ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → (∀ n, ‖u n‖ ≤ B) →
        ∀ cut : ProgressionCut, 1 ≤ cut.lower → cut.upper ≤ X →
        ∀ L : ℕ, (L : ℝ) ≤ δ * Real.logb β X → ∀ (b : ℕ) (R : CFCmpRule nτ Q), R.Bounded →
        ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
          ‖∑ n ∈ cut.indices ⌊X⌋₊, u n * cfcmpSummand c Fr R τ D₁ L P b Q₀ n‖ ≤ ε' * X := by
  obtain ⟨b₀, hb₀, hfam⟩ := hfam
  set C : ℝ := max B 1 with hCdef
  have hC : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  set bexp : ℝ := min (min b₀ (1 / 4)) (ε' / (400 * C ^ 2)) with hbexp
  have hb0 : 0 < bexp := lt_min (lt_min hb₀ (by norm_num)) (by positivity)
  have hb1 : bexp ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hbb : bexp ≤ b₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hbε : bexp ≤ ε' / (400 * C ^ 2) := min_le_right _ _
  obtain ⟨κ, Cb, Z₀, ζb, hκ, hζb, hbox⟩ := hfam bexp hb0 hbb
  set Cb' : ℝ := max Cb 0 with hCb'
  set ε₁ : ℝ := ε' / (16 * C ^ 2) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨Z₁, hZ₁⟩ := cfcmq_eventually (Cb := Cb') hb0 hκ hε₁0
  set θ : ℝ := min (ε' / (16 * C)) 1 with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) one_pos
  have hθ1 : θ ≤ 1 := min_le_right _ _
  have hθε : θ ≤ ε' / (16 * C) := min_le_left _ _
  set Zm : ℝ := max (max 2 Z₀) Z₁ with hZm
  refine ⟨ζb / 2, max (Zm / θ) (1 / θ ^ 2), by positivity, ?_⟩
  intro X hX u hu huB cut hl hup L hL b R hR Q₀ hQ₀
  have hXZm : Zm ≤ θ * X := by
    have := (le_max_left _ _).trans hX
    rwa [div_le_iff₀ hθ0, mul_comm] at this
  have h2Zm : 2 ≤ Zm := (le_max_left _ _).trans (le_max_left _ _)
  have hZ₀m : Z₀ ≤ Zm := (le_max_right _ _).trans (le_max_left _ _)
  have hZ₁m : Z₁ ≤ Zm := le_max_right _ _
  have hθX2 : 2 ≤ θ * X := h2Zm.trans hXZm
  have hX0 : 0 < X := by nlinarith
  have hX2 : 2 ≤ X := by nlinarith
  have hθXX : θ * X ≤ X := by nlinarith
  -- `X^{1/2} ≤ θ X`
  have hsqrt : X ^ (1 / 2 : ℝ) ≤ θ * X := by
    have h1 : 1 / θ ^ 2 ≤ X := (le_max_right _ _).trans hX
    have hs : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX0]; norm_num
    have hs0 : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have h2 : 1 ≤ θ ^ 2 * X := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hp : 0 < θ * X ^ (1 / 2 : ℝ) := by positivity
    have hsq : (θ * X ^ (1 / 2 : ℝ)) * (θ * X ^ (1 / 2 : ℝ)) = θ ^ 2 * X := by
      calc (θ * X ^ (1 / 2 : ℝ)) * (θ * X ^ (1 / 2 : ℝ)) =
          θ ^ 2 * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
        _ = θ ^ 2 * X := by rw [hs]
    have h3 : 1 ≤ θ * X ^ (1 / 2 : ℝ) := by nlinarith
    calc X ^ (1 / 2 : ℝ) = X ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ X ^ (1 / 2 : ℝ) * (θ * X ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = θ * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ = θ * X := by rw [hs]
  have hlogX : 0 ≤ Real.logb β X := Real.logb_nonneg hβ (by linarith)
  -- the halved summand
  set g : ℕ → ℂ := fun n => (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n with hg
  have hgb : ∀ n, ‖g n‖ ≤ 1 := fun n => cfcmp_half_summand_norm c Fr R hR τ D₁ L P b Q₀ n
  have huC : ∀ n, ‖u n‖ ≤ C := fun n => (huB n).trans (le_max_left _ _)
  set η : ℝ := C ^ 2 * (25 * bexp + ε₁) with hη
  have hη0 : 0 ≤ η := by positivity
  have hfC : ∀ n, ‖u n * g n‖ ≤ C := fun n => by
    rw [norm_mul]
    calc ‖u n‖ * ‖g n‖ ≤ C * 1 := mul_le_mul (huC n) (hgb n) (norm_nonneg _) hC0.le
      _ = C := mul_one C
  have hcut := cfcmq_cut_bound (X := X) (Y0 := θ * X) (η := η) (C' := C) (by positivity) hθXX
    hη0 hC0.le (fun n => u n * g n) hfC cut hl hup (fun i hZX θ' => by
      set Z : ℝ := θ * X * 2 ^ i with hZ
      have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have hθXZ : θ * X ≤ Z := by rw [hZ]; nlinarith
      have hZ2 : 2 ≤ Z := hθX2.trans hθXZ
      have hZZ₀ : Z₀ ≤ Z := hZ₀m.trans (hXZm.trans hθXZ)
      have hZZ₁ : Z₁ ≤ Z := hZ₁m.trans (hXZm.trans hθXZ)
      have hZ0 : 0 < Z := by linarith
      have hLZ : (L : ℝ) ≤ ζb * Real.logb β Z := by
        have hXs0 : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
        have h1 : Real.logb β (X ^ (1 / 2 : ℝ)) ≤ Real.logb β Z :=
          Real.logb_le_logb_of_le hβ hXs0 (hsqrt.trans hθXZ)
        rw [Real.logb_rpow_eq_mul_logb_of_pos hX0] at h1
        calc (L : ℝ) ≤ ζb / 2 * Real.logb β X := hL
          _ = ζb * ((1 / 2) * Real.logb β X) := by ring
          _ ≤ ζb * Real.logb β Z := mul_le_mul_of_nonneg_left h1 hζb.le
      have hII0 := hbox Z hZZ₀ L hLZ b R hR (Q₀ + Polynomial.C θ' * Polynomial.X)
        (cchar_natDegree_linear Q₀ θ' hQ₀)
      set F : ℕ → ℂ := fun n => (1 / 2 : ℂ) *
        cfcmpSummand c Fr R τ D₁ L P b (Q₀ + Polynomial.C θ' * Polynomial.X) n with hF
      have hFb : ∀ n, ‖F n‖ ≤ 1 := fun n => cfcmp_half_summand_norm c Fr R hR τ D₁ L P b _ n
      have hE : 0 ≤ Z ^ (-(κ / 2)) := Real.rpow_nonneg hZ0.le _
      have hE2 : (Z ^ (-(κ / 2))) ^ 2 = Z ^ (-κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; congr 1; push_cast; ring
      have hII : TypeIIEstimate Z (Z ^ bexp) (Z ^ (-(κ / 2))) Cb' F :=
        cchar_typeII hE (le_max_right _ _) fun interval M Y hM hY h1 h2 h3 h4 => by
          refine (hII0 interval M Y hM hY h1 h2 h3 h4).trans ?_
          rw [hE2]
          have : 0 ≤ (M : ℝ) ^ 2 * Y * Z ^ (-κ) := by
            have := Real.rpow_nonneg hZ0.le (-κ); positivity
          have hle : Cb ≤ Cb' := le_max_left _ _
          nlinarith
      have hsc := cfcmq_scale_le hZ2 hb0 hb1 hC (hZ₁ Z hZZ₁) (ccharBlock (θ * X) ⌈cut.lower⌉₊
        ⌊cut.upper⌋₊ i) huC hFb (cfcmq_split_prime hu) hII
      have heq : ∀ n : ℕ, u n * g n * e (θ' * (n : ℝ)) = u n * F n := fun n => by
        have := congrFun (cfcmp_summand_linear c Fr R τ D₁ L P b Q₀ θ') n
        simp only [hg, hF] at this ⊢
        rw [mul_assoc, this]
      simp only [heq]
      calc _ ≤ C ^ 2 * Z * (25 * bexp + ε₁) := hsc
        _ = η * (θ * X * 2 ^ i) := by rw [hη, hZ]; ring)
  -- assembly
  have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, u n * cfcmpSummand c Fr R τ D₁ L P b Q₀ n =
      2 * ∑ n ∈ cut.indices ⌊X⌋₊, u n * g n := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [hg]; ring
  rw [hsum, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hCθ : C * θ ≤ ε' / 16 := by
    calc C * θ ≤ C * (ε' / (16 * C)) := mul_le_mul_of_nonneg_left hθε hC0.le
      _ = ε' / 16 := by field_simp
  have hCε : C ^ 2 * ε₁ = ε' / 16 := by rw [hε₁]; field_simp
  have hCb : C ^ 2 * (25 * bexp) ≤ ε' / 16 := by
    calc C ^ 2 * (25 * bexp) ≤ C ^ 2 * (25 * (ε' / (400 * C ^ 2))) := by gcongr
      _ = ε' / 16 := by field_simp; ring
  have hηb : η ≤ ε' / 8 := by rw [hη, mul_add]; linarith
  have hfirst : C * (θ * X + 1) ≤ 3 / 2 * (C * θ) * X := by nlinarith
  have hfirst' : 3 / 2 * (C * θ) * X ≤ 3 / 2 * (ε' / 16) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCθ (by norm_num)) hX0.le
  have hsecond : 2 * η * X ≤ 2 * (ε' / 8) * X := by nlinarith
  nlinarith [hcut]

variable (β) in
/-- The Type II family (twist degree `max k 1`) for all data of `CFCmpQualStatement β`. -/
def CFCmQFamilyAll : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ (k nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
    CFCmQFamily c Fr P (max k 1) τ D₁

/-- Paper: c:finite-state-comparison, the `o(X)` clause (`CFCmpQualStatement β`), from the
Type II family for all data. -/
theorem cfcmq_qual (hβ : 1 < β) (hfam : CFCmQFamilyAll β) : CFCmpQualStatement β := by
  intro c hc Q _ _ Nm Fr P hPint hPdeg hPlead k nτ τ D₁ hD₁ hD₁c B ε' hε'
  exact cfcmq_qual_data hβ c Fr P k τ D₁
    (hfam c hc Q Nm Fr P hPint hPdeg hPlead k nτ τ D₁ hD₁ hD₁c) B ε' hε'

/-- Paper: c:finite-state-comparison (the `o(X)` clause) for all nonintegral Pisot numbers,
from the Type II family of the sampling of the power part. -/
theorem cfcmq_qual_of_family
    (hfam : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ m : ℤ, β ≠ m) → CFCmQFamilyAll β) :
    WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFCmpQualStatement β := fun hW β _ hP hβm =>
  cfcmq_qual hP.2.1 (hfam hW β hP hβm)

/-- The same, from the family stated with the full box bounds `CFCmpBoxBounds`. -/
theorem cfcmq_qual_of_boxFamily
    (hfam : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ m : ℤ, β ≠ m) → ∀ c : Fld β, 0 < (c : ℝ) →
      ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q)
        (Fr : PisotFrame Nm β),
      ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∀ (k nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
        CFCmQBoxFamily c Fr P (max k 1) τ D₁) :
    WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFCmpQualStatement β :=
  cfcmq_qual_of_family fun hW β _ hP hβm c hc Q _ _ Nm Fr P h1 h2 h3 k nτ τ D₁ h4 h5 =>
    cfcmq_family_of_box (hfam hW β hP hβm c hc Q Nm Fr P h1 h2 h3 k nτ τ D₁ h4 h5)

end GelfondSarnak.PisotNumeration
