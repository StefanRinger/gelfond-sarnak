import GelfondSarnak.Pisot.Field

/-!
# The internal space of a Pisot number

For the proof of `WeakFiniteness` (Barge, ETDS 38 (2018), Corollary 17) the maximal
equicontinuous factor of a Pisot substitution tiling space is replaced by explicit *addresses*
in the archimedean internal space

  `Intl β = (non-real embeddings of ℚ(β)) → ℂ`,

on which multiplication by `β` acts as a contraction (`norm_intl_mul_le`). Tile positions of the
tilings that occur lie in `ℤ[β] = ZB β ⊆ ℝ`; elements of `ℤ[β]` with bounded real value and
bounded internal coordinates form a finite set (`finite_ZB`; the Meyer property).

`toFld` lifts a real number of `ℚ(β)` to `Fld β` (junk value `0` outside), and `intl` gives its
internal coordinates.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot

noncomputable section

variable (β : ℝ)

/-- `ℤ[β] ⊆ ℝ`. -/
def ZB : Subring ℝ := (Algebra.adjoin ℤ ({β} : Set ℝ)).toSubring

/-- The non-real `ℚ`-embeddings of `ℚ(β)` into `ℂ`. -/
abbrev Emb' : Type := {σ : Emb β // σ ≠ realEmb β}

/-- The archimedean internal space. -/
abbrev Intl : Type := Emb' β → ℂ

/-- Finitely many embeddings (for a root of a monic integer polynomial). -/
noncomputable instance [Fact (IsIntegral ℤ β)] : Fintype (Emb' β) := Fintype.ofFinite _

open Classical in
/-- A real number of `ℚ(β)` as an element of `Fld β` (junk value `0` outside `ℚ(β)`). -/
def toFld (x : ℝ) : Fld β :=
  if h : x ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ) then ⟨x, h⟩ else 0

/-- Internal coordinates of a real number (meaningful on `ℚ(β)`). -/
def intl (x : ℝ) : Intl β := fun σ => σ.1 (toFld β x)

variable {β}

theorem beta_mem_ZB : β ∈ ZB β := by
  exact Algebra.subset_adjoin (Set.mem_singleton β)

theorem intCast_mem_ZB (n : ℤ) : (n : ℝ) ∈ ZB β := by
  exact intCast_mem _ n

/-- Induction principle for `ℤ[β]`. -/
theorem ZB_induction {p : ℝ → Prop} (hb : p β) (hn : ∀ n : ℤ, p n)
    (hadd : ∀ x y, x ∈ ZB β → y ∈ ZB β → p x → p y → p (x + y))
    (hmul : ∀ x y, x ∈ ZB β → y ∈ ZB β → p x → p y → p (x * y)) {x : ℝ} (hx : x ∈ ZB β) :
    p x := by
  refine Algebra.adjoin_induction (p := fun x _ => p x) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hb
  · intro r
    rw [algebraMap_int_eq, eq_intCast]
    exact hn r
  · intro x y hx hy px py
    exact hadd x y hx hy px py
  · intro x y hx hy px py
    exact hmul x y hx hy px py

theorem mem_adjoin_of_mem_ZB {x : ℝ} (hx : x ∈ ZB β) :
    x ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ) := by
  refine ZB_induction ?_ ?_ ?_ ?_ hx
  · exact IntermediateField.mem_adjoin_simple_self ℚ β
  · intro n
    exact intCast_mem _ n
  · intro x y _ _ px py
    exact add_mem px py
  · intro x y _ _ px py
    exact mul_mem px py

theorem coe_toFld {x : ℝ} (hx : x ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ((toFld β x : Fld β) : ℝ) = x := by
  simp only [toFld, hx, dite_true]

theorem toFld_coe (y : Fld β) : toFld β (y : ℝ) = y := by
  simp only [toFld, y.2, dite_true]

theorem toFld_add {x y : ℝ} (hx : x ∈ ZB β) (hy : y ∈ ZB β) :
    toFld β (x + y) = toFld β x + toFld β y := by
  have hx' := mem_adjoin_of_mem_ZB hx
  have hy' := mem_adjoin_of_mem_ZB hy
  apply Subtype.ext
  rw [coe_toFld (add_mem hx' hy'), IntermediateField.coe_add, coe_toFld hx', coe_toFld hy']

theorem toFld_mul {x y : ℝ} (hx : x ∈ ZB β) (hy : y ∈ ZB β) :
    toFld β (x * y) = toFld β x * toFld β y := by
  have hx' := mem_adjoin_of_mem_ZB hx
  have hy' := mem_adjoin_of_mem_ZB hy
  apply Subtype.ext
  rw [coe_toFld (mul_mem hx' hy'), IntermediateField.coe_mul, coe_toFld hx', coe_toFld hy']

theorem toFld_neg {x : ℝ} (hx : x ∈ ZB β) : toFld β (-x) = -toFld β x := by
  have hx' := mem_adjoin_of_mem_ZB hx
  apply Subtype.ext
  rw [coe_toFld (neg_mem hx'), IntermediateField.coe_neg, coe_toFld hx']

theorem toFld_intCast (n : ℤ) : toFld β (n : ℝ) = (n : Fld β) := by
  apply Subtype.ext
  rw [coe_toFld (intCast_mem _ n)]
  simp

theorem toFld_beta : toFld β β = gen β := by
  exact toFld_coe (gen β)

theorem toFld_sub {x y : ℝ} (hx : x ∈ ZB β) (hy : y ∈ ZB β) :
    toFld β (x - y) = toFld β x - toFld β y := by
  rw [sub_eq_add_neg, toFld_add hx (neg_mem hy), toFld_neg hy, ← sub_eq_add_neg]

theorem toFld_zero : toFld β 0 = 0 := by
  simpa using toFld_coe (β := β) 0

theorem intl_add {x y : ℝ} (hx : x ∈ ZB β) (hy : y ∈ ZB β) :
    intl β (x + y) = intl β x + intl β y := by
  funext σ
  simp only [intl, Pi.add_apply, toFld_add hx hy, map_add]

theorem intl_sub {x y : ℝ} (hx : x ∈ ZB β) (hy : y ∈ ZB β) :
    intl β (x - y) = intl β x - intl β y := by
  funext σ
  simp only [intl, Pi.sub_apply, toFld_sub hx hy, map_sub]

theorem intl_neg {x : ℝ} (hx : x ∈ ZB β) : intl β (-x) = -intl β x := by
  funext σ
  simp only [intl, Pi.neg_apply, toFld_neg hx, map_neg]

theorem intl_mul {x y : ℝ} (hx : x ∈ ZB β) (hy : y ∈ ZB β) :
    intl β (x * y) = intl β x * intl β y := by
  funext σ
  simp only [intl, Pi.mul_apply, toFld_mul hx hy, map_mul]

@[simp] theorem intl_zero : intl β 0 = 0 := by
  funext σ
  simp only [intl, Pi.zero_apply, toFld_zero, map_zero]

theorem intl_intCast (n : ℤ) : intl β (n : ℝ) = fun _ => (n : ℂ) := by
  funext σ
  simp only [intl, toFld_intCast, map_intCast]

theorem intl_beta : intl β β = fun σ => σ.1 (gen β) := by
  funext σ
  simp only [intl, toFld_beta]

section Pisot

variable [Fact (IsIntegral ℤ β)]

theorem isIntegral_toFld {x : ℝ} (hx : x ∈ ZB β) : IsIntegral ℤ (toFld β x) := by
  refine ZB_induction (p := fun x => IsIntegral ℤ (toFld β x)) ?_ ?_ ?_ ?_ hx
  · rw [toFld_beta]
    exact isIntegral_gen
  · intro n
    rw [toFld_intCast]
    simpa using isIntegral_algebraMap (R := ℤ) (A := Fld β) (x := n)
  · intro x y hx hy px py
    rw [toFld_add hx hy]
    exact px.add py
  · intro x y hx hy px py
    rw [toFld_mul hx hy]
    exact px.mul py

variable (β) in
/-- The contraction factor: the largest modulus of a non-real conjugate of `β`. -/
def rho : ℝ := ⨆ σ : Emb' β, ‖σ.1 (gen β)‖

theorem rho_nonneg : 0 ≤ rho β := by
  exact Real.iSup_nonneg fun _ => norm_nonneg _

theorem le_rho (σ : Emb' β) : ‖σ.1 (gen β)‖ ≤ rho β :=
  le_ciSup (f := fun σ : Emb' β => ‖σ.1 (gen β)‖) (Set.finite_range _).bddAbove σ

theorem rho_lt_one (hP : IsPisot β) : rho β < 1 := by
  rcases isEmpty_or_nonempty (Emb' β) with h | h
  · rw [rho, Real.iSup_of_isEmpty]
    exact one_pos
  · obtain ⟨σ, hσ⟩ := exists_eq_ciSup_of_finite (f := fun σ : Emb' β => ‖σ.1 (gen β)‖)
    rw [rho, ← hσ]
    exact norm_emb_gen_lt_one hP σ.1 σ.2

/-- Multiplication by `β` contracts internal coordinates by the factor `rho β`. -/
theorem norm_intl_mul_le {x : ℝ} (hx : x ∈ ZB β) :
    ‖intl β (β * x)‖ ≤ rho β * ‖intl β x‖ := by
  rw [intl_mul beta_mem_ZB hx, intl_beta]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg rho_nonneg (norm_nonneg _))).2 fun σ => ?_
  show ‖σ.1 (gen β) * intl β x σ‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (le_rho σ) (norm_le_pi_norm (intl β x) σ) (norm_nonneg _) rho_nonneg

theorem norm_intl_pow_mul_le {x : ℝ} (hx : x ∈ ZB β) (n : ℕ) :
    ‖intl β (β ^ n * x)‖ ≤ rho β ^ n * ‖intl β x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : β ^ n * x ∈ ZB β := mul_mem (pow_mem beta_mem_ZB n) hx
    calc ‖intl β (β ^ (n + 1) * x)‖ = ‖intl β (β * (β ^ n * x))‖ := by
          rw [pow_succ', mul_assoc]
      _ ≤ rho β * ‖intl β (β ^ n * x)‖ := norm_intl_mul_le hmem
      _ ≤ rho β * (rho β ^ n * ‖intl β x‖) := mul_le_mul_of_nonneg_left ih rho_nonneg
      _ = rho β ^ (n + 1) * ‖intl β x‖ := by ring

/-- The Meyer property: elements of `ℤ[β]` with bounded real value and bounded internal
coordinates form a finite set. -/
theorem finite_ZB (R C : ℝ) :
    {x : ℝ | x ∈ ZB β ∧ |x| ≤ R ∧ ‖intl β x‖ ≤ C}.Finite := by
  apply Set.Finite.of_finite_image (f := toFld β)
  · refine (finite_integral_bounded (β := β) (max R C)).subset ?_
    rintro _ ⟨x, ⟨hx, hR, hC⟩, rfl⟩
    refine ⟨isIntegral_toFld hx, fun ψ => ?_⟩
    by_cases hψ : ψ = realEmb β
    · subst hψ
      rw [realEmb_apply, coe_toFld (mem_adjoin_of_mem_ZB hx), Complex.norm_real,
        Real.norm_eq_abs]
      exact hR.trans (le_max_left _ _)
    · have := norm_le_pi_norm (intl β x) ⟨ψ, hψ⟩
      exact this.trans (hC.trans (le_max_right _ _))
  · intro x hx y hy hxy
    have h := congrArg Subtype.val hxy
    rwa [coe_toFld (mem_adjoin_of_mem_ZB hx.1), coe_toFld (mem_adjoin_of_mem_ZB hy.1)] at h

/-- A Pisot number that is not an integer has a non-real conjugate. -/
theorem nonempty_emb' (hP : IsPisot β) (hβ : ∀ n : ℤ, β ≠ n) : Nonempty (Emb' β) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hsub : Subsingleton (Emb β) := by
    constructor
    intro a b
    have ha : a = realEmb β := by
      by_contra h
      exact hne.elim ⟨a, h⟩
    have hb : b = realEmb β := by
      by_contra h
      exact hne.elim ⟨b, h⟩
    rw [ha, hb]
  have hcard : Nat.card (Emb β) = 1 := Nat.card_of_subsingleton (realEmb β)
  have hfr : Module.finrank ℚ (Fld β) = 1 := by
    have h1 : Nat.card (Emb β) = Module.finrank ℚ (Fld β) :=
      AlgHom.natCard_of_splits ℚ (Fld β) ℂ (fun _ => IsAlgClosed.splits _)
    rw [← h1, hcard]
  rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff,
    IntermediateField.mem_bot] at hfr
  obtain ⟨q, hq⟩ := hfr
  have hint : IsIntegral ℤ q := by
    have h0 : IsIntegral ℤ ((Algebra.ofId ℚ ℝ).restrictScalars ℤ q) := by
      have := hP.1
      rw [← hq] at this
      exact this
    exact (isIntegral_algHom_iff _ (algebraMap ℚ ℝ).injective).mp h0
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply hβ n
  rw [← hq, ← hn]
  simp

/-- With a non-real conjugate, internal coordinates determine elements of `ℤ[β]`. -/
theorem eq_of_intl_eq [Nonempty (Emb' β)] {x y : ℝ} (hx : x ∈ ZB β) (hy : y ∈ ZB β)
    (h : intl β x = intl β y) : x = y := by
  obtain ⟨σ⟩ := ‹Nonempty (Emb' β)›
  have h1 : σ.1 (toFld β x) = σ.1 (toFld β y) := congrFun h σ
  have h2 : toFld β x = toFld β y := σ.1.toRingHom.injective h1
  have h3 := congrArg Subtype.val h2
  rwa [coe_toFld (mem_adjoin_of_mem_ZB hx), coe_toFld (mem_adjoin_of_mem_ZB hy)] at h3

end Pisot

end

end GelfondSarnak.Barge
