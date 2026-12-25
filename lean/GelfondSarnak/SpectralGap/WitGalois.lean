import GelfondSarnak.SpectralGap.WitCyclotomic
import GelfondSarnak.SpectralGap.WitOrbitLaw
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Algebraic.Integral

/-!
# The Pisot degree obstruction over a prime cyclotomic field

Paper: e:degree. Let `θ` be a Pisot unit whose minimal polynomial stays irreducible over
`K = ℚ(ζ_ℓ)`. An algebraic `ν` with `ν ν̄ = θ ^ q` cannot be a root of a nonzero polynomial over
`K` of degree below `deg θ`. The proof works in the splitting field `E ⊂ ℂ` of the relevant
rational polynomials with the Galois group `Gal(E/K)` and the ordered-list lemma.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Polynomial IntermediateField Module
open scoped ComplexConjugate

/-- Paper: e:degree. -/
theorem witDegree_obstruction (ℓ : ℕ) (hℓ : ℓ.Prime) (P : ℚ[X]) (hPirr : Irreducible P)
    (hPmon : P.Monic) (θ : ℂ) (hθ : aeval θ P = 0) (hθ1 : 1 < ‖θ‖)
    (hpisot : ∀ α : ℂ, aeval α P = 0 → α ≠ θ → ‖α‖ < 1)
    (hunit : |P.coeff 0| = 1)
    (hirrK : ∀ f : ℂ[X], (∀ n, f.coeff n ∈ witCyc ℓ) → f.eval θ = 0 →
      ∀ α : ℂ, aeval α P = 0 → f.eval α = 0)
    (R : ℂ[X]) (hRK : ∀ n, R.coeff n ∈ witCyc ℓ) (hR0 : R ≠ 0)
    (hRdeg : R.natDegree < P.natDegree)
    (ν : ℂ) (hν : R.eval ν = 0) (q : ℕ) (hq : 1 ≤ q) (hνθ : ν * conj ν = θ ^ q) : False := by
  classical
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have : NeZero ℓ := ⟨hℓ0⟩
  have := witCyc_finite ℓ hℓ0
  -- `ν` is algebraic over `ℚ`
  obtain ⟨R', hR'⟩ := witLift (witCyc ℓ) R hRK
  have hνK : IsAlgebraic (witCyc ℓ) ν := by
    refine ⟨R', fun h => hR0 (by rw [← hR', h, Polynomial.map_zero]), ?_⟩
    rw [← eval_map_algebraMap, hR', hν]
  have hνalg : IsAlgebraic ℚ ν := hνK.restrictScalars ℚ
  have hθ0 : θ ≠ 0 := fun h => by rw [h, norm_zero] at hθ1; linarith
  have hν0 : ν ≠ 0 := by
    intro h
    rw [h, zero_mul] at hνθ
    exact pow_ne_zero q hθ0 hνθ.symm
  -- the splitting field
  set F : ℚ[X] := cyclotomic ℓ ℚ * P * minpoly ℚ ν with hF
  have hF0 : F ≠ 0 := mul_ne_zero (mul_ne_zero (cyclotomic_ne_zero ℓ ℚ) hPirr.ne_zero)
    (minpoly.ne_zero hνalg.isIntegral)
  set E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (F.rootSet ℂ) with hE
  have : IsSplittingField ℚ E F :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ E := IsSplittingField.finiteDimensional E F
  have : Normal ℚ E := Normal.of_isSplittingField F
  have : IsGalois ℚ E := {}
  have hmemE : ∀ x : ℂ, aeval x F = 0 → x ∈ E := fun x hx =>
    IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).mpr ⟨hF0, hx⟩)
  have hPE : ∀ x : ℂ, aeval x P = 0 → x ∈ E := fun x hx => hmemE x (by simp [hF, hx])
  have hζE : witZeta ℓ ∈ E := by
    refine hmemE _ ?_
    have h1 : aeval (witZeta ℓ) (cyclotomic ℓ ℚ) = 0 := by
      rw [← eval_map_algebraMap, map_cyclotomic]
      exact ((witZeta_primitive ℓ hℓ0).isRoot_cyclotomic (Nat.pos_of_ne_zero hℓ0))
    simp [hF, h1]
  have hνE : ν ∈ E := hmemE ν (by simp [hF, minpoly.aeval])
  set cQ : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.toAlgHom).restrictScalars ℚ with hcQ
  have hcQapp : ∀ x, cQ x = conj x := fun x => rfl
  have hconjroot : ∀ (p : ℚ[X]) (x : ℂ), aeval x p = 0 → aeval (conj x) p = 0 := by
    intro p x hx
    rw [← hcQapp, aeval_algHom_apply, hx, map_zero]
  have hνcE : conj ν ∈ E := hmemE _ (by simp [hF, hconjroot _ _ (minpoly.aeval ℚ ν)])
  -- the cyclotomic subfield of `E`
  set ζ' : E := ⟨witZeta ℓ, hζE⟩ with hζ'
  set K' : IntermediateField ℚ E := IntermediateField.adjoin ℚ {ζ'} with hK'
  have hK'map : K'.map E.val = witCyc ℓ := by
    rw [hK', adjoin_map, Set.image_singleton]
    rfl
  set φ : K' →+* ℂ := (algebraMap E ℂ).comp (algebraMap K' E) with hφ
  have hφK : ∀ k : K', φ k ∈ witCyc ℓ := by
    intro k
    rw [← hK'map]
    exact ⟨(k : E), k.2, rfl⟩
  have hevalφ : ∀ (p : K'[X]) (x : E), (p.map φ).eval (x : ℂ) = ((aeval x p : E) : ℂ) := by
    intro p x
    rw [hφ, ← Polynomial.map_map, eval_map, show (x : ℂ) = algebraMap E ℂ x from rfl,
      Polynomial.eval₂_at_apply, eval_map_algebraMap]
    rfl
  have hliftφ : ∀ f : ℂ[X], (∀ n, f.coeff n ∈ witCyc ℓ) → ∃ p : K'[X], p.map φ = f := by
    intro f hf
    have : f ∈ Polynomial.lifts φ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have h1 := hf n
      rw [← hK'map] at h1
      obtain ⟨y, hy, hyc⟩ := h1
      exact ⟨⟨y, hy⟩, hyc⟩
    exact (Polynomial.mem_lifts _).mp this
  -- the Galois group over the cyclotomic subfield
  let G := E ≃ₐ[K'] E
  have hcoe_inj : Function.Injective (fun x : E => (x : ℂ)) := Subtype.val_injective
  set θ' : E := ⟨θ, hPE θ hθ⟩ with hθ'
  set ν' : E := ⟨ν, hνE⟩ with hν'
  set νc' : E := ⟨conj ν, hνcE⟩ with hνc'
  have hcoe_aeval : ∀ (p : ℚ[X]) (x : E), ((aeval x p : E) : ℂ) = aeval (x : ℂ) p :=
    fun p x => (aeval_algHom_apply E.val x p).symm
  have hgQ : ∀ (g : G) (p : ℚ[X]) (x : E), aeval (g x) p = g (aeval x p) := fun g p x =>
    aeval_algHom_apply (g.toAlgHom.restrictScalars ℚ) x p
  have hsmul : ∀ (g : G) (x : E), g • x = g x := fun g x => AlgEquiv.smul_def g x
  have hP0 : ∀ α : ℂ, aeval α P = 0 → α ≠ 0 := by
    intro α hα h0
    rw [h0, aeval_def, eval₂_at_zero] at hα
    have : P.coeff 0 = 0 := (algebraMap ℚ ℂ).injective (by rw [hα, map_zero])
    rw [this, abs_zero] at hunit
    exact zero_ne_one hunit
  -- the orbit of `θ` is the set of all roots of `P`
  set S : Finset ℂ := (P.map (algebraMap ℚ ℂ)).roots.toFinset with hS
  have hmemS : ∀ y : ℂ, y ∈ S ↔ aeval y P = 0 := by
    intro y
    rw [hS, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hPirr.ne_zero),
      IsRoot.def, eval_map_algebraMap]
  have hθorb : (witOrbit (G := G) θ').image (fun x : E => (x : ℂ)) = S := by
    ext y
    rw [Finset.mem_image, hmemS]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hz
      rw [hsmul, ← hcoe_aeval, hgQ, show aeval θ' P = 0 from Subtype.ext (by
        rw [hcoe_aeval, ZeroMemClass.coe_zero]; exact hθ), map_zero]
      simp
    · intro hy
      set y' : E := ⟨y, hPE y hy⟩
      have hint : IsIntegral K' θ' := Algebra.IsIntegral.isIntegral θ'
      have hmin : minpoly K' θ' = minpoly K' y' := by
        refine minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) ?_
          (minpoly.monic hint)
        apply Subtype.ext
        have h1 := hirrK ((minpoly K' θ').map φ) (fun n => by rw [coeff_map]; exact hφK _)
          (by rw [show θ = ((θ' : E) : ℂ) from rfl, hevalφ, minpoly.aeval]; rfl) y hy
        rw [show y = ((y' : E) : ℂ) from rfl, hevalφ] at h1
        simpa using h1
      obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K') (E := E)).mp hmin.symm
      refine ⟨y', Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hg⟩, rfl⟩
  have hSnodup : (P.map (algebraMap ℚ ℂ)).roots.Nodup :=
    nodup_roots (hPirr.separable.map)
  have hScard : S.card = P.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hSnodup,
      ← (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ))).natDegree_eq_card_roots, natDegree_map]
  have hθcard : (witOrbit (G := G) θ').card = P.natDegree := by
    rw [← hScard, ← hθorb, Finset.card_image_of_injective _ hcoe_inj]
  -- the orbit of `ν` lies among the roots of `R`
  obtain ⟨R'', hR''⟩ := hliftφ R hRK
  have hR''ν : aeval ν' R'' = 0 := Subtype.ext (by
    have := hevalφ R'' ν'
    rw [hR''] at this
    rw [← this]; simpa using hν)
  have hνorb : (witOrbit (G := G) ν').image (fun x : E => (x : ℂ)) ⊆ R.roots.toFinset := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hR0, IsRoot.def, ← hR'', hevalφ, hsmul,
      aeval_algHom_apply g, hR''ν, map_zero]
    rfl
  have hνcard : (witOrbit (G := G) ν').card < P.natDegree := by
    rw [← Finset.card_image_of_injective _ hcoe_inj]
    refine lt_of_le_of_lt (Finset.card_le_card hνorb) (lt_of_le_of_lt ?_ hRdeg)
    exact (Multiset.toFinset_card_le _).trans (card_roots' R)
  -- the orbit sum and the count of the orbit of `θ`
  set L : E → ℝ := fun z => Real.log ‖(z : ℂ)‖ with hL
  have hzero : ∑ z ∈ witOrbit (G := G) θ', L z = 0 := by
    have h1 : ∑ z ∈ witOrbit (G := G) θ', L z = ∑ y ∈ S, Real.log ‖y‖ := by
      rw [← hθorb, Finset.sum_image (fun a _ b _ h => hcoe_inj h)]
    rw [h1, ← Real.log_prod (fun y hy => norm_ne_zero_iff.mpr (hP0 y ((hmemS y).mp hy))),
      ← norm_prod]
    have h2 : ∏ y ∈ S, y = (P.map (algebraMap ℚ ℂ)).roots.prod := by
      rw [hS, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hSnodup, Multiset.map_id']
    have h3 := (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ))).coeff_zero_eq_prod_roots_of_monic
      (hPmon.map _)
    rw [coeff_map] at h3
    have h4 : ‖(P.map (algebraMap ℚ ℂ)).roots.prod‖ = 1 := by
      have h5 : ‖(algebraMap ℚ ℂ) (P.coeff 0)‖ = 1 := by
        rw [show (algebraMap ℚ ℂ) (P.coeff 0) = ((P.coeff 0 : ℝ) : ℂ) by simp,
          Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast hunit
      rw [h3, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h5
      exact h5
    rw [h2, h4, Real.log_one]
  have hone : ((witOrbit (G := G) θ').filter fun z => 0 ≤ L z).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨θ', ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hLz⟩
      by_contra hne
      have hzS : (z : ℂ) ∈ S := hθorb ▸ Finset.mem_image_of_mem _ hz
      have hroot := (hmemS _).mp hzS
      have hlt := hpisot _ hroot (fun h => hne (Subtype.ext h))
      have hpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (hP0 _ hroot)
      have := Real.log_neg hpos hlt
      simp only [hL] at hLz
      linarith
    · rintro rfl
      refine ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩, ?_⟩
      exact Real.log_nonneg hθ1.le
  -- complex conjugation restricted to `E`
  set c : E ≃ₐ[ℚ] E := (Complex.conjAe.restrictScalars ℚ).restrictNormal E with hc
  have hcapp : ∀ x : E, ((c x : E) : ℂ) = conj (x : ℂ) := fun x =>
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) E x
  have hcc : ∀ x : E, c (c x) = x := fun x => Subtype.ext (by rw [hcapp, hcapp, Complex.conj_conj])
  have hζinv : c ζ' = ζ'⁻¹ := by
    apply Subtype.ext
    rw [hcapp, IntermediateField.coe_inv]
    exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
      (witZeta_primitive ℓ hℓ0).pow_eq_one hℓ0)).symm
  have hcK' : ∀ k : E, k ∈ K' → c k ∈ K' := by
    have hle : K'.map (c : E →ₐ[ℚ] E) ≤ K' := by
      rw [hK', adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
      change c ζ' ∈ _
      rw [hζinv]
      exact inv_mem (mem_adjoin_simple_self ℚ ζ')
    intro k hk
    exact hle ⟨k, hk, rfl⟩
  have hπcomm : ∀ (g : G) (k : K'), (c.toRingEquiv.trans (g.toRingEquiv.trans c.toRingEquiv))
      (algebraMap K' E k) = algebraMap K' E k := by
    intro g k
    change c (g (c (k : E))) = (k : E)
    have h1 : g (c (k : E)) = c (k : E) := g.commutes ⟨c k, hcK' _ k.2⟩
    rw [h1, hcc]
  let πf : G → G := fun g => AlgEquiv.ofRingEquiv (hπcomm g)
  have hπapp : ∀ (g : G) (x : E), πf g x = c (g (c x)) := fun g x => rfl
  have hπinv : ∀ g : G, πf (πf g) = g := fun g => AlgEquiv.ext fun x => by
    rw [hπapp, hπapp, hcc, hcc]
  let π : G ≃ G := ⟨πf, πf, hπinv, hπinv⟩
  have hcν : c ν' = νc' := Subtype.ext (by rw [hcapp])
  have hπ : ∀ g : G, L (g • νc') = L (π g • ν') := by
    intro g
    simp only [hL, hsmul]
    change Real.log ‖((g νc' : E) : ℂ)‖ = Real.log ‖((c (g (c ν')) : E) : ℂ)‖
    rw [hcapp, Complex.norm_conj, hcν]
  have hprod : ν' * νc' = θ' ^ q := Subtype.ext (by simpa using hνθ)
  have hν'0 : ν' ≠ 0 := fun h => hν0 (by
    have := congrArg Subtype.val h
    rwa [ZeroMemClass.coe_zero] at this)
  have hνc'0 : νc' ≠ 0 := fun h => hν0 (by
    have := congrArg Subtype.val h
    rw [ZeroMemClass.coe_zero] at this
    exact (map_eq_zero _).mp this)
  have hsum : ∀ g : G, L (g • ν') + L (g • νc') = (q : ℝ) * L (g • θ') := by
    intro g
    simp only [hL, hsmul]
    have h1 : ((g ν' : E) : ℂ) ≠ 0 := by
      intro h; exact hν'0 (g.injective (by rw [map_zero]; exact Subtype.ext h))
    have h2 : ((g νc' : E) : ℂ) ≠ 0 := by
      intro h; exact hνc'0 (g.injective (by rw [map_zero]; exact Subtype.ext h))
    rw [← Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2), ← norm_mul,
      ← IntermediateField.coe_mul, ← map_mul, hprod, map_pow, IntermediateField.coe_pow,
      norm_pow, Real.log_pow]
  have hfinal := witDegree_abstract ν' νc' θ' L (q : ℝ) (by exact_mod_cast hq) π hπ hsum hzero
    hone
  omega

end GelfondSarnak.Spectral
