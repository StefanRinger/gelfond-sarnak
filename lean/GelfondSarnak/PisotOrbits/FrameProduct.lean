import GelfondSarnak.PisotOrbits.StatementsExtra
import GelfondSarnak.PisotOrbits.PrimesModulus

/-!
# Theorem `c:finite-state-primes` with the literal modulus `M₀ = C_{β,c}D₀`

Paper, Theorem `c:finite-state-primes`: "For the product machine reading `F`, take `D₀` as in
Section c:terminal, and put `M_R = C_{β,c}D₀N_β^R`". The product machine reading a cylinder of
width `h` is the `h`-fold product `cprodMachine h N` of the low-first reading machine `N`.

Frame comparison (`cfp_D0`): a frame `F'` of the product machine (width `h ≥ 1`) with return word
`z` gives a frame `cfpFrame F'` of `N` with the same word; its base image is `V₀`, and the base
image of `F'` is `V₀^h`. The diagonal action `σ ↦ (y ↦ (σ y_j)_j)` is an injective homomorphism
`Perm V₀ → Perm V₀^h` that maps the frame group `G` onto `G'`, the differences onto the
differences and hence `K` onto `K'`; it induces an injective homomorphism `G/K → G'/K'` mapping
`Ξ(z)` to `Ξ'(z)` (the representations `β^E z = val a − val b` do not depend on the machine).
Hence `ord Ξ'(1) = ord Ξ(1)`: the two `D₀` coincide, and the cylinder clause with
`M₀ = C_{β,c} · ord Ξ'(1)` is the one of `cFinStatePrimesModulus_holds` for the frame
`cfpFrame F'`. For width `0` the cylinder sequence is constant, and the clause does not depend
on `M₀ > 0` (`cfp_width_zero`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata

variable {q : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-! ## 1. The product machine -/

/-- The tuples with all entries in `U`. -/
def cfpPi (h : ℕ) (U : Finset Q) : Finset (Fin h → Q) := Fintype.piFinset fun _ => U

omit [Fintype Q] [DecidableEq Q] in
theorem cfp_mem_pi {h : ℕ} {U : Finset Q} {x : Fin h → Q} : x ∈ cfpPi h U ↔ ∀ j, x j ∈ U :=
  Fintype.mem_piFinset

omit [Fintype Q] [DecidableEq Q] in
theorem cfp_run (h : ℕ) (N : Automaton q Q) (w : List (Fin q)) (s : Fin h → Q) :
    (cprodMachine h N).run w s = fun j => N.run w (s j) := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih => rw [Automaton.run_cons, ih]; rfl

omit [Fintype Q] [DecidableEq Q] in
theorem cfp_run_eq (h : ℕ) (N : Automaton q Q) (w : List (Fin q)) :
    (cprodMachine h N).run w = fun s j => N.run w (s j) :=
  funext (cfp_run h N w)

theorem cfp_image (h : ℕ) (N : Automaton q Q) (U : Finset Q) (w : List (Fin q)) :
    (cprodMachine h N).image (cfpPi h U) w = cfpPi h (N.image U w) := by
  ext t
  rw [Automaton.mem_image_iff, cfp_mem_pi]
  constructor
  · rintro ⟨s, hs, rfl⟩ j
    rw [cfp_run]
    exact N.run_mem_image w (cfp_mem_pi.1 hs j)
  · intro ht
    choose s hs hst using fun j => N.mem_image_iff.1 (ht j)
    exact ⟨s, cfp_mem_pi.2 hs, by rw [cfp_run]; funext j; exact hst j⟩

omit [DecidableEq Q] in
theorem cfp_univ (h : ℕ) : (Finset.univ : Finset (Fin h → Q)) = cfpPi h Finset.univ :=
  Fintype.piFinset_univ.symm

theorem cfp_image_univ (h : ℕ) (N : Automaton q Q) (w : List (Fin q)) :
    (cprodMachine h N).image Finset.univ w = cfpPi h (N.image Finset.univ w) := by
  rw [cfp_univ, cfp_image]

omit [Fintype Q] [DecidableEq Q] in
theorem cfp_card (h : ℕ) (U : Finset Q) : (cfpPi h U).card = U.card ^ h := by
  rw [cfpPi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Fintype Q] [DecidableEq Q] in
theorem cfp_pi_inj {h : ℕ} (hh : 0 < h) {U V : Finset Q} (hUV : cfpPi h U = cfpPi h V) :
    U = V := by
  ext x
  constructor
  · intro hx
    have : (fun _ : Fin h => x) ∈ cfpPi h V := by rw [← hUV]; exact cfp_mem_pi.2 fun _ => hx
    exact cfp_mem_pi.1 this ⟨0, hh⟩
  · intro hx
    have : (fun _ : Fin h => x) ∈ cfpPi h U := by rw [hUV]; exact cfp_mem_pi.2 fun _ => hx
    exact cfp_mem_pi.1 this ⟨0, hh⟩

theorem cfp_minImage_iff {h : ℕ} (hh : 0 < h) (N : Automaton q Q) (β : ℝ) (U : Finset Q) :
    MinImage (cprodMachine h N) β (cfpPi h U) ↔ MinImage N β U := by
  constructor
  · rintro ⟨⟨w, hw, hwf, himg⟩, hmin⟩
    refine ⟨⟨w, hw, hwf, cfp_pi_inj hh (by rw [← cfp_image_univ]; exact himg)⟩, fun w' hw' => ?_⟩
    have := hmin w' hw'
    rw [cfp_image_univ, cfp_card, cfp_card] at this
    exact (Nat.pow_le_pow_iff_left hh.ne').1 this
  · rintro ⟨⟨w, hw, hwf, himg⟩, hmin⟩
    refine ⟨⟨w, hw, hwf, by rw [cfp_image_univ, himg]⟩, fun w' hw' => ?_⟩
    rw [cfp_image_univ, cfp_card, cfp_card]
    exact Nat.pow_le_pow_left (hmin w' hw') h

theorem cfp_minImage_pi {h : ℕ} (hh : 0 < h) {N : Automaton q Q} {β : ℝ}
    {U' : Finset (Fin h → Q)} (hU' : MinImage (cprodMachine h N) β U') :
    ∃ U, U' = cfpPi h U ∧ MinImage N β U := by
  have h1 := hU'.1
  obtain ⟨w, -, -, himg⟩ := h1
  have he : U' = cfpPi h (N.image Finset.univ w) := by rw [← himg, cfp_image_univ]
  exact ⟨_, he, (cfp_minImage_iff hh N β _).1 (he ▸ hU')⟩

/-! ## 2. The frame of one component -/

variable {β : ℝ} {h : ℕ} {N : Automaton q Q}

/-- The frame of `N` with the return word of a frame of the product machine. -/
def cfpFrame (hh : 0 < h) (F' : PisotFrame (cprodMachine h N) β) : PisotFrame N β where
  z := F'.z
  legal := F'.legal
  endsFull := F'.endsFull
  minimal := (cfp_minImage_iff hh N β _).1 (by rw [← cfp_image_univ]; exact F'.minimal)
  fixes := fun s hs => by
    have hm : (fun _ : Fin h => s) ∈ (cprodMachine h N).image Finset.univ F'.z := by
      rw [cfp_image_univ]; exact cfp_mem_pi.2 fun _ => hs
    have := congrFun (F'.fixes _ hm) ⟨0, hh⟩
    rw [cfp_run] at this
    exact this
  padded := F'.padded

variable (hh : 0 < h) (F' : PisotFrame (cprodMachine h N) β)

theorem cfp_V0 : F'.V0 = cfpPi h (cfpFrame hh F').V0 := cfp_image_univ h N F'.z

theorem cfp_mem_V0 {x : Fin h → Q} : x ∈ F'.V0 ↔ ∀ j, x j ∈ (cfpFrame hh F').V0 := by
  rw [cfp_V0 hh F', cfp_mem_pi]

/-- The diagonal action on tuples. -/
def cfpDiagFun (σ : Equiv.Perm (cfpFrame hh F').V0) (x : F'.V0) : F'.V0 :=
  ⟨fun j => (σ ⟨x.1 j, (cfp_mem_V0 hh F').1 x.2 j⟩ : Q),
    (cfp_mem_V0 hh F').2 fun _ => (σ _).2⟩

/-- The diagonal action as a permutation of `V₀^h`. -/
def cfpDiagPerm (σ : Equiv.Perm (cfpFrame hh F').V0) : Equiv.Perm F'.V0 where
  toFun := cfpDiagFun hh F' σ
  invFun := cfpDiagFun hh F' σ⁻¹
  left_inv x := Subtype.ext (funext fun j => by simp [cfpDiagFun])
  right_inv x := Subtype.ext (funext fun j => by simp [cfpDiagFun])

/-- The diagonal homomorphism `Perm V₀ → Perm V₀^h`. -/
def cfpDiag : Equiv.Perm (cfpFrame hh F').V0 →* Equiv.Perm F'.V0 where
  toFun := cfpDiagPerm hh F'
  map_one' := Equiv.ext fun _ => Subtype.ext (funext fun _ => rfl)
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext (funext fun _ => rfl)

theorem cfpDiag_apply (σ : Equiv.Perm (cfpFrame hh F').V0) (x : F'.V0) (j : Fin h) :
    ((cfpDiag hh F' σ x : F'.V0) : Fin h → Q) j =
      (σ ⟨x.1 j, (cfp_mem_V0 hh F').1 x.2 j⟩ : Q) := rfl

theorem cfpDiag_injective : Function.Injective (cfpDiag hh F') := by
  intro σ τ hστ
  refine Equiv.ext fun y => Subtype.ext ?_
  have hx : (fun _ : Fin h => (y : Q)) ∈ F'.V0 := (cfp_mem_V0 hh F').2 fun _ => y.2
  exact congrArg (fun π : Equiv.Perm F'.V0 => ((π ⟨_, hx⟩ : F'.V0) : Fin h → Q) ⟨0, hh⟩) hστ

/-- A componentwise map of states gives the diagonal permutation. -/
theorem cfp_toPerm (f : Q → Q) :
    F'.toPerm (fun s j => f (s j)) = cfpDiag hh F' ((cfpFrame hh F').toPerm f) := by
  classical
  set F := cfpFrame hh F' with hF
  by_cases hc : (∀ x ∈ F.V0, f x ∈ F.V0) ∧ Set.InjOn f (F.V0 : Set Q)
  · have h1 : ∀ x ∈ F'.V0, (fun (s : Fin h → Q) j => f (s j)) x ∈ F'.V0 := fun x hx =>
      (cfp_mem_V0 hh F').2 fun j => hc.1 _ ((cfp_mem_V0 hh F').1 hx j)
    have h2 : Set.InjOn (fun (s : Fin h → Q) j => f (s j)) (F'.V0 : Set (Fin h → Q)) := by
      intro x hx y hy hxy
      funext j
      exact hc.2 ((cfp_mem_V0 hh F').1 hx j) ((cfp_mem_V0 hh F').1 hy j) (congrFun hxy j)
    refine Equiv.ext fun x => Subtype.ext (funext fun j => ?_)
    rw [F'.toPerm_apply h1 h2, cfpDiag_apply, F.toPerm_apply hc.1 hc.2]
  · have hc' : ¬ ((∀ x ∈ F'.V0, (fun (s : Fin h → Q) j => f (s j)) x ∈ F'.V0) ∧
        Set.InjOn (fun (s : Fin h → Q) j => f (s j)) (F'.V0 : Set (Fin h → Q))) := by
      rintro ⟨h1, h2⟩
      apply hc
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · have hm : (fun _ : Fin h => x) ∈ F'.V0 := (cfp_mem_V0 hh F').2 fun _ => hx
        exact (cfp_mem_V0 hh F').1 (h1 _ hm) ⟨0, hh⟩
      · have hmx : (fun _ : Fin h => x) ∈ F'.V0 := (cfp_mem_V0 hh F').2 fun _ => hx
        have hmy : (fun _ : Fin h => y) ∈ F'.V0 := (cfp_mem_V0 hh F').2 fun _ => hy
        have := h2 hmx hmy (funext fun _ => hxy)
        exact congrFun this ⟨0, hh⟩
    have e1 : F'.toPerm (fun s j => f (s j)) = 1 := by
      unfold PisotFrame.toPerm; exact dite_eq_right hc'
    have e2 : F.toPerm f = 1 := by
      unfold PisotFrame.toPerm; exact dite_eq_right hc
    rw [e1, e2, map_one]

theorem cfp_image_V0_iff (y : List (Fin q)) :
    (cprodMachine h N).image F'.V0 y = F'.V0 ↔
      N.image (cfpFrame hh F').V0 y = (cfpFrame hh F').V0 := by
  rw [cfp_V0 hh F', cfp_image]
  exact ⟨cfp_pi_inj hh, fun e => by rw [e]⟩

/-- `G' = diag(G)`. -/
theorem cfp_frameGroup : F'.frameGroup = (cfpFrame hh F').frameGroup.map (cfpDiag hh F') := by
  unfold PisotFrame.frameGroup
  rw [MonoidHom.map_closure]
  congr 1
  ext σ'
  constructor
  · rintro ⟨y, hy, hyf, himg, rfl⟩
    refine ⟨(cfpFrame hh F').toPerm (N.run y),
      ⟨y, hy, hyf, (cfp_image_V0_iff hh F' y).1 himg, rfl⟩, ?_⟩
    rw [cfp_run_eq, cfp_toPerm]
  · rintro ⟨σ, ⟨y, hy, hyf, himg, rfl⟩, rfl⟩
    exact ⟨y, hy, hyf, (cfp_image_V0_iff hh F' y).2 himg, by rw [cfp_run_eq, cfp_toPerm]⟩

theorem cfp_gAct {U : Finset Q} (hU : MinImage N β U) (w : List (Fin q)) {y : Fin h → Q}
    (hy : y ∈ F'.V0) :
    F'.gAct (cfpPi h U) w y = fun j => (cfpFrame hh F').gAct U w (y j) := by
  set F := cfpFrame hh F' with hF
  have hU' : MinImage (cprodMachine h N) β (cfpPi h U) := (cfp_minImage_iff hh N β U).2 hU
  obtain ⟨hx1, hx2⟩ := F'.frameMap_spec hU' hy
  have hfm : ∀ j, F'.frameMap (cfpPi h U) y j = F.frameMap U (y j) := by
    intro j
    have hyj : y j ∈ F.V0 := (cfp_mem_V0 hh F').1 hy j
    obtain ⟨h1, h2⟩ := F.frameMap_spec hU hyj
    have hinj := (minImage_image hU F.endsFull.fullLegal).2
    refine hinj (cfp_mem_pi.1 hx1 j) h1 ?_
    rw [h2]
    have := congrFun hx2 j
    rw [cfp_run] at this
    exact this
  have e : F'.gAct (cfpPi h U) w y = (cprodMachine h N).run F'.z
      ((cprodMachine h N).run w (F'.frameMap (cfpPi h U) y)) := rfl
  rw [e, cfp_run, cfp_run]
  funext j
  show N.run F'.z (N.run w (F'.frameMap (cfpPi h U) y j)) =
    N.run F'.z (N.run w (F.frameMap U (y j)))
  rw [hfm j]

theorem cfp_toPerm_gAct {U : Finset Q} (hU : MinImage N β U) (w : List (Fin q)) :
    F'.toPerm (F'.gAct (cfpPi h U) w) =
      cfpDiag hh F' ((cfpFrame hh F').toPerm ((cfpFrame hh F').gAct U w)) := by
  rw [← cfp_toPerm]
  exact F'.toPerm_congr fun y hy => cfp_gAct hh F' hU w hy

theorem cfp_R {U : Finset Q} (hU : MinImage N β U) (wp wm : List (Fin q)) :
    F'.R (cfpPi h U) wp wm = cfpDiag hh F' ((cfpFrame hh F').R U wp wm) := by
  unfold PisotFrame.R
  rw [cfp_toPerm_gAct hh F' hU, cfp_toPerm_gAct hh F' hU, map_mul, map_inv]

/-- The differences of the product frame are the diagonal images of the differences. -/
theorem cfp_diffs : F'.diffs = cfpDiag hh F' '' (cfpFrame hh F').diffs := by
  ext d'
  constructor
  · rintro ⟨U', wp, wm, U'', wp', wm', hA, hA', hlen, hval, rfl⟩
    obtain ⟨U, rfl, hU⟩ := cfp_minImage_pi hh hA.1
    obtain ⟨V, rfl, hV⟩ := cfp_minImage_pi hh hA'.1
    refine ⟨_, ⟨U, wp, wm, V, wp', wm', ⟨hU, hA.2⟩, ⟨hV, hA'.2⟩, hlen, hval, rfl⟩, ?_⟩
    rw [map_mul, map_inv, cfp_R hh F' hU, cfp_R hh F' hV]
  · rintro ⟨d, ⟨U, wp, wm, V, wp', wm', hA, hA', hlen, hval, rfl⟩, rfl⟩
    refine ⟨cfpPi h U, wp, wm, cfpPi h V, wp', wm', ⟨(cfp_minImage_iff hh N β U).2 hA.1, hA.2⟩,
      ⟨(cfp_minImage_iff hh N β V).2 hA'.1, hA'.2⟩, hlen, hval, ?_⟩
    rw [map_mul, map_inv, cfp_R hh F' hA.1, cfp_R hh F' hA'.1]

/-- `K' = diag(K)`. -/
theorem cfp_frameK : F'.frameK = (cfpFrame hh F').frameK.map (cfpDiag hh F') := by
  unfold PisotFrame.frameK
  rw [MonoidHom.map_closure]
  congr 1
  ext k'
  constructor
  · rintro ⟨σ', hσ', d', hd', rfl⟩
    rw [cfp_frameGroup hh F'] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hσ'
    rw [cfp_diffs hh F'] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    exact ⟨σ * d * σ⁻¹, ⟨σ, hσ, d, hd, rfl⟩, by rw [map_mul, map_mul, map_inv]⟩
  · rintro ⟨k, ⟨σ, hσ, d, hd, rfl⟩, rfl⟩
    refine ⟨cfpDiag hh F' σ, ?_, cfpDiag hh F' d, ?_, by rw [map_mul, map_mul, map_inv]⟩
    · rw [cfp_frameGroup hh F']; exact Subgroup.mem_map_of_mem _ hσ
    · rw [cfp_diffs hh F']; exact ⟨d, hd, rfl⟩

/-! ## 3. The quotients `G/K → G'/K'` -/

/-- The diagonal map `G → G'`. -/
def cfpDiagG : (cfpFrame hh F').frameGroup →* F'.frameGroup :=
  ((cfpDiag hh F').comp (cfpFrame hh F').frameGroup.subtype).codRestrict F'.frameGroup
    (fun x => by rw [cfp_frameGroup hh F']; exact Subgroup.mem_map_of_mem _ x.2)

/-- The induced map `G/K → G'/K'`. -/
def cfpPhi : (cfpFrame hh F').FQ →* F'.FQ :=
  QuotientGroup.map _ _ (cfpDiagG hh F') (fun x hx => by
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    rw [Subgroup.mem_subgroupOf] at hx
    show cfpDiag hh F' x.1 ∈ F'.frameK
    rw [cfp_frameK hh F']
    exact Subgroup.mem_map_of_mem _ hx)

theorem cfpPhi_injective : Function.Injective (cfpPhi hh F') := by
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  simp only [cfpPhi, QuotientGroup.map_mk, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf] at ha
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have ha' : cfpDiag hh F' x.1 ∈ F'.frameK := ha
  rw [cfp_frameK hh F'] at ha'
  obtain ⟨k, hk, hkx⟩ := Subgroup.mem_map.1 ha'
  rw [← cfpDiag_injective hh F' hkx]
  exact hk

theorem cfp_qcls (σ : Equiv.Perm (cfpFrame hh F').V0) :
    F'.qcls (cfpDiag hh F' σ) = cfpPhi hh F' ((cfpFrame hh F').qcls σ) := by
  by_cases hσ : σ ∈ (cfpFrame hh F').frameGroup
  · have hσ' : cfpDiag hh F' σ ∈ F'.frameGroup := by
      rw [cfp_frameGroup hh F']; exact Subgroup.mem_map_of_mem _ hσ
    rw [F'.qcls_of_mem hσ', PisotFrame.qcls_of_mem _ hσ]
    rfl
  · have hσ' : cfpDiag hh F' σ ∉ F'.frameGroup := by
      rw [cfp_frameGroup hh F']
      intro hm
      obtain ⟨τ, hτ, he⟩ := Subgroup.mem_map.1 hm
      exact hσ (cfpDiag_injective hh F' he ▸ hτ)
    unfold PisotFrame.qcls
    rw [dite_eq_right hσ, dite_eq_right hσ', map_one]

theorem cfp_cls (w : List (Fin q)) :
    F'.cls F'.V0 w = cfpPhi hh F' ((cfpFrame hh F').cls (cfpFrame hh F').V0 w) := by
  unfold PisotFrame.cls
  have e : F'.toPerm (F'.gAct F'.V0 w) =
      F'.toPerm (F'.gAct (cfpPi h (cfpFrame hh F').V0) w) := by
    rw [← cfp_V0 hh F']
  rw [e, cfp_toPerm_gAct hh F' (cfpFrame hh F').V0_minImage, cfp_qcls]

theorem cfp_A0 (hq : 0 < q) : F'.A0 hq = cfpPhi hh F' ((cfpFrame hh F').A0 hq) := by
  unfold PisotFrame.A0
  rw [cfp_cls, cfp_cls, map_mul, map_inv]

theorem cfp_nrm (hq : 0 < q) (w : List (Fin q)) :
    F'.nrm hq w = cfpPhi hh F' ((cfpFrame hh F').nrm hq w) := by
  unfold PisotFrame.nrm
  rw [cfp_A0, cfp_cls, map_mul, map_inv, map_pow]

theorem cfp_xi (hq : 0 < q) (z : ℝ) : F'.xi hq z = cfpPhi hh F' ((cfpFrame hh F').xi hq z) := by
  unfold PisotFrame.xi
  split_ifs with hz
  · simp only [map_mul, map_inv, map_pow, cfp_A0 hh F', cfp_nrm hh F']
  · rw [map_one]

/-- Paper, c:finite-state-primes: `D₀` of the product machine is `D₀` of its component. -/
theorem cfp_D0 (hq : 0 < q) : F'.D0 hq = (cfpFrame hh F').D0 hq := by
  unfold PisotFrame.D0
  rw [cfp_xi hh F' hq 1]
  exact orderOf_injective _ (cfpPhi_injective hh F') _

/-! ## 4. Width zero: a constant sequence -/

theorem cfp_mean_const (κ : ℂ) {M : ℕ} (hM : 0 < M) (r : ZMod M) :
    cfprmMean (fun _ => κ) M r = κ := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold cfprmMean
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_gt_atTop r.val] with n hn
  unfold progressionMean progressionCount
  have hpos : (((Finset.range n).filter fun m : ℕ => (m : ZMod M) = r).card : ℂ) ≠ 0 := by
    have : 0 < ((Finset.range n).filter fun m : ℕ => (m : ZMod M) = r).card :=
      Finset.card_pos.2
        ⟨r.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, ZMod.natCast_zmod_val r⟩⟩
    exact_mod_cast this.ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

theorem cfp_CR_const (κ : ℂ) (P : Polynomial ℚ) {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    (R b : ℕ) : cfprmCR (fun _ => κ) P M₀ N R b = κ := by
  unfold cfprmCR
  have hM : 0 < cfprmM M₀ N R := Nat.mul_pos hM₀ (pow_pos hN R)
  have hT : 0 < cfprmT P M₀ N R := Nat.mul_pos (Nat.factorial_pos _) hM
  rw [Finset.sum_congr rfl fun u _ => cfp_mean_const κ hM _, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.range (cfprmT P M₀ N R)).filter
      fun u => Nat.Coprime u (cfprmT P M₀ N R)).card = Nat.totient (cfprmT P M₀ N R) := by
    rw [Nat.totient]
    congr 1
    exact Finset.filter_congr fun u _ => Nat.coprime_comm
  rw [hcard]
  have h0 : ((Nat.totient (cfprmT P M₀ N R) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 hT).ne'
  rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]

theorem cfp_cyl_zero (a : ℕ → ℂ) (Φ : (Fin 0 → ℂ) → ℂ) :
    cfprmCyl a Φ = fun _ => cfprmCyl a Φ 0 := by
  funext v
  unfold cfprmCyl
  congr 1
  funext j
  exact j.elim0

/-- For width `0` the cylinder clause does not depend on `M₀ > 0`. -/
theorem cfp_width_zero {a : ℕ → ℂ} {N M₀ M₀' : ℕ} (hN : 0 < N) (hM₀ : 0 < M₀) (hM₀' : 0 < M₀')
    {Φ : (Fin 0 → ℂ) → ℂ} (hcyl : CXStmtPrmCylOneAt a N M₀ 0 Φ) :
    CXStmtPrmCylOneAt a N M₀' 0 Φ := by
  intro hΦ hmeans P hPint hdeg hPnn
  obtain ⟨C, hT, h1, h2, h3, h4⟩ := hcyl hΦ hmeans P hPint hdeg hPnn
  have hc : ∀ M, 0 < M → ∀ R b, cfprmCR (cfprmCyl a Φ) P M N R b = cfprmCyl a Φ 0 := by
    intro M hM R b
    rw [cfp_cyl_zero a Φ]
    exact cfp_CR_const _ P hM hN R b
  have hfun : (fun R b => cfprmCR (cfprmCyl a Φ) P M₀' N R b) =
      fun R b => cfprmCR (cfprmCyl a Φ) P M₀ N R b := by
    funext R b; rw [hc M₀' hM₀', hc M₀ hM₀]
  refine ⟨C, by rw [hfun]; exact hT, fun hN1 R b => ?_, h2, h3, h4⟩
  rw [hc M₀' hM₀', ← hc M₀ hM₀ R b]
  exact h1 hN1 R b

/-! ## 5. The theorem -/

/-- Paper: Theorem `c:finite-state-primes`, literal modulus: "For the product machine reading
`F`, take `D₀` as in Section c:terminal, and put `M_R = C_{β,c}D₀N_β^R`", for every frame of
the product machine `cprodMachine h (lowFirst (creadHigh A dir))`. -/
theorem cFinStatePrimesModulusLiteral_holds : CFinStatePrimesModulusLiteralStatement := by
  intro β _ hP hβZ c hc
  obtain ⟨Cβc, hC, hall⟩ := cFinStatePrimesModulus_holds β hP hβZ c hc
  refine ⟨Cβc, hC, fun S _ _ A o dir z h Φ Fr' => ?_⟩
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · obtain ⟨Fr⟩ := exists_pisotFrame (lowFirst (creadHigh A dir)) β hP.2.1 (g0_spec hP)
      (Nat.succ_pos _)
    exact cfp_width_zero (cfprmNβ_pos hP) (Nat.mul_pos hC (Fr.D0_pos _))
      (Nat.mul_pos hC (Fr'.D0_pos _)) (hall S A o dir z Fr 0 Φ)
  · rw [cfp_D0 hh Fr' (Nat.succ_pos _)]
    exact hall S A o dir z (cfpFrame hh Fr') h Φ

end GelfondSarnak.PisotOrbits
