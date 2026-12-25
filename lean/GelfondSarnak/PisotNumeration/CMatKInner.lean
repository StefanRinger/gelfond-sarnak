import GelfondSarnak.PisotNumeration.CMatKChoose
import GelfondSarnak.PisotNumeration.CCubeLHits
import GelfondSarnak.PisotNumeration.CCubeLInner
import GelfondSarnak.PisotNumeration.CMatKFramed
import GelfondSarnak.PisotNumeration.CMatInner
import GelfondSarnak.PisotNumeration.CMatAlg
import GelfondSarnak.PisotNumeration.CCubeLElemAux

/-!
# Regular bases and resets around the bands (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: off a set of small measure,
every factor point is read below a marker (`CMatKReg`, from `ccubeK_vertex_marker`) and its
word contains the reset `0^{g₀} z` below the bands and above them (separated trials of the reset
success set, `ccubeL_hits`).

* `cmatK_region_reset`: a reset read on all codings lies in the letters of a region.
* `cmatK_reg_set`: the markers at all factor points.
* `cmatK_reset_set`: the resets at all factor points in two regions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cmatK_pt_trans {ι : Type*} {pt : CTorV β → ι → CTorV β}
    (hpt : ∀ x t i, pt (x + t) i = pt x i + t) (x : CTorV β) (i : ι) : pt x i = x + pt 0 i := by
  have := hpt 0 x i
  rw [zero_add] at this
  rw [this, add_comm]

/-- A pattern read on all codings determines the common digits. -/
theorem cmatK_dig_of_has (hP : IsPisot β) {z : CTorV β} {n q : ℕ} {X : List ℕ}
    (hq : q + X.length ≤ n) (hhas : ∀ w ∈ ccubeWords n z, CCubeHas q X w) :
    ∀ j < X.length, ccubeDig (ccubeWords n z) (q + j) = ccubeAt X j := by
  intro j hj
  refine ccubeDig_eq (ccubeK_codings_exist hP _ _) fun w hw => ?_
  have hl : w.length = n := (ccube_mem_words_iff.1 hw).1.1
  exact (ccube_has_iff (by omega)).1 (hhas w hw) j hj

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- Paper: c:matrix-cube (a reset read on all codings lies in the letters of a region). -/
theorem cmatK_region_reset (hP : IsPisot β) (F : PisotFrame Nm β) {z : CTorV β}
    {n lo len q : ℕ} {X : List ℕ} (hX : cmatLetters β X = cmatReset F)
    (hhas : ∀ w ∈ ccubeWords n z, CCubeHas q X w)
    (hlo : lo ≤ q) (hhi : q + X.length ≤ lo + len) (hn : lo + len ≤ n) :
    ∃ L₁ L₂ : List (Dig β),
      cmatKLF β (ccubeDig (ccubeWords n z)) lo len = L₁ ++ cmatReset F ++ L₂ := by
  have hpat : cmatKLF β (ccubeDig (ccubeWords n z)) q X.length = cmatLetters β X :=
    cmatK_LF_pattern (cmatK_dig_of_has hP (by omega) hhas)
  rw [cmatK_LF_split3 (ccubeDig (ccubeWords n z)) hlo (le_add_right le_rfl) hhi,
    Nat.add_sub_cancel_left, hpat, hX]
  exact ⟨_, _, rfl⟩

/-- Paper: c:matrix-cube (regular bases at all factor points). -/
theorem cmatK_reg_set {ι : Type} [Fintype ι] {pt : CTorV β → ι → CTorV β}
    (hpt : ∀ x t i, pt (x + t) i = pt x i + t) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} {W : ℕ} {Dsum : ℝ} {L : ℕ} (e : Fin L → ℕ)
    (Ev : Set (CTorV β)) (B : ENNReal) (hEv : MeasurableSet Ev) (hB : volume Ev ≤ B)
    (hread : ∀ z ∉ Ev, ∃ j : Fin L, ∃ yy ∈ ctorBox a (ε / 2),
      (ctorA β)^[0 + e j] z = ctorProj yy ∧
      ∀ i, i ≤ 2 * W - (0 + e j + J₀) → (betaMap β)^[i] (ccubeKRem β J₀ c₀ yy) ≠ 0)
    (hdepth : ∀ j, e j + J₀ ≤ W ∧ ∀ k, β ^ (e j) * Dsum * |eta β k| < ε / 2) :
    ∃ E : Set (CTorV β), MeasurableSet E ∧ volume E ≤ (Fintype.card ι : ENNReal) * B ∧
      ∀ x ∉ E, CMatKReg β J₀ a ε c₀ (2 * W) W Dsum (pt x) := by
  classical
  refine ⟨⋃ i, (· + pt 0 i) ⁻¹' Ev, MeasurableSet.iUnion fun i => (measurable_add_const _) hEv,
    ?_, fun x hx i => ?_⟩
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    have h1 : ∀ i, volume ((· + pt 0 i) ⁻¹' Ev) ≤ B := fun i => by
      rw [measure_preimage_add_right]; exact hB
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hz : pt x i ∉ Ev := by
      intro h
      refine hx (Set.mem_iUnion.2 ⟨i, ?_⟩)
      simp only [Set.mem_preimage]
      rwa [← cmatK_pt_trans hpt]
    obtain ⟨j, yy, hyy, hA, hrem⟩ := hread _ hz
    obtain ⟨hd1, hd2⟩ := hdepth j
    refine ⟨e j, yy, hd1, by omega, hyy, by rwa [zero_add] at hA, ?_, hd2⟩
    have := hrem (2 * W - (0 + e j + J₀)) le_rfl
    rwa [zero_add] at this

/-- Paper: c:matrix-cube (resets at all factor points in two regions). -/
theorem cmatK_reset_set (hP : IsPisot β) {ι : Type*} [Fintype ι] {pt : CTorV β → ι → CTorV β}
    (hpt : ∀ x t i, pt (x + t) i = pt x i + t) {O : Set (CTorV β)} (hOm : MeasurableSet O)
    {X : List ℕ} {n₀ : ℕ}
    (hO : ∀ p ∈ O, ∃ q, q + X.length ≤ n₀ ∧ ∀ w ∈ ccubeWords n₀ p, CCubeHas q X w)
    (lo₁ lo₂ U n : ℕ) (h₁ : lo₁ + U / 4 + n₀ ≤ n) (h₂ : lo₂ + U / 4 + n₀ ≤ n) {B : ENNReal}
    (hB : ∀ m, volume {q : CTorV β | ∀ k : ℕ, k ≤ U / 4 → (ctorA β)^[m + k] q ∉ O} ≤ B) :
    ∃ E : Set (CTorV β), MeasurableSet E ∧ volume E ≤ (Fintype.card ι : ENNReal) * (B + B) ∧
      ∀ x ∉ E, ∀ i,
        (∃ q, lo₁ ≤ q ∧ q + X.length ≤ lo₁ + U / 4 + n₀ ∧
          ∀ w ∈ ccubeWords n (pt x i), CCubeHas q X w) ∧
        (∃ q, lo₂ ≤ q ∧ q + X.length ≤ lo₂ + U / 4 + n₀ ∧
          ∀ w ∈ ccubeWords n (pt x i), CCubeHas q X w) := by
  classical
  set Bd : ℕ → Set (CTorV β) := fun m =>
    {q : CTorV β | ∀ k : ℕ, k ≤ U / 4 → (ctorA β)^[m + k] q ∉ O} with hBd
  have hBdm : ∀ m, MeasurableSet (Bd m) := by
    intro m
    have : Bd m = ⋂ k ∈ Finset.range (U / 4 + 1), ((ctorA β)^[m + k]) ⁻¹' Oᶜ := by
      ext q
      simp only [hBd, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
        Set.mem_compl_iff]
      exact ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ => (ccubeL_iterate_measurable _) hOm.compl
  have hgood : ∀ (lo : ℕ), lo + U / 4 + n₀ ≤ n → ∀ z ∉ Bd lo, ∃ q, lo ≤ q ∧
      q + X.length ≤ lo + U / 4 + n₀ ∧ ∀ w ∈ ccubeWords n z, CCubeHas q X w := by
    intro lo hlo z hz
    simp only [hBd, Set.mem_ofPred_eq, not_forall, not_not] at hz
    obtain ⟨k, hk, hkO⟩ := hz
    obtain ⟨q, hq, hhas⟩ := hO _ hkO
    refine ⟨lo + k + q, by omega, by omega, fun w hw => ?_⟩
    exact ccubeL_has_of_restrict hP (by omega) hq hhas w hw
  refine ⟨⋃ i, (· + pt 0 i) ⁻¹' (Bd lo₁ ∪ Bd lo₂), MeasurableSet.iUnion fun i =>
    (measurable_add_const _) ((hBdm _).union (hBdm _)), ?_, fun x hx i => ?_⟩
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    have h1 : ∀ i, volume ((· + pt 0 i) ⁻¹' (Bd lo₁ ∪ Bd lo₂)) ≤ B + B := fun i => by
      rw [measure_preimage_add_right]
      exact (measure_union_le _ _).trans (add_le_add (hB _) (hB _))
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hz : pt x i ∉ Bd lo₁ ∪ Bd lo₂ := by
      intro h
      refine hx (Set.mem_iUnion.2 ⟨i, ?_⟩)
      simp only [Set.mem_preimage]
      rwa [← cmatK_pt_trans hpt]
    exact ⟨hgood lo₁ h₁ _ fun h => hz (Or.inl h), hgood lo₂ h₂ _ fun h => hz (Or.inr h)⟩

end GelfondSarnak.PisotNumeration

/-!
# The bound at fixed offsets and directions (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube` ("Class averaging" and the last
paragraph), at fixed offsets `c` and directions `y`: off a measurable set `E` of non-regular
bases the cycling through the classes moves the positions exactly (`cmatK_orbit`) and the
integrand is a framed chain (`cmatK_framed`); hence (`cmat_inner_bound`)
`‖∫G‖ ≤ B (1 − ε)^{N₀} + vol E + vol P` where `P` contains the regular bases with fewer than
`N₀` active centres.

* `cmatK_inner`: the bound.
* `cmatK_active_ge`: active centres from the forward reading.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β)

/-- Paper: c:matrix-cube (the bound at fixed offsets and directions). -/
theorem cmatK_inner (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀)
    {ne N W top : ℕ} {b : Fin N → ℕ} {L : CMatKLoc ne} (hL : CMatKLocOK β L)
    (hb : ∀ v : Fin N, b v = top + (N - 1 - v) * L.len) (hWt : W ≤ top)
    (htn : top + N * L.len ≤ 2 * W) {Dab : ℝ}
    (hDab : ∀ s s', |cmatKLD L s' - cmatKLD L s| ≤ Dab)
    (Y : Fin ne → Bool → Bool → List (Dig β)) (hY : ∀ e a b, FullLegal β (Y e a b))
    (hK : F.frameK ≤ Subgroup.closure (Set.range fun e => F.certGen (Y e)))
    (t : Fin ne → List (Dig β)) (ht : ∀ e, FullLegal β (t e))
    (hcomp : ∀ e : Fin ne,
      CMatKComp F (t e) ((List.ofFn fun e => (Y e false false, t e)).drop (e + 1)))
    {Zg Zk : List (Dig β)}
    (hrw : ∀ s, cmatLetters β (L.rword s) = Zg ++ cmatKLay F Y t s ++ cmatReset F ++ Zk)
    (hR : cmatLetters β L.rhf = cmatReset F)
    {r J : ℕ} {hr : 1 ≤ r} {E : Fin r → Option (CMatEntry Q)} {E₀ : CMatEntry Q}
    (hE₀ : E ⟨0, hr⟩ = some E₀) (h₀ : E₀.centred = true)
    (hE : ∀ j, CMatOptOK (β := β) Nm (E j))
    {εc : ℝ} (hεc0 : 0 ≤ εc) (hεc1 : εc ≤ 1)
    (hcon : ∀ (σ : Fin (Fintype.card (CMatKSt ne)) → Equiv.Perm F.V0)
      (τ : Fin (Fintype.card (CMatKSt ne)) → Equiv.Perm (Unit ⊕ CMatKIdx J hr (cmatKSupp E) → F.V0)),
      CMatGen F.frameK σ τ → ∀ v ∈ perpSub (V₂ := Unit ⊕ CMatKIdx J hr (cmatKSupp E) → F.V0) F.frameK,
        ‖(((Fintype.card (CMatKSt ne) : ℕ) : ℂ))⁻¹ • ∑ a, permOp (σ a) (τ a) v‖ ≤ (1 - εc) * ‖v‖)
    (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (Ebad : Set (CTorV β)) (hEbad : MeasurableSet Ebad)
    (hreg : ∀ x ∉ Ebad, CMatKReg β J₀ a ε c₀ (2 * W) W (∑ v, Dab / β ^ b v)
      (cmatKPt (hr := hr) (S := cmatKSupp E) c y x))
    (hlow : ∀ x ∉ Ebad, ∀ i, ∃ L₁ L₂ : List (Dig β),
      cmatKLF β (ccubeDig (ccubeWords (2 * W) (cmatKPt (hr := hr) (S := cmatKSupp E) c y x i)))
        (top + N * L.len) (2 * W - (top + N * L.len)) = L₁ ++ cmatReset F ++ L₂)
    (hhigh : ∀ x ∉ Ebad, ∀ i, ∃ H₁ H₂ : List (Dig β),
      cmatKLF β (ccubeDig (ccubeWords (2 * W) (cmatKPt (hr := hr) (S := cmatKSupp E) c y x i)))
        W (top - W) = H₁ ++ cmatReset F ++ H₂)
    (N₀ : ℕ) (P : Set (CTorV β))
    (hP0 : ∀ x ∉ Ebad, cmatActive (cmatKPos (2 * W) (cmatKPt (hr := hr) (S := cmatKSupp E) c y)
      (cmatKC L) b) x < N₀ → x ∈ P) :
    ‖∫ x, cmatProd F E (cmatCan W) c y x‖ ≤
      cmatB F (Unit ⊕ CMatKIdx J hr (cmatKSupp E)) * (1 - εc) ^ N₀ + (volume Ebad).toReal +
        (volume P).toReal := by
  classical
  have : NeZero (Fintype.card (CMatKSt ne)) := ⟨Fintype.card_ne_zero⟩
  set ι' := CMatKIdx J hr (cmatKSupp E) with hι'
  set pt : CTorV β → Unit ⊕ ι' → CTorV β := fun x => cmatKPt (hr := hr) c y x with hptd
  have hpt : ∀ x t i, pt (x + t) i = pt x i + t := fun x t i => cmatK_pt_add c y x t i
  have hC := cmatK_specOK hL ι'
  obtain ⟨hband, hbd⟩ := cmatK_bands_disj hb
  have hGeq : (fun x => cmatProd F E (cmatCan W) c y x) = fun z =>
      ∏ i, ((cmatEntryVal F (cmatKE E E₀ i) (cmatLetters β (cmatCan W (pt z i))) : ℝ) : ℂ) :=
    funext fun x => cmatK_prod_eq F hE₀ (cmatCan W) c y x
  have hGm : Measurable fun x => cmatProd F E (cmatCan W) c y x :=
    cmatProd_measurable F E (cmatCan_fibre W) measurable_const measurable_id measurable_const
  have hb1 : ∀ v, W ≤ b v := fun v => hWt.trans (hband v).1
  have hb2 : ∀ v, b v + L.len ≤ 2 * W := fun v => (hband v).2.trans htn
  have h := cmat_inner_bound (μ := (volume : Measure (CTorV β)))
    (fun s => measurePreserving_add_right volume s) F.frameK hεc0 hεc1 hcon
    (cmatK_pos_meas hpt (cmatK_uniq hP hL)) hGm (fun x => cmatProd_norm_le F E _ c y x)
    hEbad.compl
    (fun x hx => cmatK_orbit hP hmark hb1 hb2 hbd hDab hC hpt (cmatK_uniq hP hL) (hreg x hx))
    (cmat_B_nonneg F) (fun x hx => by
      rw [hGeq]
      exact cmatK_framed F hP hmark hL hb hWt htn hDab hpt (cmatKE E E₀)
        (cmatK_entry_ok hE₀ hE) h₀ Y hY hK t ht hcomp hrw hR (hreg x hx) (hlow x hx)
        (hhigh x hx)) N₀
  refine h.trans ?_
  rw [compl_compl]
  have hsub : {x | x ∈ Ebadᶜ ∧ cmatActive (cmatKPos (2 * W) pt (cmatKC L) b) x < N₀} ⊆ P :=
    fun x hx => hP0 x hx.1 hx.2
  have h3 : (volume : Measure (CTorV β)).real
      {x | x ∈ Ebadᶜ ∧ cmatActive (cmatKPos (2 * W) pt (cmatKC L) b) x < N₀} ≤
      (volume P).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  simp only [Measure.real] at h3 ⊢
  linarith

omit [Fintype Q] [DecidableEq Q] in
open Classical in
/-- Paper: c:matrix-cube (joint hits of the chart boxes are active centres). -/
theorem cmatK_active_ge (hP : IsPisot β) {ne : ℕ} {L : CMatKLoc ne}
    (hk nk : Option (Fin ne × Fin 3) → ℕ)
    (Ek : Option (Fin ne × Fin 3) → Finset (ℕ × List ℕ × List ℕ))
    (Ok : Option (Fin ne × Fin 3) → Set (CTorV β)) (σk dk : Option (Fin ne × Fin 3) → ℝ)
    (hRk : ∀ k, CMatKRob β (nk k) (Ek k) (Ok k) (σk k) (dk k))
    (hlenk : ∀ k, hk k + nk k ≤ L.len)
    (haltk : ∀ k, ∀ e ∈ Ek k, ∃ a ∈ (cmatKExtC L k).alts, a.1 = hk k + e.1 ∧
      a.2 (cmatKS0 ne) = e.2.1)
    {ξr : Fin (dimP β) → ℝ} {rr : ℝ}
    (hbox : ∀ (q : CTorV β) (m n : ℕ), (ctorA β)^[m] q ∈ ctorProj '' ctorBox ξr rr →
      m + L.len ≤ n → ∀ w ∈ ccubeWords n q, CCubeHas (m + L.rpos) (L.rword (cmatKS0 ne)) w)
    {J : ℕ} {υ : Fin (dimP β) → ℝ} {r₀ : ℝ} (hr₀ : r₀ ≤ rr)
    (hυ : ∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ k, (ctorA β)^[hk k] (ctorProj (ξr + n • υ)) ∈ Ok k)
    (hmargin : ∀ e : Fin (dimP β) → ℝ, (∀ i, |e i| < (J + 1) * r₀) →
      ∀ k i, |(Amul^[hk k] e) i| < σk k)
    {r : ℕ} {hr : 1 ≤ r} {S : Finset (Fin r)}
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) (hc0 : c ⟨0, hr⟩ = 0)
    {N W : ℕ} {b : Fin N → ℕ} (hn : ∀ v, b v + L.len ≤ 2 * W)
    {Lt : ℕ} (g : Fin Lt → Fin N) (hg : Function.Injective g) (m₀ : ℕ) (e : Fin Lt → ℕ)
    (hme : ∀ j, m₀ + e j = b (g j))
    (hS : ∀ j, ∀ j' : Fin r, j'.val ≠ 0 → ∀ n : ℕ, n ≤ J → ∀ k,
      (ctorA β)^[hk k] ((ctorA β)^[b (g j)] (c j') + ctorProj (ξr + n • υ)) ∈ Ok k)
    {δ : ℝ} (N₀ : ℕ) (hN₀ : (N₀ : ℝ) ≤ δ * Lt) (x : CTorV β)
    (hx : cmatActive (cmatKPos (2 * W) (cmatKPt (hr := hr) (S := S) c y) (cmatKC L) b) x < N₀) :
    x ∈ Prod.mk y ⁻¹' ccubeLJointBad β ξr υ r₀ δ m₀ e := by
  classical
  simp only [Set.mem_preimage, ccubeLJointBad, Set.mem_ofPred_eq]
  by_contra hge
  push Not at hge
  have h1 : (N₀ : ℝ) ≤ ((Finset.univ.filter fun j : Fin Lt =>
      (ctorA β)^[m₀ + e j] x ∈ ctorProj '' ctorBox ξr r₀ ∧
      ∀ i, (ctorA β)^[m₀ + e j] (y i) ∈ ctorProj '' ctorBox υ r₀).card : ℝ) := hN₀.trans hge
  have h2 : N₀ ≤ (Finset.univ.filter fun j : Fin Lt =>
      (ctorA β)^[m₀ + e j] x ∈ ctorProj '' ctorBox ξr r₀ ∧
      ∀ i, (ctorA β)^[m₀ + e j] (y i) ∈ ctorProj '' ctorBox υ r₀).card := by
    exact_mod_cast h1
  have h3 : (Finset.univ.filter fun j : Fin Lt =>
      (ctorA β)^[m₀ + e j] x ∈ ctorProj '' ctorBox ξr r₀ ∧
      ∀ i, (ctorA β)^[m₀ + e j] (y i) ∈ ctorProj '' ctorBox υ r₀).card ≤
      cmatActive (cmatKPos (2 * W) (cmatKPt (hr := hr) (S := S) c y) (cmatKC L) b) x := by
    unfold cmatActive
    refine Finset.card_le_card_of_injOn g (fun j hj => ?_) (fun i _ j _ hij => hg hij)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨⟨X, hX, hXe⟩, hyj⟩ := hj
    choose Yv hYv hYe using hyj
    rw [hme j] at hXe hYe
    refine cmatK_pos_ne_none.2 ⟨cmatKS0 ne, ?_⟩
    refine cmatK_fw_vertex hP hk nk Ek Ok σk dk hRk hlenk haltk hbox hr₀ hυ hmargin c y x hc0
      (hn (g j)) (X - ξr) (fun i => by simpa using hX i) ?_ (fun i => Yv i - υ)
      (fun i k => by simpa using hYv i k) (fun i => ?_) (fun j' hj' n hnJ k => ?_)
    · rw [← hXe]; congr 1; abel
    · rw [← hYe i]; congr 1; abel
    · exact hS j j' (fun h' => hj' (Fin.ext h')) n hnJ k
  omega

end GelfondSarnak.PisotNumeration

/-!
# Uniform constants for the final averaging (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: the constants that do not
depend on `W`.

* `cmatK_Dab`: a bound for the displacement differences of the class states.
* `cmatK_Og`: the joint success set `⋂_k A^{-h_k} O_k` of the nonreference conditions.
* `cmatK_contr_unif`: one contraction constant and one frame bound for all supports.
* `cmatK_rev_b`, `cmatK_pow_exp`, `cmatK_idx_card`: elementary facts.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {ne : ℕ}

omit [Fact (IsIntegral ℤ β)] in
theorem cmatK_Dab (L : CMatKLoc ne) :
    ∃ Dab : ℝ, 0 ≤ Dab ∧ ∀ s s', |cmatKLD L s' - cmatKLD L s| ≤ Dab := by
  refine ⟨∑ e, 2 * (|L.dA e| + |L.dT e|), Finset.sum_nonneg fun e _ => by positivity,
    fun s s' => ?_⟩
  unfold cmatKLD
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have h : ∀ u : Bool × Bool, |(if u.1 then L.dA e else 0) + (if u.2 then L.dT e else 0)| ≤
      |L.dA e| + |L.dT e| := by
    intro u
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp
  calc _ ≤ |(if (s' e).1 then L.dA e else 0) + (if (s' e).2 then L.dT e else 0)| +
        |(if (s e).1 then L.dA e else 0) + (if (s e).2 then L.dT e else 0)| := abs_sub _ _
    _ ≤ _ := by linarith [h (s' e), h (s e)]

/-- Paper: c:matrix-cube (the joint success set of the nonreference conditions). -/
theorem cmatK_Og (hP : IsPisot β) {κ : Type*} [Fintype κ] (hk : κ → ℕ)
    (Ok : κ → Set (CTorV β)) (hOk : ∀ k, IsOpen (Ok k)) {a₀ : ℝ}
    (hvol : ∀ k, volume (Ok k)ᶜ ≤ ENNReal.ofReal a₀) :
    IsOpen (⋂ k, ((ctorA β)^[hk k]) ⁻¹' Ok k) ∧
      volume (⋂ k, ((ctorA β)^[hk k]) ⁻¹' Ok k)ᶜ ≤ (Fintype.card κ : ENNReal) * ENNReal.ofReal a₀ := by
  classical
  have hc : ∀ m, Continuous ((ctorA β)^[m]) := fun m => by
    unfold ctorA; exact (ctorEndo_continuous _).iterate m
  refine ⟨isOpen_iInter_of_finite fun k => (hOk k).preimage (hc _), ?_⟩
  rw [Set.compl_iInter]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have h1 : ∀ k, volume ((((ctorA β)^[hk k]) ⁻¹' Ok k)ᶜ) ≤ ENNReal.ofReal a₀ := by
    intro k
    rw [← Set.preimage_compl, (ccubeL_mp hP (hk k)).measure_preimage
      (hOk k).measurableSet.compl.nullMeasurableSet]
    exact hvol k
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:matrix-cube (one contraction constant and one frame bound for all supports). -/
theorem cmatK_contr_unif (F : PisotFrame Nm β) {r : ℕ} (J : ℕ) (hr : 1 ≤ r) {n : ℕ}
    (hn : 0 < n) :
    ∃ εc : ℝ, 0 < εc ∧ εc ≤ 1 ∧ ∃ Bm : ℝ, 0 ≤ Bm ∧ ∀ S : Finset (Fin r),
      cmatB F (Unit ⊕ CMatKIdx J hr S) ≤ Bm ∧
      ∀ (σ : Fin n → Equiv.Perm F.V0) (τ : Fin n → Equiv.Perm (Unit ⊕ CMatKIdx J hr S → F.V0)),
        CMatGen F.frameK σ τ → ∀ v ∈ perpSub (V₂ := Unit ⊕ CMatKIdx J hr S → F.V0) F.frameK,
          ‖((n : ℂ))⁻¹ • ∑ a, permOp (σ a) (τ a) v‖ ≤ (1 - εc) * ‖v‖ := by
  classical
  have hS := fun S : Finset (Fin r) =>
    cmat_class_contraction (V := F.V0) (V₂ := Unit ⊕ CMatKIdx J hr S → F.V0) F.frameK hn
  choose εf hεf hεf2 hconf using hS
  obtain ⟨εc, hεc, hεcl⟩ := cmatK_fin_min (Finset.univ : Finset (Finset (Fin r))) εf
  refine ⟨min εc (1 / 2), lt_min hεc (by norm_num), (min_le_right _ _).trans (by norm_num),
    ∑ S : Finset (Fin r), cmatB F (Unit ⊕ CMatKIdx J hr S),
    Finset.sum_nonneg fun S _ => cmat_B_nonneg F, fun S => ⟨?_, fun σ τ hg v hv => ?_⟩⟩
  · exact Finset.single_le_sum (f := fun S : Finset (Fin r) => cmatB F (Unit ⊕ CMatKIdx J hr S))
      (fun S _ => cmat_B_nonneg F) (Finset.mem_univ S)
  · refine (hconf S σ τ hg v hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := hεcl S (Finset.mem_univ S) (hεf S)
    have := min_le_left εc (1 / 2)
    linarith

omit [Fact (IsIntegral ℤ β)] [Fintype Q] [DecidableEq Q] in
theorem cmatK_idx_card {r : ℕ} (J : ℕ) (hr : 1 ≤ r) (S : Finset (Fin r)) :
    Fintype.card (Unit ⊕ CMatKIdx J hr S) ≤ 1 + 2 ^ J * r := by
  classical
  rw [Fintype.card_sum, Fintype.card_unit]
  have : Fintype.card (CMatKIdx J hr S) ≤ Fintype.card ((Fin J → Bool) × Fin r) :=
    Fintype.card_subtype_le _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

omit [Fact (IsIntegral ℤ β)] in
theorem cmatK_rev_b {N top len : ℕ} {b : Fin N → ℕ}
    (hb : ∀ v : Fin N, b v = top + (N - 1 - v) * len) (v : Fin N) :
    b (Fin.rev v) = top + (v : ℕ) * len := by
  rw [hb, Fin.val_rev]
  congr 2
  have := v.isLt
  omega

omit [Fact (IsIntegral ℤ β)] in
theorem cmatK_pow_exp {εc : ℝ} (h1 : εc ≤ 1) (N₀ : ℕ) :
    (1 - εc) ^ N₀ ≤ Real.exp (-2 * N₀ * (εc / 2)) := by
  have h : 1 - εc ≤ Real.exp (-εc) := by
    have := Real.add_one_le_exp (-εc); linarith
  calc (1 - εc) ^ N₀ ≤ Real.exp (-εc) ^ N₀ := pow_le_pow_left₀ (by linarith) h N₀
    _ = Real.exp (-2 * N₀ * (εc / 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

end GelfondSarnak.PisotNumeration
