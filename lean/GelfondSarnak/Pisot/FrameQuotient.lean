import GelfondSarnak.Pisot.FrameAlgebra

/-!
# Toward Lemma `c:frame-quotient` (Appendix C, Section `c:frames`)

* `g(U, w) ∈ G` for every minimal image `U` and every word `w` of full type: "Every element of
  `G` is realized by a loop at `V₀`: if `V₀y = U`, the loops `ywc_bz` and `yc_az` realize the
  required quotient" (`toPerm_gAct_mem`).
* `K ≤ G`, and `K` is normalized by `G` (`frameK_le`, `conj_mem_frameK`).
* Modulo `K`, `g(U, w)` depends only on the length and the value of a padded legal word `w`
  (`gAct_congr`): this is the content of (c:quotient-formula) before the additive structure of
  the values is used.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

theorem toPerm_congr {f f' : Q → Q} (h : ∀ x ∈ F.V0, f x = f' x) : F.toPerm f = F.toPerm f' := by
  classical
  have hc : ((∀ x ∈ F.V0, f x ∈ F.V0) ∧ Set.InjOn f (F.V0 : Set Q)) ↔
      ((∀ x ∈ F.V0, f' x ∈ F.V0) ∧ Set.InjOn f' (F.V0 : Set Q)) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => h x hx ▸ h1 x hx, fun x hx y hy hxy => h2 hx hy ?_⟩
      rw [h x hx, h y hy]; exact hxy
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => (h x hx).symm ▸ h1 x hx, fun x hx y hy hxy => h2 hx hy ?_⟩
      rw [← h x hx, ← h y hy]; exact hxy
  by_cases hf : (∀ x ∈ F.V0, f x ∈ F.V0) ∧ Set.InjOn f (F.V0 : Set Q)
  · have hf' := hc.1 hf
    ext x
    rw [F.toPerm_apply hf.1 hf.2, F.toPerm_apply hf'.1 hf'.2, h x x.2]
  · have hf' : ¬ ((∀ x ∈ F.V0, f' x ∈ F.V0) ∧ Set.InjOn f' (F.V0 : Set Q)) := fun h' =>
      hf (hc.2 h')
    unfold toPerm
    split_ifs
    rfl

/-- `V₀·u = U` for a minimal image `U = Q·u`. -/
theorem image_V0_eq {u : List (Fin q)} (huf : EndsFull β u)
    (hU : MinImage N β (N.image Finset.univ u)) : N.image F.V0 u = N.image Finset.univ u := by
  obtain ⟨-, hinj⟩ := minImage_image F.V0_minImage huf.fullLegal
  refine Finset.eq_of_subset_of_card_le (N.image_mono (Finset.subset_univ _) u) ?_
  have h1 : (N.image F.V0 u).card = F.V0.card := Finset.card_image_of_injOn hinj
  rw [h1]
  exact hU.2 F.z F.legal

/-- `g(V₀, w)` is the loop `wz` at `V₀`; it lies in `G`. -/
theorem toPerm_gAct_V0_mem {w : List (Fin q)} (hw : FullLegal β w) :
    F.toPerm (F.gAct F.V0 w) ∈ F.frameGroup := by
  have hz : FullLegal β F.z := F.endsFull.fullLegal
  have hwz := hw.append hz
  have heq : F.toPerm (F.gAct F.V0 w) = F.toPerm (N.run (w ++ F.z)) := by
    refine F.toPerm_congr fun x hx => ?_
    unfold gAct
    rw [F.frameMap_V0 hx, N.run_append]
  rw [heq]
  refine Subgroup.subset_closure ⟨w ++ F.z, hwz.legalLF, hwz.endsFull, ?_, rfl⟩
  obtain ⟨hmin, -⟩ := minImage_image F.V0_minImage hw
  rw [N.image_append, F.image_z_eq hmin]

/-- `g(U, w) ∈ G` for every minimal image `U` and every word `w` of full type. -/
theorem toPerm_gAct_mem {U : Finset Q} (hU : MinImage N β U) {w : List (Fin q)}
    (hw : FullLegal β w) : F.toPerm (F.gAct U w) ∈ F.frameGroup := by
  obtain ⟨⟨u, hu, huf, rfl⟩, hmin⟩ := hU
  have hU : MinImage N β (N.image Finset.univ u) := ⟨⟨u, hu, huf, rfl⟩, hmin⟩
  have hco := F.toPerm_gAct_append F.V0_minImage huf.fullLegal hw
  rw [F.image_V0_eq huf hU] at hco
  have : F.toPerm (F.gAct (N.image Finset.univ u) w) =
      F.toPerm (F.gAct F.V0 (u ++ w)) * (F.toPerm (F.gAct F.V0 u))⁻¹ := by
    rw [hco, mul_inv_cancel_right]
  rw [this]
  exact F.frameGroup.mul_mem (F.toPerm_gAct_V0_mem (huf.fullLegal.append hw))
    (F.frameGroup.inv_mem (F.toPerm_gAct_V0_mem huf.fullLegal))

theorem R_mem (hP : IsPisot β) {U : Finset Q} {wp wm : List (Fin q)}
    (h : Admissible N β U wp wm) : F.R U wp wm ∈ F.frameGroup := by
  obtain ⟨hU, hp, hm, hpp, hpm, -⟩ := h
  exact F.frameGroup.mul_mem (F.toPerm_gAct_mem hU (fullLegal_of_padded hP hp hpp))
    (F.frameGroup.inv_mem (F.toPerm_gAct_mem hU (fullLegal_of_padded hP hm hpm)))

theorem diffs_subset (hP : IsPisot β) : F.diffs ⊆ F.frameGroup := by
  rintro d ⟨U, wp, wm, U', wp', wm', h, h', -, -, rfl⟩
  exact F.frameGroup.mul_mem (F.R_mem hP h) (F.frameGroup.inv_mem (F.R_mem hP h'))

/-- `K ≤ G`. -/
theorem frameK_le (hP : IsPisot β) : F.frameK ≤ F.frameGroup := by
  rw [frameK, Subgroup.closure_le]
  rintro k ⟨σ, hσ, d, hd, rfl⟩
  exact F.frameGroup.mul_mem (F.frameGroup.mul_mem hσ (F.diffs_subset hP hd))
    (F.frameGroup.inv_mem hσ)

/-- `K` is normalized by `G`. -/
theorem conj_mem_frameK {σ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup) {k : Equiv.Perm F.V0}
    (hk : k ∈ F.frameK) : σ * k * σ⁻¹ ∈ F.frameK := by
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨τ, hτ, d, hd, rfl⟩ := hx
    refine Subgroup.subset_closure ⟨σ * τ, F.frameGroup.mul_mem hσ hτ, d, hd, ?_⟩
    group
  | one => simp [F.frameK.one_mem]
  | mul x y _ _ hx hy =>
    have : σ * (x * y) * σ⁻¹ = (σ * x * σ⁻¹) * (σ * y * σ⁻¹) := by group
    rw [this]
    exact F.frameK.mul_mem hx hy
  | inv x _ hx =>
    have : σ * x⁻¹ * σ⁻¹ = (σ * x * σ⁻¹)⁻¹ := by group
    rw [this]
    exact F.frameK.inv_mem hx

/-! ### Dependence on length and value only -/

theorem valLF_replicate_zero (β : ℝ) (l : ℕ) (hq : 0 < q) :
    valLF β (List.replicate l (⟨0, hq⟩ : Fin q)) = 0 := by
  unfold valLF
  refine Finset.sum_eq_zero fun i _ => ?_
  simp

theorem legalLF_replicate_zero (hβ : 0 < β) (hq : 0 < q) (l : ℕ) :
    LegalLF β (List.replicate l (⟨0, hq⟩ : Fin q)) := by
  unfold LegalLF Legal
  rw [List.map_replicate, List.reverse_replicate]
  exact legalFrom_zeros hβ one_pos l

/-- Modulo `K`, `g(V₀, w)` depends only on the length and the value of a padded legal word. -/
theorem gAct_V0_congr (hP : IsPisot β) (hq : 0 < q) {w w' : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) (hw' : LegalLF β w') (hpw' : Padded β w') (hl : w.length = w'.length)
    (hv : valLF β w = valLF β w') :
    F.toPerm (F.gAct F.V0 w) * (F.toPerm (F.gAct F.V0 w'))⁻¹ ∈ F.frameK := by
  have hzl := legalLF_replicate_zero (β := β) (by linarith [hP.2.1]) hq w.length
  have hzp : Padded β (List.replicate w.length (⟨0, hq⟩ : Fin q)) :=
    padded_replicate_zero hq hpw.1
  set Z := List.replicate w.length (⟨0, hq⟩ : Fin q)
  have hd : F.R F.V0 w w' * (F.R F.V0 Z Z)⁻¹ ∈ F.diffs :=
    ⟨F.V0, w, w', F.V0, Z, Z, ⟨F.V0_minImage, hw, hw', hpw, hpw', hl⟩,
      ⟨F.V0_minImage, hzl, hzl, hzp, hzp, rfl⟩, by simp [Z], by rw [hv, sub_self, sub_self],
      rfl⟩
  have hR : F.R F.V0 Z Z = 1 := by unfold R; exact mul_inv_cancel _
  rw [hR, inv_one, mul_one] at hd
  exact Subgroup.subset_closure ⟨1, F.frameGroup.one_mem, _, hd, by simp [R]⟩

/-- Paper, Appendix C, Lemma `c:frame-quotient` (dependence part): for minimal images `U, U'`
and padded legal words `w, w'` of equal length and equal value, `g(U, w) ≡ g(U', w') (mod K)`. -/
theorem gAct_congr (hP : IsPisot β) (hq : 0 < q) {U U' : Finset Q}
    (hU : MinImage N β U) (hU' : MinImage N β U') {w w' : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) (hw' : LegalLF β w') (hpw' : Padded β w') (hl : w.length = w'.length)
    (hv : valLF β w = valLF β w') :
    F.toPerm (F.gAct U w) * (F.toPerm (F.gAct U' w'))⁻¹ ∈ F.frameK := by
  have h1 := F.gAct_mul_inv_mem_frameK hP F.padded hU hw hpw
  have h2 := F.gAct_V0_congr hP hq hw hpw hw' hpw' hl hv
  have h3 := F.gAct_mul_inv_mem_frameK hP F.padded hU' hw' hpw'
  have : F.toPerm (F.gAct U w) * (F.toPerm (F.gAct U' w'))⁻¹ =
      (F.toPerm (F.gAct U w) * (F.toPerm (F.gAct F.V0 w))⁻¹) *
      (F.toPerm (F.gAct F.V0 w) * (F.toPerm (F.gAct F.V0 w'))⁻¹) *
      (F.toPerm (F.gAct U' w') * (F.toPerm (F.gAct F.V0 w'))⁻¹)⁻¹ := by group
  rw [this]
  exact F.frameK.mul_mem (F.frameK.mul_mem h1 h2) (F.frameK.inv_mem h3)

/-! ### The quotient `G/K` -/

instance frameK_normal : (F.frameK.subgroupOf F.frameGroup).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using F.conj_mem_frameK g.2 hn

/-- The quotient `G/K`. -/
abbrev FQ : Type := F.frameGroup ⧸ F.frameK.subgroupOf F.frameGroup

open Classical in
/-- The class modulo `K` of a permutation of `V₀` (`1` outside `G`). -/
def qcls (σ : Equiv.Perm F.V0) : F.FQ :=
  if h : σ ∈ F.frameGroup then (QuotientGroup.mk (⟨σ, h⟩ : F.frameGroup) : F.FQ) else 1

theorem qcls_of_mem {σ : Equiv.Perm F.V0} (h : σ ∈ F.frameGroup) :
    F.qcls σ = (QuotientGroup.mk (⟨σ, h⟩ : F.frameGroup) : F.FQ) := by
  unfold qcls
  split_ifs
  rfl

theorem qcls_mul {σ τ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup) (hτ : τ ∈ F.frameGroup) :
    F.qcls (σ * τ) = F.qcls σ * F.qcls τ := by
  rw [F.qcls_of_mem (F.frameGroup.mul_mem hσ hτ), F.qcls_of_mem hσ, F.qcls_of_mem hτ]
  rfl

theorem qcls_inv {σ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup) :
    F.qcls σ⁻¹ = (F.qcls σ)⁻¹ := by
  rw [F.qcls_of_mem (F.frameGroup.inv_mem hσ), F.qcls_of_mem hσ]
  rfl

theorem qcls_one : F.qcls 1 = 1 := by
  rw [F.qcls_of_mem F.frameGroup.one_mem]
  rfl

theorem qcls_eq_of {σ τ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup) (hτ : τ ∈ F.frameGroup)
    (h : σ * τ⁻¹ ∈ F.frameK) : F.qcls σ = F.qcls τ := by
  rw [F.qcls_of_mem hσ, F.qcls_of_mem hτ, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have e : σ⁻¹ * τ = σ⁻¹ * (σ * τ⁻¹)⁻¹ * σ⁻¹⁻¹ := by group
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [e]
  exact F.conj_mem_frameK (F.frameGroup.inv_mem hσ) (F.frameK.inv_mem h)

theorem qcls_eq_one_iff {σ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup) :
    F.qcls σ = 1 ↔ σ ∈ F.frameK := by
  rw [F.qcls_of_mem hσ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

/-- `g(U, w)` modulo `K`. -/
def cls (U : Finset Q) (w : List (Fin q)) : F.FQ := F.qcls (F.toPerm (F.gAct U w))

/-- The cocycle rule modulo `K`. -/
theorem cls_append {U : Finset Q} (hU : MinImage N β U) {w v : List (Fin q)}
    (hw : FullLegal β w) (hv : FullLegal β v) :
    F.cls U (w ++ v) = F.cls (N.image U w) v * F.cls U w := by
  unfold cls
  rw [F.toPerm_gAct_append hU hw hv,
    F.qcls_mul (F.toPerm_gAct_mem (minImage_image hU hw).1 hv) (F.toPerm_gAct_mem hU hw)]

/-- Modulo `K`, `g(U, w)` depends only on the length and the value of a padded legal word. -/
theorem cls_congr (hP : IsPisot β) (hq : 0 < q) {U U' : Finset Q}
    (hU : MinImage N β U) (hU' : MinImage N β U') {w w' : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) (hw' : LegalLF β w') (hpw' : Padded β w') (hl : w.length = w'.length)
    (hv : valLF β w = valLF β w') : F.cls U w = F.cls U' w' :=
  F.qcls_eq_of (F.toPerm_gAct_mem hU (fullLegal_of_padded hP hw hpw))
    (F.toPerm_gAct_mem hU' (fullLegal_of_padded hP hw' hpw'))
    (F.gAct_congr hP hq hU hU' hw hpw hw' hpw' hl hv)

/-- The defining relations of `K`: for padded legal words, `g(U, w⁺) g(U, w⁻)⁻¹` modulo `K`
depends only on the common length and the physical increment `val_β(w⁺) − val_β(w⁻)`. -/
theorem cls_diff (hP : IsPisot β) {U U' : Finset Q} {wp wm wp' wm' : List (Fin q)}
    (h : Admissible N β U wp wm) (h' : Admissible N β U' wp' wm') (hl : wp.length = wp'.length)
    (hv : valLF β wp - valLF β wm = valLF β wp' - valLF β wm') :
    F.cls U wp * (F.cls U wm)⁻¹ = F.cls U' wp' * (F.cls U' wm')⁻¹ := by
  have hd : F.R U wp wm * (F.R U' wp' wm')⁻¹ ∈ F.frameK :=
    Subgroup.subset_closure ⟨1, F.frameGroup.one_mem, _, ⟨U, wp, wm, U', wp', wm', h, h', hl, hv,
      rfl⟩, by simp⟩
  have heq := F.qcls_eq_of (F.R_mem hP h) (F.R_mem hP h') hd
  obtain ⟨hU, hp, hm, hpp, hpm, -⟩ := h
  obtain ⟨hU', hp', hm', hpp', hpm', -⟩ := h'
  have m1 := F.toPerm_gAct_mem hU (fullLegal_of_padded hP hp hpp)
  have m2 := F.toPerm_gAct_mem hU (fullLegal_of_padded hP hm hpm)
  have m3 := F.toPerm_gAct_mem hU' (fullLegal_of_padded hP hp' hpp')
  have m4 := F.toPerm_gAct_mem hU' (fullLegal_of_padded hP hm' hpm')
  unfold R at heq
  rw [F.qcls_mul m1 (F.frameGroup.inv_mem m2), F.qcls_mul m3 (F.frameGroup.inv_mem m4),
    F.qcls_inv m2, F.qcls_inv m4] at heq
  exact heq

end PisotFrame

end

end GelfondSarnak.Pisot
