import GelfondSarnak.Pisot.FrameExists

/-!
# Frame algebra (Appendix C, Section `c:frames`, first steps of Lemma `c:frame-quotient`)

For frame data `z`, `V₀ = Q·z` (`PisotFrame`) and a minimal image `U` of type `a₀`:

* padded legal words have full type (`fullLegal_of_padded`);
* `U·z = V₀`, and `δ_z` is injective on `U`; `f_U = (δ_z|_U)^{-1}` (`image_z_eq`,
  `frameMap_mem`, `run_frameMap`, `frameMap_run`);
* for a word `w` of full type, `U·w` is again a minimal image and `δ_w` is injective on `U`
  (`minImage_image`);
* `g(U, w) = δ_z δ_w f_U` is a permutation of `V₀` (`gAct_mapsTo`, `gAct_injOn`);
* the cocycle rule `g(U, wv) = g(Uw, v) g(U, w)` (`toPerm_gAct_append`), `g(U, wz) = g(U, w)` and
  `g(U, zw) = g(V₀, w)` (`toPerm_gAct_append_z`, `toPerm_gAct_z_append`);
* "Thus the action of a padded word is independent of `U`" modulo `K`
  (`gAct_mul_inv_mem_frameK`), from the defining differences of `K` with the words `wz`, `zw`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {q : ℕ} {β : ℝ}

/-! ### Legality of padded words -/

theorem EndsFull.fullLegal {w : List (Fin q)} (h : EndsFull β w) : FullLegal β w := by
  intro c hc
  have : c ∈ typeOf β (w.map Fin.val) := by
    unfold EndsFull at h
    rw [h]
    exact hc
  exact this.2

/-- A legal padded word has full type: its reversal starts with `0^{g₀}`, which resets every cap
to `1` (Lemma `c:cap-reset`). -/
theorem fullLegal_of_padded (hP : IsPisot β) {w : List (Fin q)} (hw : LegalLF β w)
    (hpad : Padded β w) : FullLegal β w := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hlen, hzero⟩ := hpad
  set n := w.length - g0 β with hn
  have hsplit : w = w.take n ++ w.drop n := (List.take_append_drop n w).symm
  have hdrop : (w.drop n).map Fin.val = List.replicate (g0 β) 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [hn]; omega, fun b hb => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
    exact hzero d hd
  have hrev : (w.map Fin.val).reverse =
      List.replicate (g0 β) 0 ++ ((w.take n).map Fin.val).reverse := by
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.reverse_append, hdrop, List.reverse_replicate]
  have hw' := hw
  unfold LegalLF Legal at hw'
  rw [hrev, legalFrom_append] at hw'
  have h1 : capAfter β 1 (List.replicate (g0 β) 0) = 1 := by
    rw [capAfter_zeros hβ.le zero_le_one le_rfl, mul_one]
    exact min_eq_left (one_le_pow₀ hβ.le)
  rw [h1] at hw'
  intro c hc
  obtain ⟨hc0, hc1⟩ := caps_mem hc
  rw [hrev, legalFrom_append]
  refine ⟨legalFrom_zeros (by linarith) hc0 _, ?_⟩
  rw [capAfter_zeros hβ.le hc0.le hc1, min_eq_left (g0_spec hP c hc)]
  exact hw'.2

/-! ### Minimal images -/

variable {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

/-- The image of a minimal image under a word of full type is a minimal image, reached
injectively. -/
theorem minImage_image {U : Finset Q} (hU : MinImage N β U) {w : List (Fin q)}
    (hw : FullLegal β w) : MinImage N β (N.image U w) ∧ Set.InjOn (N.run w) (U : Set Q) := by
  obtain ⟨⟨u, hu, huf, rfl⟩, hmin⟩ := hU
  have huw : FullLegal β (u ++ w) := huf.fullLegal.append hw
  have hcard : (N.image (N.image Finset.univ u) w).card = (N.image Finset.univ u).card := by
    refine le_antisymm (N.image_card_le _ _) ?_
    have := hmin (u ++ w) huw.legalLF
    rwa [N.image_append] at this
  refine ⟨⟨⟨u ++ w, huw.legalLF, huw.endsFull, N.image_append _ _ _⟩, fun w' hw' =>
    hcard ▸ hmin w' hw'⟩, Finset.injOn_of_card_image_eq hcard⟩

namespace PisotFrame

variable (F : PisotFrame N β)

theorem V0_minImage : MinImage N β F.V0 := F.minimal

/-- `U·z = V₀` for every minimal image `U`. -/
theorem image_z_eq {U : Finset Q} (hU : MinImage N β U) : N.image U F.z = F.V0 := by
  have hz : FullLegal β F.z := F.endsFull.fullLegal
  obtain ⟨hmin', hinj⟩ := minImage_image hU hz
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨x, -, rfl⟩ := N.mem_image_iff.1 hy
    exact F.run_z_mem x
  · have h2 : (N.image U F.z).card = U.card := Finset.card_image_of_injOn hinj
    rw [h2]
    obtain ⟨⟨u, hu, -, rfl⟩, -⟩ := hU
    exact F.minimal.2 u hu

theorem frameMap_spec {U : Finset Q} (hU : MinImage N β U) {y : Q} (hy : y ∈ F.V0) :
    F.frameMap U y ∈ U ∧ N.run F.z (F.frameMap U y) = y := by
  have hex : ∃ x ∈ U, N.run F.z x = y := by
    rw [← F.image_z_eq hU] at hy
    exact N.mem_image_iff.1 hy
  unfold frameMap
  split_ifs
  exact hex.choose_spec

theorem frameMap_run {U : Finset Q} (hU : MinImage N β U) {x : Q} (hx : x ∈ U) :
    F.frameMap U (N.run F.z x) = x := by
  have hinj := (minImage_image hU F.endsFull.fullLegal).2
  have hy : N.run F.z x ∈ F.V0 := F.run_z_mem x
  obtain ⟨h1, h2⟩ := F.frameMap_spec hU hy
  exact hinj h1 hx h2

theorem frameMap_V0 {y : Q} (hy : y ∈ F.V0) : F.frameMap F.V0 y = y := by
  have := F.frameMap_run F.V0_minImage hy
  rwa [F.fixes y hy] at this

theorem gAct_mapsTo (U : Finset Q) (w : List (Fin q)) (y : Q) : F.gAct U w y ∈ F.V0 :=
  F.run_z_mem _

theorem gAct_injOn {U : Finset Q} (hU : MinImage N β U) {w : List (Fin q)}
    (hw : FullLegal β w) : Set.InjOn (F.gAct U w) (F.V0 : Set Q) := by
  intro y₁ hy₁ y₂ hy₂ h
  obtain ⟨hmin, hinjw⟩ := minImage_image hU hw
  have hinjz := (minImage_image hmin F.endsFull.fullLegal).2
  obtain ⟨h₁, h₁'⟩ := F.frameMap_spec hU hy₁
  obtain ⟨h₂, h₂'⟩ := F.frameMap_spec hU hy₂
  have e1 := hinjz (N.run_mem_image w h₁) (N.run_mem_image w h₂) h
  have e2 := hinjw h₁ h₂ e1
  rw [← h₁', ← h₂', e2]

theorem toPerm_apply {f : Q → Q} (hmaps : ∀ x ∈ F.V0, f x ∈ F.V0)
    (hinj : Set.InjOn f (F.V0 : Set Q)) (x : F.V0) : ((F.toPerm f x : F.V0) : Q) = f x := by
  classical
  unfold toPerm
  split_ifs with h
  · rfl
  · exact absurd ⟨hmaps, hinj⟩ h

theorem toPerm_gAct_apply {U : Finset Q} (hU : MinImage N β U) {w : List (Fin q)}
    (hw : FullLegal β w) (x : F.V0) : ((F.toPerm (F.gAct U w) x : F.V0) : Q) = F.gAct U w x :=
  F.toPerm_apply (fun y _ => F.gAct_mapsTo U w y) (F.gAct_injOn hU hw) x

/-- The cocycle rule `g(U, wv) = g(Uw, v) g(U, w)`. -/
theorem toPerm_gAct_append {U : Finset Q} (hU : MinImage N β U) {w v : List (Fin q)}
    (hw : FullLegal β w) (hv : FullLegal β v) :
    F.toPerm (F.gAct U (w ++ v)) =
      F.toPerm (F.gAct (N.image U w) v) * F.toPerm (F.gAct U w) := by
  obtain ⟨hmin, -⟩ := minImage_image hU hw
  ext y
  rw [Equiv.Perm.mul_apply, F.toPerm_gAct_apply hU (hw.append hv),
    F.toPerm_gAct_apply hmin hv, F.toPerm_gAct_apply hU hw]
  unfold gAct
  obtain ⟨h₁, -⟩ := F.frameMap_spec hU y.2
  rw [F.frameMap_run hmin (N.run_mem_image w h₁), N.run_append]

/-- `g(U, wz) = g(U, w)`: the return word acts identically on `V₀`. -/
theorem toPerm_gAct_append_z {U : Finset Q} (hU : MinImage N β U) {w : List (Fin q)}
    (hw : FullLegal β w) : F.toPerm (F.gAct U (w ++ F.z)) = F.toPerm (F.gAct U w) := by
  have hz : FullLegal β F.z := F.endsFull.fullLegal
  ext y
  rw [F.toPerm_gAct_apply hU (hw.append hz), F.toPerm_gAct_apply hU hw]
  unfold gAct
  rw [N.run_append, F.fixes _ (F.run_z_mem _)]

/-- `g(U, zw) = g(V₀, w)`. -/
theorem toPerm_gAct_z_append {U : Finset Q} (hU : MinImage N β U) {w : List (Fin q)}
    (hw : FullLegal β w) : F.toPerm (F.gAct U (F.z ++ w)) = F.toPerm (F.gAct F.V0 w) := by
  have hz : FullLegal β F.z := F.endsFull.fullLegal
  ext y
  rw [F.toPerm_gAct_apply hU (hz.append hw), F.toPerm_gAct_apply F.V0_minImage hw]
  unfold gAct
  rw [N.run_append, (F.frameMap_spec hU y.2).2, F.frameMap_V0 y.2]

/-- Paper, Appendix C, proof of Lemma `c:frame-quotient`, first step: modulo `K` the action of
a padded word is independent of the minimal image: `g(U, w) g(V₀, w)^{-1} ∈ K`. -/
theorem gAct_mul_inv_mem_frameK (hP : IsPisot β) (hzpad : Padded β F.z) {U : Finset Q}
    (hU : MinImage N β U) {w : List (Fin q)} (hw : LegalLF β w) (hpad : Padded β w) :
    F.toPerm (F.gAct U w) * (F.toPerm (F.gAct F.V0 w))⁻¹ ∈ F.frameK := by
  have hwf : FullLegal β w := fullLegal_of_padded hP hw hpad
  have hz : FullLegal β F.z := F.endsFull.fullLegal
  have hadm : ∀ U', MinImage N β U' → Admissible N β U' (w ++ F.z) (F.z ++ w) :=
    fun U' hU' => ⟨hU', (hwf.append hz).legalLF, (hz.append hwf).legalLF,
      Padded.append_left hzpad, Padded.append_left hpad, by simp [Nat.add_comm]⟩
  have hR : ∀ U', MinImage N β U' →
      F.R U' (w ++ F.z) (F.z ++ w) = F.toPerm (F.gAct U' w) * (F.toPerm (F.gAct F.V0 w))⁻¹ := by
    intro U' hU'
    unfold R
    rw [F.toPerm_gAct_append_z hU' hwf, F.toPerm_gAct_z_append hU' hwf]
  have hd : F.toPerm (F.gAct U w) * (F.toPerm (F.gAct F.V0 w))⁻¹ ∈ F.diffs := by
    refine ⟨U, w ++ F.z, F.z ++ w, F.V0, w ++ F.z, F.z ++ w, hadm U hU,
      hadm F.V0 F.V0_minImage, rfl, rfl, ?_⟩
    rw [hR U hU, hR F.V0 F.V0_minImage, mul_inv_cancel, inv_one, mul_one]
  exact Subgroup.subset_closure ⟨1, F.frameGroup.one_mem, _, hd, by simp⟩

end PisotFrame

end

end GelfondSarnak.Pisot
