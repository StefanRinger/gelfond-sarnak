import GelfondSarnak.Automata.SlopeFamilyChoice
import GelfondSarnak.Automata.SlopeAssembly
import GelfondSarnak.Automata.TwoSlopeCube

/-!
# Proof of the strict block gap for two slopes (Lemma `b:two-slopes`)

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraphs "Actual block inputs and common
outgoing data", "Isolating the reference vertex" and "Iteration": all comparison families (one
for every oriented colour edge, digit, loop element, position and vertex set, and one carry family
for every digit and loop element) are realized by actual block inputs of one common block length
`b`; all of them have the same outgoing configuration, and the tuples they produce isolate the carry
kernel at the full reference vertex.

* `ResetFrame.slopeBlockStep_input_eq`: common outgoing data of any two family inputs;
* `ResetFrame.exists_robust_threshold`: one scale above which all progression points have robust
  cylinder images;
* `ResetFrame.exists_slopeBlockGapAt`: the strict gap for one automaton and admissible slopes;
* `twoSlopesBlockGap_holds`, `twoSlopesGrid_holds`: `TwoSlopesBlockGap` and
  `TwoSlopesGrid` hold.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- Paper: b:two-slopes. Any two family inputs with their cut, residue and splitting
properties have the same outgoing configuration ("common outgoing data"). -/
theorem slopeBlockStep_input_eq (hq : 2 ≤ q) {a : ℕ} {φ φ' : SlopeFamily q a}
    {c d k k' b v ρ ρ' : ℕ} (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b))
    (hv : v < q ^ (F'.word.length + 1))
    (hcut : F'.SlopeOtherCut φ c d k b v β.val ρ (fun I => (state.2.2.2 I).val))
    (hres : ∀ s, φ.u s % c = k) (hinc : ∀ f i, φ.inc f i < q ^ b)
    (hsplit : F.SlopeMainSplit φ c k (fun I => (state.2.2.1 I).val))
    (hcut' : F'.SlopeOtherCut φ' c d k' b v β.val ρ' (fun I => (state.2.2.2 I).val))
    (hres' : ∀ s, φ'.u s % c = k') (hinc' : ∀ f i, φ'.inc f i < q ^ b)
    (hsplit' : F.SlopeMainSplit φ' c k' (fun I => (state.2.2.1 I).val)) (f s f' s' : Bool) :
    F.slopeBlockStep F' hq c d b state β (φ.input hq c k b (F'.word.length + 1) v f s) =
      F.slopeBlockStep F' hq c d b state β (φ'.input hq c k' b (F'.word.length + 1) v f' s') := by
  have h := F.slopeBlockStep_input F' hq φ state β hcut hres hv hinc hsplit f s
  have h' := F.slopeBlockStep_input F' hq φ' state β hcut' hres' hv hinc' hsplit' f' s'
  dsimp only at h h'
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine Prod.ext (h1.trans h1'.symm) (Prod.ext (h2.trans h2'.symm) (Prod.ext ?_ ?_))
  · funext I
    exact Fin.ext ((h3 I).trans (h3' I).symm)
  · funext I
    exact Fin.ext ((h4 I).trans (h4' I).symm)

/-- Paper: b:two-slopes. One scale above which every point of every progression of the
control geometry has a robust cylinder image. -/
theorem exists_robust_threshold (hq : 2 ≤ q) {ε : ℝ} (geometry : F.ControlGeometry 2 ε) (E : ℝ) :
    ∃ Trob : ℕ, ∀ ell : ℕ, Trob ≤ ell → ∀ (edge : F.OrientedColorEdge ε)
      (i : Fin (geometry.count edge + 1)) (n : ℕ),
      |(n : ℝ) - (q : ℝ) ^ ell * (geometry.start edge + (i.val : ℝ) * geometry.step edge)| ≤ E →
      n < q ^ ell ∧ M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell n) =
        M.image Finset.univ (geometry.word edge i) := by
  have h : ∀ x : (Σ edge : F.OrientedColorEdge ε, Fin (geometry.count edge + 1)), ∃ T : ℕ,
      ∀ ell : ℕ, T ≤ ell → ∀ n : ℕ,
        |(n : ℝ) - (q : ℝ) ^ ell * (geometry.start x.1 + (x.2.val : ℝ) * geometry.step x.1)| ≤ E →
        n < q ^ ell ∧ M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell n) =
          M.image Finset.univ (geometry.word x.1 x.2) := fun x =>
    M.robust_cylinder_image hq (geometry.word x.1 x.2) (geometry.word_minimal x.1 x.2) _
      (geometry.point_mem x.1 x.2) E
  choose Tf hTf using h
  exact ⟨Finset.univ.sup Tf, fun ell hell edge i n hn =>
    hTf ⟨edge, i⟩ ell ((Finset.le_sup (Finset.mem_univ _)).trans hell) n hn⟩

theorem empty_ne_univ_cube : (∅ : CubeVertex 2) ≠ Finset.univ := by
  intro h
  have h0 : (0 : Fin 2) ∈ (Finset.univ : CubeVertex 2) := Finset.mem_univ _
  rw [← h] at h0
  simp at h0

/-- Paper: b:two-slopes. The strict block gap for one automaton: for coprime slopes
`c > d ≥ 1` prime to the base, with `c` prime to the residue gap and `c ≥ 8 q^{|z|}`, some block
length has the property that for every incoming configuration and offset a nonempty set of block
inputs with common outgoing configuration generates the carry kernel at the full vertex. -/
theorem exists_slopeBlockGapAt (hq : 2 ≤ q) {c d : ℕ} (hc : 1 ≤ c) (hdc : d < c)
    (hcq : Nat.Coprime q c) (hdq : Nat.Coprime d q) (hdc' : Nat.Coprime d c)
    (hgap : Nat.Coprime F.residueGap c) (hc8 : 8 * q ^ F.word.length ≤ c) :
    ∃ b, 0 < b ∧ F.SlopeBlockGapAt F hq 2 c d b := by
  have hq0 : 0 < q := by omega
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (8 * (q : ℝ) ^ F.word.length) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨geometry⟩ := F.exists_controlGeometry hq 2 ε
  obtain ⟨Trob, hTrob⟩ := F.exists_robust_threshold hq geometry (5 * ((c : ℝ) + 1))
  obtain ⟨Lmax, hLmax⟩ : ∃ Lmax : ℕ, ∀ σ : F.transitionGroup,
      (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length +
        (F.carryControlWord hq 0 (geometry.loop σ)).length ≤ Lmax :=
    ⟨Finset.univ.sup (fun σ => (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length +
        (F.carryControlWord hq 0 (geometry.loop σ)).length),
      fun σ => Finset.le_sup (f := fun σ => (F.imageControlLeft ⟨0, by omega⟩
        (geometry.loop σ)).length + (F.carryControlWord hq 0 (geometry.loop σ)).length)
        (Finset.mem_univ σ)⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = Trob + F.word.length + 1000 * c + Lmax + F.residueLength c + 1 +
      (F.word.length + 1) := ⟨_, rfl⟩
  refine ⟨b, by omega, ?_⟩
  intro state β
  -- the top digits of the other label
  have hx : lsdWordValue F.word * q < q ^ (F.word.length + 1) := by
    have h := lsdWordValue_lt hq F.word
    have h2 : (lsdWordValue F.word + 1) * q ≤ q ^ F.word.length * q := Nat.mul_le_mul_right q h
    have e : (lsdWordValue F.word + 1) * q = lsdWordValue F.word * q + q := by ring
    rw [pow_succ]
    omega
  obtain ⟨v, hv, hvtop⟩ := exists_top_choice (R := F.word.length + 1) hq hdq
    (β.val / q ^ (b - (F.word.length + 1))) (lsdWordValue F.word * q) hx
  have hrc : ∀ I, (state.2.2.1 I).val ≤ 4 * c := fun I => by
    have h := (state.2.2.1 I).isLt
    unfold slopeCarryBound at h
    omega
  have hrd : ∀ I, (state.2.2.2 I).val ≤ 4 * d := fun I => by
    have h := (state.2.2.2 I).isLt
    unfold slopeCarryBound at h
    omega
  -- the lengths of the low parts
  obtain ⟨ellI, hellI⟩ : ∃ ellI : F.transitionGroup → ℕ, ∀ σ, ellI σ =
      b - ((F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length + F.residueLength c) - 1 -
        (F.word.length + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨ellC, hellC⟩ : ∃ ellC : F.transitionGroup → ℕ, ∀ σ, ellC σ =
      b - ((F.carryControlWord hq 0 (geometry.loop σ)).length + F.residueLength c) - 1 -
        (F.word.length + 1) := ⟨_, fun _ => rfl⟩
  have hIge : ∀ σ, Trob + (F.word.length + 1000 * c) ≤ ellI σ := fun σ => by
    have := hLmax σ; rw [hellI σ]; omega
  have hCge : ∀ σ, F.word.length + 1000 * c ≤ ellC σ := fun σ => by
    have := hLmax σ; rw [hellC σ]; omega
  have hIb : ∀ σ, ellI σ + ((F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length +
      F.residueLength c) + 1 + (F.word.length + 1) = b := fun σ => by
    have := hLmax σ; rw [hellI σ]; omega
  have hCb : ∀ σ, ellC σ + ((F.carryControlWord hq 0 (geometry.loop σ)).length +
      F.residueLength c) + 1 + (F.word.length + 1) = b := fun σ => by
    have := hLmax σ; rw [hellC σ]; omega
  -- the choice of `k` for every family
  have himgok := fun x : (Σ edge : F.OrientedColorEdge ε, Fin q × F.transitionGroup ×
      Fin (geometry.count edge + 1) × CubeVertex 2) =>
    F.image_family_ok hq hc hdc hcq hdc' hgap hc8 hεdef geometry x.1 x.2.1 x.2.2.1
      x.2.2.2.1.val (Nat.lt_succ_iff.mp x.2.2.2.1.isLt) x.2.2.2.2 (ellI x.2.2.1) b
      (le_trans (Nat.le_add_left _ _) (hIge x.2.2.1)) (hIb x.2.2.1)
      (fun i n hn => hTrob (ellI x.2.2.1) (le_trans (Nat.le_add_right _ _) (hIge x.2.2.1))
        x.1 i n hn) β.val v hvtop (fun I => (state.2.2.1 I).val) (fun I => (state.2.2.2 I).val)
      hrc hrd
  choose kI hkI using himgok
  have hcarok := fun y : Fin q × F.transitionGroup =>
    F.carry_family_ok hq hc hdc hcq hdc' hgap hc8 geometry y.1.val y.2 (ellC y.2) b (hCge y.2)
      (hCb y.2) β.val v hvtop (fun I => (state.2.2.1 I).val) (fun I => (state.2.2.2 I).val)
      hrc hrd
  choose kC hkC using hcarok
  -- all families
  let fam : (Σ edge : F.OrientedColorEdge ε, Fin q × F.transitionGroup ×
      Fin (geometry.count edge + 1) × CubeVertex 2) ⊕ (Fin q × F.transitionGroup) →
      SlopeFamily q 2 :=
    Sum.elim (fun x => F.imageFamily hq hc geometry (ellI x.2.2.1) x.1 x.2.1 x.2.2.1
      x.2.2.2.1.val x.2.2.2.2 (kI x))
      (fun y => F.carryFamily hq hc geometry (ellC y.2) y.1.val y.2 (kC y))
  let kk : (Σ edge : F.OrientedColorEdge ε, Fin q × F.transitionGroup ×
      Fin (geometry.count edge + 1) × CubeVertex 2) ⊕ (Fin q × F.transitionGroup) → ℕ :=
    Sum.elim kI kC
  have hfam : ∀ i, (∃ ρ, F.SlopeOtherCut (fam i) c d (kk i) b v β.val ρ
      (fun I => (state.2.2.2 I).val)) ∧ (∀ s, (fam i).u s % c = kk i) ∧
      (∀ f j, (fam i).inc f j < q ^ b) ∧
      F.SlopeMainSplit (fam i) c (kk i) (fun I => (state.2.2.1 I).val) := by
    rintro (x | y)
    · obtain ⟨-, hcut, hres, hinc, hlt, -, -⟩ := hkI x
      refine ⟨hcut, hres, hinc, F.slopeMainSplit_of_lt _ _ ?_ hlt⟩
      intro s V
      have hhead : ∀ V : Image (M := M), F.act V (if s then F.imageControlRight x.2.1
          (geometry.loop x.2.2.1) else F.imageControlLeft ⟨0, by omega⟩
            (geometry.loop x.2.2.1)) = F.baseImage := fun V => by
        have h := F.imageControl_outgoing ⟨0, by omega⟩ x.2.1 (geometry.loop x.2.2.1)
          (geometry.loop_returns x.2.2.1) V
        cases s
        · exact h.1
        · exact h.2
      exact F.act_head_res _ _ hhead (F.isIdentityLoop_residueWord hq c _) V
    · obtain ⟨-, hcut, hres, hinc, hfull, hother⟩ := hkC y
      exact ⟨hcut, hres, hinc, F.slopeMainSplit_carry hq _ _ y.1.val (by omega)
        (geometry.loop y.2) (geometry.loop_returns y.2) _
        (fun s => F.isIdentityLoop_residueWord hq c _) (fun s => rfl) hfull hother⟩
  -- the block inputs
  let ν : ((Σ edge : F.OrientedColorEdge ε, Fin q × F.transitionGroup ×
      Fin (geometry.count edge + 1) × CubeVertex 2) ⊕ (Fin q × F.transitionGroup)) × Bool × Bool →
      CarryInput 2 (q ^ b) := fun ch =>
    (fam ch.1).input hq c (kk ch.1) b (F.word.length + 1) v ch.2.1 ch.2.2
  have hstep : ∀ ch, F.slopeBlockStep F hq c d b state β (ν ch) =
      F.slopeBlockStep F hq c d b state β (ν (Sum.inr (⟨0, hq0⟩, 1), false, false)) := by
    intro ch
    obtain ⟨⟨ρ, hcut⟩, hres, hinc, hsplit⟩ := hfam ch.1
    obtain ⟨⟨ρ', hcut'⟩, hres', hinc', hsplit'⟩ := hfam (Sum.inr (⟨0, hq0⟩, 1))
    exact F.slopeBlockStep_input_eq F hq state β hv hcut hres hinc hsplit hcut' hres' hinc'
      hsplit' _ _ _ _
  -- the low words of the carry families
  obtain ⟨low, hlow⟩ : ∃ low : ℕ → F.transitionGroup → CubeVertex 2 → List (Fin q),
      ∀ j (hj : j < q) σ, low j σ = fun I => fixedLSDWord (q := q) (by omega) (ellC σ)
        ((F.carryFamily hq hc geometry (ellC σ) j σ (kC (⟨j, hj⟩, σ))).low c (kC (⟨j, hj⟩, σ))
          false I (state.2.2.1 I).val - if I = Finset.univ then q ^ ellC σ else 0) :=
    ⟨fun j σ => if hj : j < q then fun I => fixedLSDWord (q := q) (by omega) (ellC σ)
        ((F.carryFamily hq hc geometry (ellC σ) j σ (kC (⟨j, hj⟩, σ))).low c (kC (⟨j, hj⟩, σ))
          false I (state.2.2.1 I).val - if I = Finset.univ then q ^ ellC σ else 0)
      else fun _ => [], fun j hj σ => by simp only [dif_pos hj]⟩
  obtain ⟨flat, hflat⟩ : ∃ flat : ℕ → F.transitionGroup → CubeVertex 2 → List (Fin q),
      ∀ j (hj : j < q) σ, flat j σ = fun I => fixedLSDWord (q := q) (by omega) (ellC σ)
        ((F.carryFamily hq hc geometry (ellC σ) j σ (kC (⟨j, hj⟩, σ))).low c (kC (⟨j, hj⟩, σ))
          true I (state.2.2.1 I).val) :=
    ⟨fun j σ => if hj : j < q then fun I => fixedLSDWord (q := q) (by omega) (ellC σ)
        ((F.carryFamily hq hc geometry (ellC σ) j σ (kC (⟨j, hj⟩, σ))).low c (kC (⟨j, hj⟩, σ))
          true I (state.2.2.1 I).val)
      else fun _ => [], fun j hj σ => by simp only [dif_pos hj]⟩
  refine ⟨Finset.univ.image ν, ⟨_, Finset.mem_image_of_mem ν (Finset.mem_univ
    (Sum.inr (⟨0, hq0⟩, 1), false, false))⟩,
    F.slopeBlockStep F hq c d b state β (ν (Sum.inr (⟨0, hq0⟩, 1), false, false)), ?_, ?_⟩
  · intro ν' hν'
    obtain ⟨ch, -, rfl⟩ := Finset.mem_image.mp hν'
    exact hstep ch
  · refine le_trans ?_ (choiceComparisonGroup_le_finset ν (F.slopeBlockAction F hq c d b state β)
      _ (fun ch => Finset.mem_image_of_mem ν (Finset.mem_univ ch)))
    apply supportedMainKernel_le_of_main
    intro k hk
    have hmem := F.carryKernel_mem_of_slope_tuples hq (by norm_num) hε geometry
      (mainChoiceComparisonGroup (fun ch => F.slopeBlockAction F hq c d b state β (ν ch)))
      (slopePadding hq (F.word.length + 1) (c * v)) state.1 ?_ low flat ?_ ?_ hk
    · convert hmem using 1
      funext J
      by_cases hJ : J = Finset.univ <;> simp [hJ]
    · -- the edge tuples
      intro edge j σ p hp hpn T _
      obtain ⟨-, ⟨ρ, hcut⟩, hres, hinc, hlt, himg, hflt⟩ :=
        hkI ⟨edge, j, σ, ⟨p, Nat.lt_succ_of_le hpn⟩, T⟩
      exact F.slope_image_tuple_mem F hq _ state β hcut hres hv hinc j (geometry.loop σ)
        (geometry.loop_returns σ) σ (geometry.loop_transition σ) _
        (fun s => F.isIdentityLoop_residueWord hq c _) (fun s => rfl) p T (geometry.imageAt edge)
        hlt himg hflt (fun ch => F.slopeBlockAction F hq c d b state β (ν ch))
        (fun f s => (Sum.inl ⟨edge, j, σ, ⟨p, Nat.lt_succ_of_le hpn⟩, T⟩, f, s)) (fun f s => rfl)
    · -- the empty vertex
      intro j _ hjq σ
      simp only [hlow j hjq σ, hflat j hjq σ]
      rw [if_neg empty_ne_univ_cube, Nat.sub_zero]
      congr 1
    · -- the carry tuples
      intro j hj1 hjq σ
      rw [hlow j hjq σ, hflat j hjq σ]
      obtain ⟨-, ⟨ρ, hcut⟩, hres, hinc, hfull, hother⟩ := hkC (⟨j, hjq⟩, σ)
      exact F.slope_carry_tuple_mem F hq _ state β hcut hres hv hinc j (by omega)
        (geometry.loop σ) (geometry.loop_returns σ) _
        (fun s => F.isIdentityLoop_residueWord hq c _) (fun s => rfl) hfull hother
        (fun ch => F.slopeBlockAction F hq c d b state β (ν ch))
        (fun f s => (Sum.inr (⟨j, hjq⟩, σ), f, s)) (fun f s => rfl)

end ResetFrame

/-- Paper: b:two-slopes. The strict loss of a block for two slopes (`a = 2`),
`TwoSlopesBlockGap`, holds: the threshold is `p₀ = residueGap + 8 q^{|z|}`. -/
theorem twoSlopesBlockGap_holds : TwoSlopesBlockGap := by
  intro q hq S _ _ M
  have hq0 : 0 < q := by omega
  refine ⟨(M.resetFrame hq0).residueGap + 8 * q ^ (M.resetFrame hq0).word.length,
    fun c d hdc hd hcq hdq hcd hfac => ?_⟩
  have hc : 1 ≤ c := by omega
  have hc1 : c ≠ 1 := by omega
  obtain ⟨l, hl, hlc⟩ := Nat.exists_prime_and_dvd hc1
  have hlc' : l ≤ c := Nat.le_of_dvd (by omega) hlc
  have hl₀ := hfac l hl hlc
  have hc8 : 8 * q ^ (M.resetFrame hq0).word.length ≤ c := by omega
  have hgap : Nat.Coprime (M.resetFrame hq0).residueGap c := by
    apply Nat.coprime_of_dvd
    intro m hm hmg hmc
    have h1 := hfac m hm hmc
    have h2 : m ≤ (M.resetFrame hq0).residueGap :=
      Nat.le_of_dvd (M.resetFrame hq0).residueGap_pos hmg
    omega
  obtain ⟨b, hb, hgapAt⟩ := (M.resetFrame hq0).exists_slopeBlockGapAt hq hc hdc hcq.symm hdq
    hcd.symm hgap hc8
  exact ⟨b, hb, hgapAt⟩

/-- Paper: b:two-slopes. The cube grid form of Lemma `b:two-slopes` holds. -/
theorem twoSlopesCubeGrid_holds : TwoSlopesCubeGrid :=
  twoSlopesCubeGrid_of_blockGap twoSlopesBlockGap_holds

/-- Paper: b:two-slopes. Lemma `b:two-slopes` (grid form used by Appendix E) holds. -/
theorem twoSlopesGrid_holds : TwoSlopesGrid :=
  twoSlopesGrid_of_cube twoSlopesCubeGrid_holds

end

end GelfondSarnak.Automata
