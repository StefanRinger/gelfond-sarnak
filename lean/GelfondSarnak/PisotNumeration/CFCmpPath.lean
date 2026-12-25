import GelfondSarnak.PisotNumeration.CFCmpProp
import GelfondSarnak.PisotNumeration.CMatKType

/-!
# Path expansion over triples at the window cuts

Paper, Appendix C, proof of Proposition `c:finite-state-comparison`: "Expand paths over triples
at the window cuts. […] At the retained window of group `g`, a minimal exit uses the centred
entry of Lemma `c:frame-projection` and half the ordinary terminal output. Summing exit states
subtracts exactly the orbit expectation, since the projection commutes with continuations. A
nonminimal exit uses the ordinary entry and the terminal half-difference, precisely the lemma's
nonminimal convention; this includes paths first becoming minimal above the retained window."

* `cfcmpStep`: the triple `(type, image, state)` after a low-first word;
* `cfcmpTriples`: the finite set of triples with a type of reachable caps and `u ∈ U`;
* `cfcmpPathSum`: the nested sum over paths of ordinary entries `1[(a, U, u)·w = t']`;
  `cfcmp_pathSum_eq`: it telescopes to the actual exit triple;
* `cfcmp_entryVal_ord`: ordinary `CMatEntry` values are these indicators;
* `cfcmp_centred_sum`: the centred retained entry, followed by any ordinary path and the
  terminal row `cfcmpTerm` (half the output at a minimal exit, the half-difference otherwise),
  sums to exactly `½ (T − T̄^{orb})` of the whole word.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The triple `(a·w, U·w, δ_w u)` after a low-first word `w`. -/
def cfcmpStep (Nm : Automaton (⌊β⌋₊ + 1) Q) (t : CMatTriple Q) (w : List (Dig β)) :
    CMatTriple Q :=
  ⟨typeAfter β t.a (w.map Fin.val), Nm.image t.U w, Nm.run w t.u⟩

theorem cfcmp_step_nil (t : CMatTriple Q) : cfcmpStep Nm t ([] : List (Dig β)) = t := by
  cases t; simp [cfcmpStep, typeAfter]

theorem cfcmp_step_append (t : CMatTriple Q) (u v : List (Dig β)) :
    cfcmpStep Nm t (u ++ v) = cfcmpStep Nm (cfcmpStep Nm t u) v := by
  simp only [cfcmpStep, List.map_append, cmatK_typeAfter_append, Nm.image_append, Nm.run_append]

open Classical in
/-- The finite set of triples whose type consists of reachable caps and whose state lies in the
image. -/
def cfcmpTriples (hfin : (caps β).Finite) : Finset (CMatTriple Q) :=
  ((((hfin.toFinset.powerset.image fun s : Finset ℝ => (s : Set ℝ)) ×ˢ
      (Finset.univ : Finset (Finset Q))) ×ˢ (Finset.univ : Finset Q)).image
    fun p => (⟨p.1.1, p.1.2, p.2⟩ : CMatTriple Q)).filter fun t => t.u ∈ t.U

theorem cfcmp_mem_triples (hfin : (caps β).Finite) {t : CMatTriple Q} :
    t ∈ cfcmpTriples (Q := Q) hfin ↔ t.a ⊆ caps β ∧ t.u ∈ t.U := by
  classical
  unfold cfcmpTriples
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨⟨a, U⟩, u⟩, hp, rfl⟩, hu⟩
    simp only [Finset.mem_product, Finset.mem_image, Finset.mem_powerset] at hp
    obtain ⟨⟨⟨s, hs, rfl⟩, -⟩, -⟩ := hp
    refine ⟨fun c hc => ?_, hu⟩
    exact (Set.Finite.mem_toFinset hfin).1 (hs (Finset.mem_coe.1 hc))
  · rintro ⟨ha, hu⟩
    refine ⟨⟨⟨⟨t.a, t.U⟩, t.u⟩, ?_, rfl⟩, hu⟩
    simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_image,
      Finset.mem_powerset]
    refine ⟨(hfin.subset ha).toFinset, ?_, by simp⟩
    exact Set.Finite.toFinset_subset_toFinset.mpr ha

theorem cfcmp_step_mem (hfin : (caps β).Finite) {t : CMatTriple Q}
    (ht : t ∈ cfcmpTriples (Q := Q) hfin) (w : List (Dig β)) :
    cfcmpStep Nm t w ∈ cfcmpTriples (Q := Q) hfin := by
  rw [cfcmp_mem_triples] at ht ⊢
  exact ⟨cmatK_typeAfter_sub ht.1 _, Nm.run_mem_image w ht.2⟩

open Classical in
/-- The nested sum over paths of ordinary entries along a list of windows, ending in the
terminal row `Φ`. -/
def cfcmpPathSum (Nm : Automaton (⌊β⌋₊ + 1) Q) (hfin : (caps β).Finite) :
    List (List (Dig β)) → (CMatTriple Q → ℂ) → CMatTriple Q → ℂ
  | [], Φ, t => Φ t
  | w :: ws, Φ, t => ∑ t' ∈ cfcmpTriples (Q := Q) hfin,
      (if cfcmpStep Nm t w = t' then (1 : ℂ) else 0) * cfcmpPathSum Nm hfin ws Φ t'

/-- The ordinary path sum telescopes: exactly the actual path survives. -/
theorem cfcmp_pathSum_eq (hfin : (caps β).Finite) (ws : List (List (Dig β)))
    (Φ : CMatTriple Q → ℂ) {t : CMatTriple Q} (ht : t ∈ cfcmpTriples (Q := Q) hfin) :
    cfcmpPathSum Nm hfin ws Φ t = Φ (cfcmpStep Nm t ws.flatten) := by
  classical
  induction ws generalizing t with
  | nil => simp [cfcmpPathSum, cfcmp_step_nil]
  | cons w ws ih =>
    simp only [cfcmpPathSum]
    rw [Finset.sum_congr rfl fun t' ht' => by rw [ih ht']]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (cfcmp_step_mem hfin ht w), List.flatten_cons,
      cfcmp_step_append]

open Classical in
/-- Ordinary transition entries are the step indicators. -/
theorem cfcmp_entryVal_ord (Fr : PisotFrame Nm β) (t t' : CMatTriple Q) (w : List (Dig β)) :
    (cmatEntryVal Fr ⟨t, t', false⟩ w : ℂ) = if cfcmpStep Nm t w = t' then 1 else 0 := by
  obtain ⟨a', U', u'⟩ := t'
  simp only [cmatEntryVal, cfcmpStep, CMatTriple.mk.injEq, Bool.false_eq_true, false_and,
    ite_false, sub_zero]
  by_cases h1 : typeAfter β t.a (w.map Fin.val) = a' <;>
    by_cases h2 : Nm.image t.U w = U' <;> by_cases h3 : Nm.run w t.u = u' <;> simp [h1, h2, h3]

open Classical in
/-- The terminal row of a path whose retained exit image is minimal (`p`: half the output) or
not (the half-difference). -/
def cfcmpTerm (Fr : PisotFrame Nm β) (wtop : List (Dig β)) (tab : Q → ℂ) (p : Prop)
    (t : CMatTriple Q) : ℂ :=
  if p then (1 / 2 : ℂ) * tab (Nm.run wtop t.u)
  else (1 / 2 : ℂ) * (tab (Nm.run wtop t.u) -
    Fr.orbitAvg (Nm.image t.U wtop) tab (Nm.run wtop t.u))

open Classical in
/-- Paper: proof of c:finite-state-comparison, the retained window. The centred entry from the
input triple `t` (image `Q·w_pre`) through the retained window `w`, followed by ordinary paths
through the windows `ws` and the terminal row (half the output after a minimal exit, the
half-difference after a nonminimal one), sums to `½ (T − T̄^{orb})` of the whole word
`w_pre w ws w_top`. -/
theorem cfcmp_centred_sum (hP : IsPisot β) (Fr : PisotFrame Nm β) (hfin : (caps β).Finite)
    {wpre w wtop : List (Dig β)} (ws : List (List (Dig β)))
    (hleg : LegalLF β (wpre ++ w ++ (ws.flatten ++ wtop)))
    (hpad : Padded β (wpre ++ w ++ (ws.flatten ++ wtop)))
    {t : CMatTriple Q} (ht : t ∈ cfcmpTriples (Q := Q) hfin)
    (htU : t.U = Nm.image Finset.univ wpre) (tab : Q → ℂ) :
    ∑ t' ∈ cfcmpTriples (Q := Q) hfin, (cmatEntryVal Fr ⟨t, t', true⟩ w : ℂ) *
        cfcmpPathSum Nm hfin ws (cfcmpTerm Fr wtop tab (CMatMinImage Fr t'.U)) t' =
      (1 / 2 : ℂ) * (tab (Nm.run (w ++ (ws.flatten ++ wtop)) t.u) -
        Fr.orbitAvg (Nm.image Finset.univ (wpre ++ w ++ (ws.flatten ++ wtop))) tab
          (Nm.run (w ++ (ws.flatten ++ wtop)) t.u)) := by
  have hmemT := (cfcmp_mem_triples hfin).1 ht
  set a' := typeAfter β t.a (w.map Fin.val) with ha'
  set U' := Nm.image t.U w with hU'
  set x := Nm.run w t.u with hx
  have hxU : x ∈ U' := Nm.run_mem_image w hmemT.2
  have ha'c : a' ⊆ caps β := cmatK_typeAfter_sub hmemT.1 _
  have hU'eq : U' = Nm.image Finset.univ (wpre ++ w) := by rw [hU', htU, Nm.image_append]
  -- only the exits with the actual type and image survive
  have hfilt : ∑ t' ∈ cfcmpTriples (Q := Q) hfin, (cmatEntryVal Fr ⟨t, t', true⟩ w : ℂ) *
        cfcmpPathSum Nm hfin ws (cfcmpTerm Fr wtop tab (CMatMinImage Fr t'.U)) t' =
      ∑ t' ∈ (cfcmpTriples (Q := Q) hfin).filter (fun t' => t'.a = a' ∧ t'.U = U'),
        (cmatEntryVal Fr ⟨t, t', true⟩ w : ℂ) *
          cfcmpPathSum Nm hfin ws (cfcmpTerm Fr wtop tab (CMatMinImage Fr t'.U)) t' := by
    refine (Finset.sum_filter_of_ne fun t' _ h => ?_).symm
    by_contra hne
    apply h
    simp only [cmatEntryVal]
    rw [ite_eq_right (fun h => hne ⟨h.1.symm, h.2.symm⟩)]
    simp
  have himg : (cfcmpTriples (Q := Q) hfin).filter (fun t' => t'.a = a' ∧ t'.U = U') =
      U'.image fun u'' => (⟨a', U', u''⟩ : CMatTriple Q) := by
    ext t'
    obtain ⟨a'', U'', u''⟩ := t'
    simp only [Finset.mem_filter, cfcmp_mem_triples, Finset.mem_image, CMatTriple.mk.injEq]
    constructor
    · rintro ⟨⟨-, hu⟩, rfl, rfl⟩; exact ⟨u'', hu, rfl, rfl, rfl⟩
    · rintro ⟨u, hu, rfl, rfl, rfl⟩; exact ⟨⟨ha'c, hu⟩, rfl, rfl⟩
  have hinj : Set.InjOn (fun u'' => (⟨a', U', u''⟩ : CMatTriple Q)) (U' : Set Q) :=
    fun u₁ _ u₂ _ h => by simpa using h
  rw [hfilt, himg, Finset.sum_image hinj]
  have hterm : ∀ u'' ∈ U', (cmatEntryVal Fr ⟨t, ⟨a', U', u''⟩, true⟩ w : ℂ) *
      cfcmpPathSum Nm hfin ws (cfcmpTerm Fr wtop tab (CMatMinImage Fr U')) ⟨a', U', u''⟩ =
      ((if x = u'' then (1 : ℂ) else 0) -
        (if CMatMinImage Fr U' then (cmatCorr Fr u'' x : ℂ) else 0)) *
        cfcmpTerm Fr wtop tab (CMatMinImage Fr U')
          ⟨typeAfter β a' ((ws.flatten).map Fin.val), Nm.image U' ws.flatten,
            Nm.run ws.flatten u''⟩ := by
    intro u'' hu''
    rw [cfcmp_pathSum_eq hfin ws _ ((cfcmp_mem_triples hfin).2 ⟨ha'c, hu''⟩)]
    congr 1
    simp only [cmatEntryVal, true_and]
    rw [ite_eq_left ⟨rfl, rfl⟩]
    push_cast
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm]
  have hwhole : Nm.image Finset.univ (wpre ++ w ++ (ws.flatten ++ wtop)) =
      Nm.image (Nm.image U' ws.flatten) wtop := by
    rw [hU'eq, ← Nm.image_append, ← Nm.image_append, List.append_assoc]
  have hrun : Nm.run (w ++ (ws.flatten ++ wtop)) t.u = Nm.run wtop (Nm.run ws.flatten x) := by
    rw [Nm.run_append, Nm.run_append]
  rw [hrun]
  by_cases hmin : CMatMinImage Fr U'
  · simp only [cfcmpTerm, hmin, ite_true]
    rw [Finset.sum_congr rfl fun u'' _ => by rw [sub_mul]]
    rw [Finset.sum_sub_distrib]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left hxU]
    have hprop := cfcmp_corr_orbitAvg hP Fr (wl := wpre ++ w) (wh := ws.flatten ++ wtop) hleg hpad
      (hU'eq ▸ hmin.2) tab (x := x) (hU'eq ▸ hxU)
    rw [← hU'eq] at hprop
    have hsum : ∑ u'' ∈ U', (cmatCorr Fr u'' x : ℂ) * ((1 / 2 : ℂ) *
        tab (Nm.run wtop (Nm.run ws.flatten u''))) =
        (1 / 2 : ℂ) * Fr.orbitAvg (Nm.image Finset.univ (wpre ++ w ++ (ws.flatten ++ wtop)))
          tab (Nm.run wtop (Nm.run ws.flatten x)) := by
      rw [← Nm.run_append, ← hprop, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u'' _ => ?_
      rw [Nm.run_append]; ring
    rw [hsum]
    ring
  · simp only [cfcmpTerm, hmin, ite_false, sub_zero]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left hxU, hwhole]

end GelfondSarnak.PisotNumeration
