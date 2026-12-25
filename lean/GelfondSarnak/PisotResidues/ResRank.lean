import GelfondSarnak.PisotResidues.ResShared
import GelfondSarnak.Barge.Main

/-!
# The rank reading (c:rank-resonance)

Paper, proof of Proposition `c:rank-resonance`: "Lemma c:rank-reading with `M₁ = D` gives
`z_G(v) mod D` on success [...] the proof of Proposition c:pisot-resonance applies". For a rank
system under (c:rank-trace) and the marker of Section `c:terminal` (`cTermTerminal_holds`):

* `rr_round_lt_tr`: `rk_round_lt` under (c:rank-trace) from any `i₀` (copy of
  `RankAgree.rk_round_lt` with `i₀`);
* `rres_torus`, `rres_agrees`, `rres_piecewise`: parts (1)–(3) of `ResonanceLaw` for
  `rankReading`;
* `rres_formula`: parts (4) and (5) (failures, `rs_failure`, and the formula
  (c:pisot-resonance-formula), `res_formula_gen`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata GelfondSarnak.Targets
  Finset Polynomial Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:rank-reading (proof, "`u_l < G_l`"), under (c:rank-trace) from `i₀`. Copy of
`rk_round_lt` (`PisotResidues/RankAgree.lean`) with the trace identities from `i₀` on. -/
theorem rr_round_lt_tr (hP : IsPisot β) (mu : ℝ → ℕ) (c : Fld β) (hc : 0 < (c : ℝ))
    (htr : CRankTrace β mu c) {v₀ : ℝ} (hv₀ : 2 * v₀ < 1) :
    ∃ l₂ : ℕ, ∀ l : ℕ, l₂ ≤ l → ∀ r : ℝ, r < 2 * v₀ →
      round ((c : ℝ) * β ^ l * r) < (crankG β mu l : ℤ) := by
  obtain ⟨i₀, htr'⟩ := htr
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hβ
  have ev1 := hpow.eventually_gt_atTop (1 / ((c : ℝ) * (1 - 2 * v₀)))
  have ev2 := (crank_E_tendsto hP c).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨l₂, hl₂⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨max l₂ i₀, fun l hl r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hl₂ l ((le_max_left _ _).trans hl)
  have hGl := crank_G_lower (m := mu) hP c (i₀ := i₀) htr' ((le_max_right _ _).trans hl)
  have hpl : 0 < β ^ l := pow_pos hβ0 l
  have hround := abs_sub_round ((c : ℝ) * β ^ l * r)
  rw [abs_le] at hround
  have h6 : (c : ℝ) * β ^ l * r ≤ (c : ℝ) * β ^ l * (2 * v₀) := by
    have : 0 ≤ (c : ℝ) * β ^ l := by positivity
    exact mul_le_mul_of_nonneg_left hr.le this
  have h7 : 1 < (c : ℝ) * (1 - 2 * v₀) * β ^ l := by
    have hpos : 0 < (c : ℝ) * (1 - 2 * v₀) := mul_pos hc (by linarith)
    rw [div_lt_iff₀ hpos] at h1; linarith
  have e : (c : ℝ) * (1 - 2 * v₀) * β ^ l = (c : ℝ) * β ^ l - (c : ℝ) * β ^ l * (2 * v₀) := by
    ring
  have : ((round ((c : ℝ) * β ^ l * r) : ℤ) : ℝ) < ((crankG β mu l : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-- (1) The rank reading and its success set are functions on the torus. -/
theorem rres_torus (hP : IsPisot β) (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (B : CTermBox β)
    {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β) : ResTorusReading (rankReading β mu bstar c B t₀) := by
  have hD := calg_resonanceD_pos hP
  have hβ0 : β ≠ 0 := by have := hP.2.1; positivity
  intro s w x z
  refine ⟨rank_readZ_int hD hβ0 mu bstar c B ht₀ s w x z, ?_⟩
  show (resMarkers β B (resonanceD β) s w (x + fun k => (z k : ℝ))).Nonempty ↔
    (resMarkers β B (resonanceD β) s w x).Nonempty
  rw [res_succ_int hD]

/-- (2) On success the rank reading of `x_v` is `z_G(v) (mod D)`. -/
theorem rres_agrees (hP : IsPisot β) (mu : ℝ → ℕ) (hmu : ∀ y ∈ caps β, 0 < mu y)
    (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ)) (htr : CRankTrace β mu c)
    (B : CTermBox β) (t₀ v₀ cmin : ℝ) (hv₀ : 0 < v₀) (hcmin : ∀ a ∈ caps β, cmin ≤ a)
    (hv₀c : 2 * v₀ < cmin)
    (hterm : ∃ w₀ : ℕ, ∀ s w : ℕ, w₀ ≤ w → ∀ D : ℕ, 0 < D → ∀ v : ℕ,
      (∀ l : ℕ, l + B.J₀ ≤ cTermR β s w →
        cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v) →
          Yh β ((v : ℝ) / c) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec D B.P
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v)) k : ℝ) *
              β ^ (k : ℕ)) ∧
          rh β ((v : ℝ) / c) l = chartRem β D B.P B.J₀ t₀
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v)) ∧
          v₀ / 2 < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < 2 * v₀ ∧
          ∀ i < l, digitAt β ((v : ℝ) / c) i = dg β (chartRem β D B.P B.J₀ t₀
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v))) (l - 1 - i))) :
    ResAgrees (rankReading β mu bstar (c : ℝ) B t₀) (crankScore β mu bstar) := by
  have hβ : 1 < β := hP.2.1
  have hD := calg_resonanceD_pos hP
  have hv₀1 : 2 * v₀ < 1 := lt_of_lt_of_le hv₀c (hcmin 1 (one_mem_caps β))
  obtain ⟨wT, hwT⟩ := hterm
  obtain ⟨l₁, hl₁⟩ := crank_read hP hmu bstar c hc htr hcmin hv₀ hv₀c
  obtain ⟨l₂, hl₂⟩ := rr_round_lt_tr hP mu c hc htr hv₀1
  intro s
  refine ⟨max wT (max l₁ l₂), fun w hw v hsucc => ?_⟩
  have hwT' : wT ≤ w := (le_max_left _ _).trans hw
  have hl₁w : l₁ ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hl₂w : l₂ ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have hA31 : 1 ≤ cTermA3 β s := Nat.one_le_iff_ne_zero.mpr (by unfold cTermA3; positivity)
  have hl₁A : l₁ ≤ cTermA3 β s * w := hl₁w.trans (Nat.le_mul_of_pos_left w hA31)
  have hl₂A : l₂ ≤ cTermA3 β s * w := hl₂w.trans (Nat.le_mul_of_pos_left w hA31)
  exact rank_readZ_actual hβ mu bstar c hc B t₀ (v₀ := v₀) s w v
    (fun l hl hmk' => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hwT s w hwT' (resonanceD β) hD v l hl hmk'
      exact ⟨h1, h2, h3, h4⟩)
    (fun l hl h2 h3 => hl₁ v l (hl₁A.trans hl) h2 h3)
    (fun l hl h3 => hl₂ l (hl₂A.trans hl) _ h3) hsucc

theorem rres_ite_iff {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    (h : @ite ℂ p dp 1 0 = @ite ℂ q dq 1 0) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem rres_ite_of_iff {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) :
    @ite ℂ p dp 1 0 = @ite ℂ q dq 1 0 := by
  by_cases hp : p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (h.1 hp))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
      ite_eq_right_of_eq_false _ _ (eq_false fun hq => hp (h.2 hq))]

open Classical in
/-- (3) The rank reading and the success indicator pulled back along `x_{j,u}` are constant off
at most `H^C` hyperplanes. -/
theorem rres_piecewise (hP : IsPisot β) (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) {c : ℝ} (hc : 0 ≤ c)
    (B : CTermBox β) (t₀ : ℝ) (Cβc : ℕ) (Csize : ℝ)
    (hsize : ∀ (R : ℕ) a U, ResRep β c (resonanceD β) Cβc R a U →
      ∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R)) :
    ResPiecewise (rankReading β mu bstar c B t₀) Cβc := by
  intro P hPint hP1 j
  set Amax : ℝ := ∑ l : Fin P.natDegree, |((resRowA P j l : ℤ) : ℝ)| with hAmax
  have hAmax0 : 0 ≤ Amax := by positivity
  have hAb : ∀ l, |((resRowA P j l : ℤ) : ℝ)| ≤ Amax := fun l =>
    Finset.single_le_sum (f := fun l => |((resRowA P j l : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  obtain ⟨C, hC⟩ := rp_rank_piecewise hP mu bstar hc B t₀ P.natDegree Csize Amax hAmax0
  refine ⟨C, fun w hw a U hrep b u => ⟨?_, ?_⟩⟩
  · exact hC w hw a U (hsize _ a U hrep) (resRowA P j) hAb _ _ _
      (fun _ ζ => ((ζ.val : ℕ) : ℂ))
  · refine rg_pw_of_det (hC w hw a U (hsize _ a U hrep) (resRowA P j) hAb
      (resM β (resonanceD β) Cβc (cTermR β P.natDegree w)) (intEval P (u + j) + b j)
      (intEval P j + b j) (fun M _ => if M.Nonempty then (1 : ℂ) else 0)) fun t t' h => ?_
    exact rres_ite_of_iff (rres_ite_iff h)

/-- Paper: c:rank-resonance, parts (1)–(5) of the common-torus resonance law for the rank
reading, with the marker of `cTermTerminal_holds`. -/
theorem rres_formula (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (mu : ℝ → ℕ)
    (hmu : ∀ y ∈ caps β, 0 < mu y) (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ))
    (htr : CRankTrace β mu c) :
    ∃ (B : CTermBox β) (t₀ : ℝ), 0 < B.ε ∧ t₀ ∈ ZInv β ∧ ∃ Cβc : ℕ, 0 < Cβc ∧
      (∀ R : ℕ, ∃ a U, ResRep β (c : ℝ) (resonanceD β) Cβc R a U) ∧
      RgPointRep (rankReading β mu bstar (c : ℝ) B t₀) Cβc ∧
      ResTorusReading (rankReading β mu bstar (c : ℝ) B t₀) ∧
      ResAgrees (rankReading β mu bstar (c : ℝ) B t₀) (crankScore β mu bstar) ∧
      ResPiecewise (rankReading β mu bstar (c : ℝ) B t₀) Cβc ∧
      ResFailure (rankReading β mu bstar (c : ℝ) B t₀) ∧
      ResFormula (rankReading β mu bstar (c : ℝ) B t₀) (crankScore β mu bstar) Cβc := by
  have hβZ' : ∀ m : ℤ, β ≠ m := fun m h => hβZ m h.symm
  have hD := calg_resonanceD_pos hP
  obtain ⟨B, t₀, v₀, cmin, hε, hv₀, ht₀, -, hcmin, hv₀c, hterm⟩ :=
    cTermTerminal_holds Barge.weakFiniteness_holds β hP (c : ℝ) hc
  refine ⟨B, t₀, hε, ht₀, ?_⟩
  obtain ⟨Cβc, Csize, hC, hrep, hsize, hpt⟩ := rs_rayTori hP hβZ'
    (rankReading β mu bstar (c : ℝ) B t₀) ⟨c, rfl⟩ hc hD
  have htor := rres_torus hP mu bstar (c : ℝ) B ht₀
  have hag := rres_agrees hP mu hmu bstar c hc htr B t₀ v₀ cmin hv₀ hcmin hv₀c
    (by
      obtain ⟨w₀, h⟩ := hterm 1
      exact ⟨w₀, fun s w hw D hD v => (h s w hw D hD v).1⟩)
  have hpw := rres_piecewise hP mu bstar hc.le B t₀ Cβc Csize hsize
  have hfail := rs_failure Barge.weakFiniteness_holds hP hβZ'
    (rankReading β mu bstar (c : ℝ) B t₀) ⟨c, rfl⟩ hc hD B hε (fun s w x => Iff.rfl)
  exact ⟨Cβc, hC, hrep, hpt, htor, hag, hpw, hfail,
    res_formula_gen _ _ Cβc hP hβZ' hD hD hC hpt htor hag hpw hfail⟩

end GelfondSarnak.PisotResidues
