import GelfondSarnak.PisotResidues.ResUniformAux
import GelfondSarnak.PisotResidues.ResRank

/-!
# The linear integer law is uniform modulo every fixed modulus

Paper, Proposition `c:pisot-resonance`, last assertion, and Proposition `c:rank-resonance`
("At `v = n + b` the integer law is uniform modulo every fixed modulus"), proof: "the one-position
integer model is Haar on the closure of `{p_R(n/D)}` [...] invariant under translation by
`(1,1')/D` modulo `𝓛`. This preserves the marker tests and lower digits, while the lifted high
word changes its evaluation by `−1` modulo `D`. Successful mass is consequently uniform modulo
every divisor of `D`. Failure mass tends to zero; Corollary c:preperiod-residue supplies
uniformity for the original modulus and the power error."

The generic statement `ru_uniform` takes a reading with the parts (1), (3), (4), (6) of its
resonance law, the torus identity `RgPointRep`, the translation rule `Z(x + e₀/D) = Z(x) − 1` on
success and the residue-word law of Corollary c:preperiod-residue, and proves
`ResLinearUniform`:

* the failure mass tends to zero: the auxiliary reading `ruSucc` (the success indicator in
  `ℤ/2`, score `1`) has a resonance law by `res_formula_gen` and `res_limits_gen`, and its
  integer law is `1`;
* the translation `e₀/D` is a class change and a parameter translation of the common torus
  (`ru_torus_shift`); thus the class laws of the targets `r − 1` and `r` differ by at most the
  failure mass (`ru_law_cmp`), and their limits agree;
* the limits of the `g` targets modulo `g ∣ D` sum to `1`, so each is `1/g`;
* Corollary c:preperiod-residue reduces an arbitrary modulus `m` to `g₀ = (m, D)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets Finset MeasureTheory Filter
  Topology

local notation "𝐗" => (Polynomial.X : Polynomial ℚ)

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The success reading -/

open Classical in
/-- The success indicator of a reading, as a reading in `ℤ/2` (auxiliary). -/
def ruSucc (Rd : ResReading β) : ResReading β where
  c := Rd.c
  D₀ := Rd.D₀
  Dz := 2
  read s w x := if Rd.succ s w x then 1 else 0
  succ := Rd.succ

theorem ru_ite_val {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) :
    (((@ite (ZMod 2) p dp 1 0).val : ℕ) : ℂ) = (((@ite (ZMod 2) q dq 1 0).val : ℕ) : ℂ) := by
  by_cases hp : p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (h.1 hp))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
      ite_eq_right_of_eq_false _ _ (eq_false fun hq => hp (h.2 hq))]

theorem ru_ite_eq {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) :
    @ite (ZMod 2) p dp 1 0 = @ite (ZMod 2) q dq 1 0 := by
  by_cases hp : p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (h.1 hp))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
      ite_eq_right_of_eq_false _ _ (eq_false fun hq => hp (h.2 hq))]

theorem ru_succ_torus (Rd : ResReading β) (htor : ResTorusReading Rd) :
    ResTorusReading (ruSucc Rd) := by
  intro s w x z
  have h := (htor s w x z).2
  exact ⟨ru_ite_eq h, h⟩

theorem ru_succ_agrees (Rd : ResReading β) : ResAgrees (ruSucc Rd) (fun _ => 1) := by
  intro s
  refine ⟨0, fun w _ v hs => ?_⟩
  have e : (ruSucc Rd).read s w (cTermPt β (ruSucc Rd).c (ruSucc Rd).D₀ (cTermR β s w) v) =
      (1 : ZMod 2) := ite_eq_left_of_eq_true _ _ (eq_true hs)
  rw [e]
  rfl

theorem ru_succ_piecewise (Rd : ResReading β) (Cβc : ℕ) (hpw : ResPiecewise Rd Cβc) :
    ResPiecewise (ruSucc Rd) Cβc := by
  intro P hPint hP1 j
  obtain ⟨C, hC⟩ := hpw P hPint hP1 j
  refine ⟨C, fun w hw a U hrep b u => ⟨?_, ?_⟩⟩
  · exact rg_pw_of_det (hC w hw a U hrep b u).2 fun t t' h => ru_ite_val (rres_ite_iff h)
  · exact rg_pw_of_det (hC w hw a U hrep b u).2 fun t t' h => rres_ite_of_iff (rres_ite_iff h)

/-! ### Pointwise comparison on the common torus -/

theorem ru_rgF_eq (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (b : ℕ → ℕ) (g : ℕ)
    (tgt : ℕ → ℤ) (w u : ℕ) (t : Fin P.natDegree × Fin (dimP β - 1) → ℝ) :
    rgF Rd Cβc a U P {0} b g tgt w u t =
      if ((Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u t)).val :
        ℤ) ≡ tgt 0 [ZMOD g] then 1 else 0 := by
  unfold rgF rgClassSet
  by_cases h : ((Rd.read P.natDegree w
      (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u t)).val : ℤ) ≡ tgt 0 [ZMOD g]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
    rw [Set.mem_ofPred_eq]
    intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    exact h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rw [Set.mem_ofPred_eq]
    intro hm
    exact h (hm 0 (Finset.mem_singleton_self 0))

open Classical in
theorem ru_phi (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (b : ℕ → ℕ) (w u : ℕ)
    (t : Fin P.natDegree × Fin (dimP β - 1) → ℝ) :
    rgF (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w u t =
      if Rd.succ P.natDegree w (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u t)
        then 1 else 0 := by
  rw [ru_rgF_eq]
  by_cases hs : Rd.succ P.natDegree w (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u t)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
    have e : (ruSucc Rd).read P.natDegree w
        (resTorusPt (ruSucc Rd) Cβc a U P b (cTermR β P.natDegree w) 0 u t) = (1 : ZMod 2) :=
      ite_eq_left_of_eq_true _ _ (eq_true hs)
    rw [e]
    show (((1 : ZMod 2).val : ℕ) : ℤ) ≡ 1 [ZMOD ((2 : ℕ) : ℤ)]
    decide
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    have e : (ruSucc Rd).read P.natDegree w
        (resTorusPt (ruSucc Rd) Cβc a U P b (cTermR β P.natDegree w) 0 u t) = (0 : ZMod 2) :=
      ite_eq_right_of_eq_false _ _ (eq_false hs)
    rw [e]
    show ¬ (((0 : ZMod 2).val : ℕ) : ℤ) ≡ 1 [ZMOD ((2 : ℕ) : ℤ)]
    decide

theorem ru_val_shift {D g : ℕ} (hD : 0 < D) (hg : g ∣ D) (ζ : ZMod D) (r : ℤ) :
    (((ζ - 1).val : ℤ) ≡ r - 1 [ZMOD g]) ↔ ((ζ.val : ℤ) ≡ r [ZMOD g]) := by
  have : NeZero D := ⟨hD.ne'⟩
  have h : ((ζ - 1).val : ℤ) ≡ (ζ.val : ℤ) - 1 [ZMOD D] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, Int.cast_one]
  have hg' : ((g : ℤ) ∣ (D : ℤ)) := Int.natCast_dvd_natCast.2 hg
  have h' := (Int.ModEq.of_dvd hg' h)
  rw [Int.modEq_iff_dvd] at h' ⊢
  rw [Int.modEq_iff_dvd]
  have e : r - 1 - ((ζ - 1).val : ℤ) = (r - (ζ.val : ℤ)) + ((ζ.val : ℤ) - 1 - ((ζ - 1).val : ℤ)) := by
    ring
  rw [e]
  exact dvd_add_left h'

theorem ru_point (Rd : ResReading β) (Cβc : ℕ) (htor : ResTorusReading Rd) (hDz : 0 < Rd.Dz)
    (hsh : ∀ s w x, Rd.succ s w x →
      Rd.read s w (x + resShiftVec Rd.D₀ (ruE0 β)) = Rd.read s w x - 1)
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ)
    (b : ℕ → ℕ) (g : ℕ) (hgD : g ∣ Rd.Dz) (r : ℤ) (w u u' : ℕ)
    (t τ : Fin P.natDegree × Fin (dimP β - 1) → ℝ)
    (hx : ∃ z : Fin (dimP β) → ℤ,
      resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u' (t + τ) =
        resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u t + resShiftVec Rd.D₀ (ruE0 β) +
          fun k => (z k : ℝ)) :
    ‖rgF Rd Cβc a U P {0} b g (fun _ => r - 1) w u' (t + τ) -
        rgF Rd Cβc a U P {0} b g (fun _ => r) w u t‖ ≤
      1 - (rgF (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w u t).re := by
  classical
  rw [ru_rgF_eq, ru_rgF_eq, ru_phi]
  obtain ⟨z, hz⟩ := hx
  set x := resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u t with hxdef
  by_cases hs : Rd.succ P.natDegree w x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), Complex.one_re, sub_self]
    have hr : Rd.read P.natDegree w
        (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u' (t + τ)) =
          Rd.read P.natDegree w x - 1 := by
      rw [hz, (htor _ _ _ z).1, hsh _ _ _ hs]
    rw [hr]
    have hiff := ru_val_shift hDz hgD (Rd.read P.natDegree w x) r
    by_cases h2 : ((Rd.read P.natDegree w x).val : ℤ) ≡ r [ZMOD g]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h2)),
        ite_eq_left_of_eq_true _ _ (eq_true h2), sub_self, norm_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 (hiff.1 h))),
        ite_eq_right_of_eq_false _ _ (eq_false h2), sub_self, norm_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), Complex.zero_re, sub_zero]
    split_ifs <;> simp

theorem ru_rgF_per (Rd : ResReading β) (htor : ResTorusReading Rd) (Cβc : ℕ)
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ)
    (S : Finset ℕ) (b : ℕ → ℕ) (g : ℕ) (tgt : ℕ → ℤ) (w u : ℕ)
    (t : Fin P.natDegree × Fin (dimP β - 1) → ℝ) (z : Fin P.natDegree × Fin (dimP β - 1) → ℤ) :
    rgF Rd Cβc a U P S b g tgt w u (t + fun i => (z i : ℝ)) = rgF Rd Cβc a U P S b g tgt w u t := by
  have e : ∀ j, Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u
      (t + fun i => (z i : ℝ))) =
        Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t) := by
    intro j
    unfold resTorusPt
    rw [ts_torus_int]
    exact (htor _ _ _ _).1
  have hmem : (t + fun i => (z i : ℝ)) ∈ rgClassSet Rd Cβc a U P S b g tgt w u ↔
      t ∈ rgClassSet Rd Cβc a U P S b g tgt w u := by
    show (∀ j ∈ S, _) ↔ (∀ j ∈ S, _)
    simp only [e]
  unfold rgF
  by_cases h : t ∈ rgClassSet Rd Cβc a U P S b g tgt w u
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hmem.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hmem.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Paper: c:pisot-resonance (proof). On one class, the Haar probabilities of the targets
`r − 1` (on the translated class) and `r` differ by at most the failure mass. -/
theorem ru_class_cmp (Rd : ResReading β) (Cβc : ℕ) (htor : ResTorusReading Rd) (hDz : 0 < Rd.Dz)
    (hsh : ∀ s w x, Rd.succ s w x →
      Rd.read s w (x + resShiftVec Rd.D₀ (ruE0 β)) = Rd.read s w x - 1)
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ)
    (b : ℕ → ℕ) (g : ℕ) (hgD : g ∣ Rd.Dz) (r : ℤ) (w u u' : ℕ)
    (τ : Fin P.natDegree × Fin (dimP β - 1) → ℝ)
    (hx : ∀ t, ∃ z : Fin (dimP β) → ℤ,
      resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u' (t + τ) =
        resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u t + resShiftVec Rd.D₀ (ruE0 β) +
          fun k => (z k : ℝ))
    {N₁ N₂ N₃ : ℝ}
    (hp₁ : CTermPiecewise (rgF Rd Cβc a U P {0} b g (fun _ => r - 1) w u') N₁)
    (hp₂ : CTermPiecewise (rgF Rd Cβc a U P {0} b g (fun _ => r) w u) N₂)
    (hp₃ : CTermPiecewise (rgF (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w u) N₃) :
    |resClassProb Rd Cβc a U P {0} b g (fun _ => r - 1) w u' -
        resClassProb Rd Cβc a U P {0} b g (fun _ => r) w u| ≤
      1 - resClassProb (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w u := by
  have htorA := ru_succ_torus Rd htor
  have h := ru_haar_cmp _ _ _ τ
    (fun t z => ru_rgF_per Rd htor Cβc a U P {0} b g (fun _ => r - 1) w u' t z)
    (fun t z => ru_rgF_per Rd htor Cβc a U P {0} b g (fun _ => r) w u t z)
    (fun t z => ru_rgF_per (ruSucc Rd) htorA Cβc a U P {0} b 2 (fun _ => 1) w u t z)
    (ts_piecewise_aesm hp₁) (ts_piecewise_aesm hp₂) (ts_piecewise_aesm hp₃)
    (rg_F_norm _ _ _ _ _ _ _ _ _ _ _) (rg_F_norm _ _ _ _ _ _ _ _ _ _ _)
    (rg_F_norm _ _ _ _ _ _ _ _ _ _ _)
    (fun t => ru_point Rd Cβc htor hDz hsh a U P b g hgD r w u u' t τ (hx t))
  rw [rg_F_haar _ _ _ _ _ _ _ _ _ _ _ hp₁, rg_F_haar _ _ _ _ _ _ _ _ _ _ _ hp₂,
    rg_F_haar _ _ _ _ _ _ _ _ _ _ _ hp₃, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Complex.ofReal_re] at h
  exact h

theorem ru_succ_law (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w : ℕ) :
    resIntLaw (ruSucc Rd) Cβc a U P S b g tgt w =
      ((resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) : ℕ) : ℝ)⁻¹ *
        ∑ u ∈ range (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)),
          resClassProb (ruSucc Rd) Cβc a U P S b g tgt w u := rfl

/-- Paper: c:pisot-resonance (proof). The integer class laws of the targets `r − 1` and `r`
differ by at most the failure mass. -/
theorem ru_law_cmp (Rd : ResReading β) (Cβc : ℕ) (htor : ResTorusReading Rd) (hDz : 0 < Rd.Dz)
    (hsh : ∀ s w x, Rd.succ s w x →
      Rd.read s w (x + resShiftVec Rd.D₀ (ruE0 β)) = Rd.read s w x - 1)
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ)
    (b : ℕ → ℕ) (g : ℕ) (hgD : g ∣ Rd.Dz) (r : ℤ) (w : ℕ)
    (hT : 0 < resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) (δ : ℕ)
    (τ : Fin P.natDegree × Fin (dimP β - 1) → ℝ)
    (hσ : ∀ u t, ∃ z : Fin (dimP β) → ℤ,
      resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0
          ((u + δ) % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) (t + τ) =
        resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) 0 u t + resShiftVec Rd.D₀ (ruE0 β) +
          fun k => (z k : ℝ))
    {N N' : ℝ} (hpF : ∀ (tgt : ℕ → ℤ) (u : ℕ), CTermPiecewise (rgF Rd Cβc a U P {0} b g tgt w u) N)
    (hpA : ∀ u, CTermPiecewise (rgF (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w u) N') :
    |resIntLaw Rd Cβc a U P {0} b g (fun _ => r - 1) w -
        resIntLaw Rd Cβc a U P {0} b g (fun _ => r) w| ≤
      1 - resIntLaw (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w := by
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hTdef
  have hcl : ∀ u, |resClassProb Rd Cβc a U P {0} b g (fun _ => r - 1) w ((u + δ) % T) -
      resClassProb Rd Cβc a U P {0} b g (fun _ => r) w u| ≤
        1 - resClassProb (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w u := fun u =>
    ru_class_cmp Rd Cβc htor hDz hsh a U P b g hgD r w u ((u + δ) % T) τ (hσ u) (hpF _ _)
      (hpF _ _) (hpA u)
  have hs := ru_sum_shift hT δ
    (fun u => resClassProb Rd Cβc a U P {0} b g (fun _ => r - 1) w u)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [ru_succ_law]
  unfold resIntLaw
  rw [← hTdef, ← hs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.2 hTpos)]
  have h1 : |∑ u ∈ range T, (resClassProb Rd Cβc a U P {0} b g (fun _ => r - 1) w ((u + δ) % T) -
      resClassProb Rd Cβc a U P {0} b g (fun _ => r) w u)| ≤
        ∑ u ∈ range T, (1 - resClassProb (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w u) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => hcl u)
  have h1' := h1.trans (le_of_eq (by
    rw [Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]))
  calc (T : ℝ)⁻¹ * |∑ u ∈ range T, _| ≤ (T : ℝ)⁻¹ * ((T : ℝ) -
        ∑ u ∈ range T, resClassProb (ruSucc Rd) Cβc a U P {0} b 2 (fun _ => 1) w u) :=
        mul_le_mul_of_nonneg_left h1' (inv_nonneg.2 hTpos.le)
    _ = _ := by field_simp

/-! ### Counting identities -/

theorem ru_count_one (P : Polynomial ℚ) (b : ℕ → ℕ) (N : ℕ) :
    resCount (fun _ => (1 : ℤ)) P {0} b 2 (fun _ => 1) .unit 1 N = N := by
  unfold resCount
  have hN : (N : ℝ) = ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  rw [hN]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
  rw [Finset.prod_singleton, ite_eq_left_of_eq_true _ _ (eq_true Int.ModEq.rfl)]
  simp [ArithmeticWeight.value, hn0]

theorem ru_sum_ind (x : ℤ) {g : ℕ} (hg : 1 ≤ g) :
    ∑ k ∈ range g, (if x ≡ (k : ℤ) [ZMOD g] then (1 : ℝ) else 0) = 1 := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have h0 : 0 ≤ x % g := Int.emod_nonneg _ hg'.ne'
  have h1 : x % g < g := Int.emod_lt_of_pos _ hg'
  have hk : ((x % g).toNat : ℤ) = x % g := Int.toNat_of_nonneg h0
  rw [Finset.sum_eq_single (x % g).toNat]
  · refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
    rw [hk]
    exact (Int.mod_modEq x g).symm
  · intro k hk' hne
    refine ite_eq_right_of_eq_false _ _ (eq_false fun h => hne ?_)
    have hk1 : (k : ℤ) < g := by exact_mod_cast mem_range.1 hk'
    have e : x % g = (k : ℤ) % g := h
    rw [Int.emod_eq_of_lt (by positivity) hk1] at e
    omega
  · intro h
    exact absurd (mem_range.2 (by omega)) h

theorem ru_count_sum (z : ℤ → ℤ) (P : Polynomial ℚ) (b : ℕ → ℕ) {g : ℕ} (hg : 1 ≤ g) (N : ℕ) :
    ∑ k ∈ range g, resCount z P {0} b g (fun _ => (k : ℤ)) .unit 1 N = N := by
  unfold resCount
  rw [Finset.sum_comm]
  have h : ∀ n ∈ Icc 1 N, ∑ k ∈ range g, ArithmeticWeight.value .unit n *
      ∏ j ∈ ({0} : Finset ℕ),
        (if z (intEval P (n + j) + b j) ≡ (fun _ => (k : ℤ)) j [ZMOD g] then (1 : ℝ) else 0) = 1 := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
    have hv : ArithmeticWeight.value .unit n = 1 := by simp [ArithmeticWeight.value, hn0]
    simp only [Finset.prod_singleton, hv, one_mul]
    exact ru_sum_ind _ hg
  rw [Finset.sum_congr rfl h, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  simp

theorem ru_count_mod (z : ℤ → ℤ) (P : Polynomial ℚ) (b : ℕ → ℕ) {g : ℕ} (hg : 1 ≤ g) (r : ℤ)
    (wt : ArithmeticWeight) (lo up : ℕ) :
    resCount z P {0} b g (fun _ => r) wt lo up =
      resCount z P {0} b g (fun _ => ((r % g).toNat : ℤ)) wt lo up := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hk : ((r % g).toNat : ℤ) = r % g := Int.toNat_of_nonneg (Int.emod_nonneg _ hg'.ne')
  have hiff : ∀ x : ℤ, x ≡ r [ZMOD g] ↔ x ≡ ((r % g).toNat : ℤ) [ZMOD g] := by
    intro x
    rw [hk]
    exact ⟨fun h => h.trans (Int.mod_modEq r g).symm, fun h => h.trans (Int.mod_modEq r g)⟩
  unfold resCount
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.prod_singleton, Finset.prod_singleton]
  by_cases h : z (intEval P (n + 0) + b 0) ≡ r [ZMOD g]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ((hiff _).1 h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((hiff _).2 h'))]

theorem ru_word_card (z : ℤ → ℤ) (b m : ℕ) (r : ℤ) (N : ℕ) :
    resWordSum z 𝐗 {0} (fun _ => b) m (fun _ => r) .unit (Icc 1 N) =
      (((Icc 1 N).filter fun n => z ((n + b : ℕ) : ℤ) ≡ r [ZMOD m]).card : ℝ) := by
  unfold resWordSum
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
  have hv : ArithmeticWeight.value .unit n = 1 := by simp [ArithmeticWeight.value, hn0]
  have e : intEval 𝐗 (n + 0) + (((fun _ => b) 0 : ℕ) : ℤ) = ((n + b : ℕ) : ℤ) := by
    rw [ru_X_eval]; push_cast; ring
  rw [hv, one_mul, Finset.prod_singleton, e]

theorem ru_cut_indices {X : ℝ} (hX : 1 ≤ X) :
    ({ lower := 1, upper := X, residue := 0, modulus := 1, modulus_pos := le_rfl } :
      ProgressionCut).indices ⌊X⌋₊ = Icc 1 ⌊X⌋₊ := by
  classical
  unfold ProgressionCut.indices
  refine Finset.filter_true_of_mem fun n hn => ?_
  have h := mem_Icc.1 hn
  refine ⟨?_, ?_, ?_⟩
  · show (1 : ℝ) ≤ n
    exact_mod_cast h.1
  · exact (Nat.cast_le.2 h.2).trans (Nat.floor_le (by linarith))
  · exact Int.modEq_one

/-! ### The generic uniformity theorem -/

/-- Paper: c:pisot-resonance, last assertion, and c:rank-resonance ("At `v = n + b` the integer
law is uniform modulo every fixed modulus"), for a reading with a resonance law, the torus
identity and the translation rule `Z(x + e₀/D) = Z(x) − 1` on success. -/
theorem ru_uniform (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hP : IsPisot β)
    (hβZ : ∀ m : ℤ, β ≠ m) (hDz : 0 < Rd.Dz) (hD₀ : 0 < Rd.D₀) (hC : 0 < Cβc)
    (c : Fld β) (hcR : (c : ℝ) = Rd.c) (hc0 : 0 < Rd.c)
    (hG : ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ G : ℤ, Algebra.trace ℚ (Fld β) (c * gen β ^ R) = G)
    (hrepEx : ∀ R : ℕ, ∃ a U, ResRep β Rd.c Rd.D₀ Cβc R a U) (hpt : RgPointRep Rd Cβc)
    (htor : ResTorusReading Rd) (hpw : ResPiecewise Rd Cβc) (hfail : ResFailure Rd)
    (hlim : ResLimits Rd z Cβc)
    (hsh : ∀ s w x, Rd.succ s w x →
      Rd.read s w (x + resShiftVec Rd.D₀ (ruE0 β)) = Rd.read s w x - 1)
    (hword : ResidueWordLaw z Rd.Dz 𝐗 {0}) :
    ResLinearUniform z := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by positivity
  have hcne : (c : ℝ) ≠ 0 := by rw [hcR]; exact hc0.ne'
  have hdeg : 1 ≤ 𝐗.natDegree := by rw [ru_X_deg]
  obtain ⟨R₀, hR₀⟩ := hG
  -- the success reading and its law
  have htorA := ru_succ_torus Rd htor
  have hagA := ru_succ_agrees Rd
  have hpwA := ru_succ_piecewise Rd Cβc hpw
  have hformA := res_formula_gen (ruSucc Rd) (fun _ => 1) Cβc hP hβZ (show 0 < 2 by norm_num) hD₀ hC hpt
    htorA hagA hpwA hfail
  have hlimA := res_limits_gen (ruSucc Rd) (fun _ => 1) Cβc hP hβZ (show 0 < 2 by norm_num) hD₀ hC hrepEx
    hpt htorA hagA hpwA hfail hformA
  obtain ⟨LA, _LprA, ⟨cA, CA, hcA, wA, hconvA⟩, ⟨cA', CA', hcA', hrateA⟩⟩ :=
    hlimA 𝐗 ru_X_int hdeg ru_X_lead {0} 2 (by norm_num) (show 2 ∣ 2 from dvd_refl 2)
  have hLA : ∀ b, LA b (fun _ => 1) = 1 := by
    intro b
    have h0 := ru_limit_X hcA' (A := 1 - LA b (fun _ => 1)) (K := CA') fun X hX => by
      have h1 := (hrateA X hX b (fun _ => 1)).1
      rw [ru_count_one] at h1
      calc (⌊X⌋₊ : ℝ) * |1 - LA b (fun _ => 1)| =
          |(⌊X⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) * LA b (fun _ => 1)| := by
            rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ⌊X⌋₊), ← abs_mul, mul_sub, mul_one,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ⌊X⌋₊)]
        _ ≤ _ := h1
    linarith
  -- the piecewise structure for the linear polynomial
  obtain ⟨Cp, hCp⟩ := hpw 𝐗 ru_X_int hdeg 0
  obtain ⟨CpA, hCpA⟩ := hpwA 𝐗 ru_X_int hdeg 0
  -- the uniformity modulo divisors of `D`
  have key : ∀ g : ℕ, 1 ≤ g → g ∣ Rd.Dz → ∃ c C : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (b : ℕ → ℕ) (r : ℤ),
        |resCount z 𝐗 {0} b g (fun _ => r) .unit 1 ⌊X⌋₊ - (⌊X⌋₊ : ℝ) / g| ≤ C * X ^ (1 - c) := by
    intro g hg1 hgD
    obtain ⟨L, _Lpr, ⟨c4, C₁, hc4, w₀, hconv⟩, ⟨c', C', hc', hrate⟩⟩ :=
      hlim 𝐗 ru_X_int hdeg ru_X_lead {0} g hg1 hgD
    have hrel : ∀ (b : ℕ → ℕ) (r : ℤ), L b (fun _ => r - 1) = L b (fun _ => r) := by
      intro b r
      have hΔ : |L b (fun _ => r - 1) - L b (fun _ => r)| ≤ 0 := by
        refine ru_limit_w hβ hc4 hcA (max (max w₀ wA) (max R₀ 1)) (K₁ := 2 * C₁) (K₂ := CA)
          fun w hw => ?_
        have hw₀ : w₀ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
        have hwA : wA ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
        have hwR : R₀ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
        have hw1 : 1 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
        set R := cTermR β 𝐗.natDegree w with hR
        have hRw : R₀ ≤ R := by
          rw [hR]; unfold cTermR; nlinarith
        obtain ⟨a, U, hrep⟩ := hrepEx R
        obtain ⟨G, hGv⟩ := hR₀ R hRw
        have hM : 0 < resM β Rd.D₀ Cβc R := by
          unfold resM; have := cfprmNβ_pos hP; positivity
        have hTM : resT β 𝐗.natDegree Rd.D₀ Cβc R = resM β Rd.D₀ Cβc R := ru_X_T _ _ _
        obtain ⟨τ, hτ⟩ := ru_torus_shift hβ0 c hcne hD₀ hM a U (by rw [hcR]; exact hrep) G hGv
          (intEval 𝐗 0 + (b 0 : ℤ))
        have hσ : ∀ u t, ∃ zz : Fin (dimP β) → ℤ,
            resTorusPt Rd Cβc a U 𝐗 b R 0
                ((u + ruDelta (resM β Rd.D₀ Cβc R) G) % resT β 𝐗.natDegree Rd.D₀ Cβc R)
                (t + τ) =
              resTorusPt Rd Cβc a U 𝐗 b R 0 u t + resShiftVec Rd.D₀ (ruE0 β) +
                fun k => (zz k : ℝ) := by
          intro u t
          obtain ⟨zz, hz⟩ := hτ u (b 0) t
          refine ⟨zz, ?_⟩
          rw [hTM]
          unfold resTorusPt
          simp only [Nat.add_zero, ru_X_eval] at hz ⊢
          exact hz
        have hT : 0 < resT β 𝐗.natDegree Rd.D₀ Cβc R := by rw [hTM]; exact hM
        have hpF : ∀ (tgt : ℕ → ℤ) (u : ℕ),
            CTermPiecewise (rgF Rd Cβc a U 𝐗 {0} b g tgt w u)
              (({0} : Finset ℕ).card * (β ^ w) ^ Cp) := by
          intro tgt u
          refine rg_F_piecewise Rd Cβc a U 𝐗 {0} b g tgt w u fun j hj => ?_
          rw [Finset.mem_singleton] at hj
          subst hj
          exact (hCp w hw1 a U hrep b u).1
        have hpA : ∀ u, CTermPiecewise (rgF (ruSucc Rd) Cβc a U 𝐗 {0} b 2 (fun _ => 1) w u)
            (({0} : Finset ℕ).card * (β ^ w) ^ CpA) := by
          intro u
          refine rg_F_piecewise (ruSucc Rd) Cβc a U 𝐗 {0} b 2 (fun _ => 1) w u fun j hj => ?_
          rw [Finset.mem_singleton] at hj
          subst hj
          exact (hCpA w hw1 a U hrep b u).1
        have hcmp := ru_law_cmp Rd Cβc htor hDz hsh a U 𝐗 b g hgD r w hT _ τ hσ hpF hpA
        have h1 := (hconv w hw₀ a U hrep b (fun _ => r - 1)).1
        have h2 := (hconv w hw₀ a U hrep b (fun _ => r)).1
        have h3 := (hconvA w hwA a U hrep b (fun _ => 1)).1
        rw [hLA b] at h3
        have a1 := abs_le.1 h1
        have a2 := abs_le.1 h2
        have a3 := abs_le.1 h3
        have a4 := abs_le.1 hcmp
        rw [abs_le]
        constructor <;> nlinarith
      exact sub_eq_zero.1 (abs_nonpos_iff.1 hΔ)
    have hsum : ∀ b, ∑ k ∈ range g, L b (fun _ => (k : ℤ)) = 1 := by
      intro b
      have h0 := ru_limit_X hc' (A := 1 - ∑ k ∈ range g, L b (fun _ => (k : ℤ)))
        (K := g * C') fun X hX => by
          have hcs := ru_count_sum z 𝐗 b hg1 ⌊X⌋₊
          calc (⌊X⌋₊ : ℝ) * |1 - ∑ k ∈ range g, L b (fun _ => (k : ℤ))| =
              |∑ k ∈ range g, (resCount z 𝐗 {0} b g (fun _ => (k : ℤ)) .unit 1 ⌊X⌋₊ -
                (⌊X⌋₊ : ℝ) * L b (fun _ => (k : ℤ)))| := by
                rw [Finset.sum_sub_distrib, hcs, ← Finset.mul_sum,
                  ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ⌊X⌋₊), ← abs_mul, mul_sub, mul_one,
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ⌊X⌋₊)]
            _ ≤ ∑ k ∈ range g, |resCount z 𝐗 {0} b g (fun _ => (k : ℤ)) .unit 1 ⌊X⌋₊ -
                (⌊X⌋₊ : ℝ) * L b (fun _ => (k : ℤ))| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ range g, C' * X ^ (1 - c') :=
                sum_le_sum fun k _ => (hrate X hX b _).1
            _ = g * C' * X ^ (1 - c') := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      linarith
    have hconst : ∀ (b : ℕ → ℕ) (k : ℕ), L b (fun _ => (k : ℤ)) = L b (fun _ => 0) := by
      intro b k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h := hrel b ((k : ℤ) + 1)
        simp only [add_sub_cancel_right] at h
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, ← h, ih]
    have hval : ∀ (b : ℕ → ℕ) (k : ℕ), L b (fun _ => (k : ℤ)) = 1 / g := by
      intro b k
      have h := hsum b
      rw [Finset.sum_congr rfl fun k _ => hconst b k, sum_const, card_range, nsmul_eq_mul] at h
      have hg0 : (g : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
                                   linarith
      rw [hconst b k, eq_div_iff hg0]
      linarith
    refine ⟨c', C', hc', fun X hX b r => ?_⟩
    rw [ru_count_mod z 𝐗 b hg1 r]
    have h := (hrate X hX b (fun _ => (((r % g).toNat : ℕ) : ℤ))).1
    rw [hval] at h
    have e : (⌊X⌋₊ : ℝ) * (1 / g) = (⌊X⌋₊ : ℝ) / g := by ring
    rw [e] at h
    exact h
  -- an arbitrary modulus via Corollary c:preperiod-residue
  intro m hm
  set g₀ := Nat.gcd m Rd.Dz with hg₀
  have hg₀1 : 1 ≤ g₀ := Nat.pos_of_ne_zero (by
    rw [hg₀]; exact (Nat.gcd_pos_of_pos_right _ hDz).ne')
  obtain ⟨c', C', hc', hk⟩ := key g₀ hg₀1 (Nat.gcd_dvd_right _ _)
  obtain ⟨cm, Cw, hcm, hw⟩ := hword m hm
  refine ⟨min cm c', |Cw| + |C'|, lt_min hcm hc', fun X hX b r => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by linarith
  set cut : ProgressionCut :=
    { lower := 1, upper := X, residue := 0, modulus := 1, modulus_pos := le_rfl } with hcut
  have h1 := hw X hX .unit cut le_rfl le_rfl (fun _ => b) (fun _ => r)
  rw [ru_cut_indices hX1, Finset.card_singleton, pow_one, ru_word_card] at h1
  have h2 := hk X hX (fun _ => b) r
  have hwc : resWordSum z 𝐗 {0} (fun _ => b) g₀ (fun _ => r) .unit (Icc 1 ⌊X⌋₊) =
      resCount z 𝐗 {0} (fun _ => b) g₀ (fun _ => r) .unit 1 ⌊X⌋₊ := rfl
  rw [hwc] at h1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hgm : (g₀ : ℝ) / m ≤ 1 := by
    rw [div_le_one hm0]; exact_mod_cast Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)
  have hgm0 : 0 ≤ (g₀ : ℝ) / m := by positivity
  have hg₀0 : (0 : ℝ) < g₀ := by exact_mod_cast hg₀1
  have e : (⌊X⌋₊ : ℝ) / m = (g₀ : ℝ) / m * ((⌊X⌋₊ : ℝ) / g₀) := by field_simp
  have hX0 : 0 < X := by linarith
  have p1 : X ^ (1 - cm) ≤ X ^ (1 - min cm c') :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left cm c'])
  have p2 : X ^ (1 - c') ≤ X ^ (1 - min cm c') :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right cm c'])
  have q0 : 0 ≤ X ^ (1 - min cm c') := (Real.rpow_pos_of_pos hX0 _).le
  set A := ((((Icc 1 ⌊X⌋₊).filter fun n => z ((n + b : ℕ) : ℤ) ≡ r [ZMOD m]).card : ℕ) : ℝ)
  set Bc := resCount z 𝐗 {0} (fun _ => b) g₀ (fun _ => r) .unit 1 ⌊X⌋₊
  have t1 : |A - g₀ / m * Bc| ≤ |Cw| * X ^ (1 - min cm c') :=
    h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cw) (Real.rpow_pos_of_pos hX0 _).le).trans
      (mul_le_mul_of_nonneg_left p1 (abs_nonneg _)))
  have t2 : |Bc - ⌊X⌋₊ / g₀| ≤ |C'| * X ^ (1 - min cm c') :=
    h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self C') (Real.rpow_pos_of_pos hX0 _).le).trans
      (mul_le_mul_of_nonneg_left p2 (abs_nonneg _)))
  have t3 : |g₀ / m * Bc - g₀ / m * (⌊X⌋₊ / g₀)| ≤ |C'| * X ^ (1 - min cm c') := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hgm0]
    calc (g₀ : ℝ) / m * |Bc - ⌊X⌋₊ / g₀| ≤ 1 * |Bc - ⌊X⌋₊ / g₀| :=
          mul_le_mul_of_nonneg_right hgm (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact t2
  rw [e]
  calc |A - g₀ / m * (⌊X⌋₊ / g₀)| ≤ |A - g₀ / m * Bc| + |g₀ / m * Bc - g₀ / m * (⌊X⌋₊ / g₀)| :=
        abs_sub_le _ _ _
    _ ≤ |Cw| * X ^ (1 - min cm c') + |C'| * X ^ (1 - min cm c') := add_le_add t1 t3
    _ = (|Cw| + |C'|) * X ^ (1 - min cm c') := by ring

end GelfondSarnak.PisotResidues
