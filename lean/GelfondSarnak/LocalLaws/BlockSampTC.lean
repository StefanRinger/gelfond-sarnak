import GelfondSarnak.LocalLaws.BlockSampRep
import GelfondSarnak.PisotNumeration.COstSTypeI

/-!
# Block sampling: the high-word changes of one box

Paper, proof of Proposition `c:ostrowski-sampling`: "For each terminal change delete the `y`
within `2Y^{3τ}` of it [...] On the retained set the positive terminal word [...] is constant
under all ensuing translations." The count of the points of a box `[A₀, A₀ + L)` whose high
word changes under a translate of length `≤ Z = ⌊N²⌋ + B U T`, and the resulting error
`W_max #/Y = O(Y^{-ζε})`.

`bsamp_tc` is the block "the high words" of `PisotNumeration.COst.costs_typeI_long` and
`PisotNumeration.COst.costs_typeII_long` (files `PisotNumeration/COstSTypeI.lean`, `PisotNumeration/COstSTypeII.lean`),
extracted as a lemma for an arbitrary copy datum `pp` whose values at the box points are
`≤ c₉ X_r` (Type I: `c₉ = 5`, `X_r = X`; Type II: `c₉ = 9`, `X_r = M Y`), at `a ≡ 1`. It is
split off to keep the proofs within the heartbeat limit.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open Classical in
/-- Paper: c:ostrowski-sampling, the high-word changes of one box (the block "the high words"
of `costs_typeI_long` and `costs_typeII_long`). -/
theorem bsamp_tc {A : ℕ} (hb : Bounded fibOneA A) {sh : COstLShape} (pp : COstSPoly sh)
    (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hss : sh.s = P.natDegree) (hcf : pp.cf = csmp4A P)
    (hBp : pp.Bp = csmp4Bp P) {x₀ CR : ℝ}
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    {ε ζ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) (hζ0 : 0 < ζ)
    (hζKw : ζ * ((costsKw P.natDegree : ℝ) + 3) ≤ csmp3Tau P.natDegree)
    {Y Xr c₉ : ℝ} (hY1 : 1 ≤ Y) (hc₉ : 0 ≤ c₉) (hXr : 0 ≤ Xr)
    (eZ : (1 + csmp4Bp P) * Y ^ (2 * csmp3Tau P.natDegree + 2 * ζ) ≤ Y)
    (eT : 2 * Y ^ (ζ / 10) ≤ Y ^ ζ)
    (Anat L : ℕ) (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hpos : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → Y ≤ (pp.mm i : ℝ) * z + pp.jj j)
    (hmm0 : ∀ i, 0 ≤ pp.mm i) (hx₀Y : x₀ ≤ Y)
    (hVN : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z)
    (hup : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → (z : ℝ) ≤ 4 * Y →
      (pp.mm i : ℝ) * z + pp.jj j ≤ c₉ * Xr)
    (hQ1 : 1 < costlQ ε (Y ^ ζ)) (hQY : costlQ ε (Y ^ ζ) = Y ^ (ζ * ε))
    {Jt : ℕ} (hJt1 : 1 ≤ Jt)
    (hTQJ : Xr ^ P.natDegree * Y ^ (-(1 / 100 : ℝ)) ≤ costlQ ε (Y ^ ζ) ^ Jt * costlQ ε (Y ^ ζ)) :
    ∃ TC : ℝ, (((range L).filter (fun n : ℕ => costsTermChange fibOneA pp
        (costlh fibOneA ε (Y ^ ζ) Jt)
        (⌊(Y ^ ζ) ^ 2⌋₊ + pp.Bp * ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ * costlT ε (Y ^ ζ))
        ((Anat : ℤ) + n))).card : ℝ) ≤ TC ∧
      (Y ^ ζ) ^ ((costsKw P.natDegree : ℕ) : ℝ) * TC / Y ≤
        ((sh.ng * sh.nS : ℕ) : ℝ) * (1 + (csmp4Bp P : ℝ)) *
          (2 * CR * c₉ ^ P.natDegree * ((A : ℝ) + 1) + A + 2) * Y ^ (-(ζ * ε)) := by
  set s := P.natDegree with hs_def
  set τ := csmp3Tau s with hτ_def
  set N : ℝ := Y ^ ζ with hN_def
  set Q : ℝ := costlQ ε N with hQ_def
  have hY0 : 0 < Y := by linarith only [hY1]
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hζ0.le
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hτ1 : τ ≤ 1 / 200 := csmp3Tau_le hP1
  have hNp : ∀ p : ℝ, N ^ p = Y ^ (ζ * p) := fun p => by rw [hN_def, ← Real.rpow_mul hY0.le]
  set U := ⌊Y ^ (2 * τ)⌋₊ with hU_def
  set Z := ⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N with hZ_def
  obtain ⟨hZb, -⟩ := costs_Z_bound (csmp4Bp P) hY1 hζ0 hε hε1 (csmp3Tau_pos s).le eT
  have hZb' : (Z : ℝ) ≤ (1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ) := by
    rw [hZ_def, hBp]; exact hZb
  have hZY : (Z : ℝ) ≤ Y := hZb'.trans eZ
  set Lp := costlh fibOneA ε N Jt with hLp_def
  obtain ⟨hqLp, hLp1⟩ := costs_q_high hb hQ1 hJt1
  have hmono : ∀ i j, Monotone (fun n : ℕ => costsVN pp i j ((Anat : ℤ) + n)) := fun i j =>
    costs_VN_mono pp hss hcf hBp (fun x x' hx hxx' => (hRmono x x' hx hxx').2) i j _
      (hmm0 i) (hx₀Y.trans (hpos i j _ le_rfl))
  set Dmax := ⌊2 * CR * (c₉ * Xr) ^ s⌋₊ with hDmax
  have hD : ∀ i j, costsVN pp i j ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) ≤
      costsVN pp i j (Anat : ℤ) + Dmax := by
    intro i j
    have hz1 := hpos i j (Anat : ℤ) le_rfl
    have hz2 := hpos i j ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (by omega)
    have hmi0 : (0 : ℝ) ≤ (pp.mm i : ℝ) := by exact_mod_cast hmm0 i
    have hLZ0 : (0 : ℝ) ≤ ((L + Z : ℕ) : ℝ) := Nat.cast_nonneg _
    refine (costs_VN_incr pp hss hcf hBp (fun x hx => (hRmono x x hx le_rfl).1) hCR i j
      (Anat : ℤ) ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (hx₀Y.trans hz1) (hY1.trans hz1) ?_
      (hVN i j _ le_rfl) (hVN i j _ (by omega))).trans
      (Nat.add_le_add_left (Nat.floor_mono ?_) _)
    · have : (((Anat : ℤ) : ℤ) : ℝ) ≤ (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; push_cast at hLZ0; linarith only [hLZ0]
      have := mul_le_mul_of_nonneg_left this hmi0
      linarith only [this]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by linarith only [hz2, hY0])
      refine hup i j _ (by omega) ?_
      push_cast; linarith only [hAL, hZY, hY1]
  have hTCc := costs_termchange_card hb pp (Anat : ℤ) L Lp Z hLp1 hmono Dmax hD
  have hDm : (Dmax : ℝ) ≤ (2 * CR * c₉ ^ s) * Xr ^ s := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_); rw [mul_pow]; ring
  have hq1 : (q fibOneA Lp : ℝ) ≤ ((A : ℝ) + 1) * q fibOneA (Lp - 1) := by
    have := cost_q_succ_le hb (Lp - 1)
    rw [Nat.sub_add_cancel hLp1] at this
    exact_mod_cast this
  have hDb := costs_D_bound (Dm := (Dmax : ℝ)) (q0 := (q fibOneA (Lp - 1) : ℝ))
    (q1 := (q fibOneA Lp : ℝ)) (Q := Q) (QJ := Q ^ Jt) (Tst := Xr ^ s * Y ^ (-(1 / 100 : ℝ)))
    (Xs := Xr ^ s) (Y := Y) (CR5 := 2 * CR * c₉ ^ s)
    (A := (A : ℝ)) hA0 (by positivity) hqLp hq1 hTQJ rfl hY1 hQ1.le hDm (by positivity)
  have hD' : (((Dmax + q fibOneA Lp) / q fibOneA (Lp - 1) : ℕ) : ℝ) + 1 ≤
      (2 * CR * c₉ ^ s * ((A : ℝ) + 1) + A + 2) * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ) := by
    have h1 : (((Dmax + q fibOneA Lp) / q fibOneA (Lp - 1) : ℕ) : ℝ) ≤
        ((Dmax : ℝ) + q fibOneA Lp) / q fibOneA (Lp - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := Dmax + q fibOneA Lp) (n := q fibOneA (Lp - 1))
      push_cast at this; exact this
    have hQY1 : 1 ≤ Q * Y ^ (1 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hQ1.le (Real.one_le_rpow hY1 (by norm_num))
    rw [← hQY]
    calc (((Dmax + q fibOneA Lp) / q fibOneA (Lp - 1) : ℕ) : ℝ) + 1
        ≤ (2 * CR * c₉ ^ s * ((A : ℝ) + 1) + A + 1) * Q * Y ^ (1 / 100 : ℝ) +
          Q * Y ^ (1 / 100 : ℝ) := by linarith only [h1, hDb, hQY1]
      _ = (2 * CR * c₉ ^ s * ((A : ℝ) + 1) + A + 2) * Q * Y ^ (1 / 100 : ℝ) := by ring
  have hTCerr := costs_tc_err (W := N ^ ((costsKw s : ℕ) : ℝ))
    (TC := ((sh.ng * sh.nS : ℕ) : ℝ) *
      ((Z : ℝ) * ((((Dmax + q fibOneA Lp) / q fibOneA (Lp - 1) : ℕ) : ℝ) + 1)))
    (Z := (Z : ℝ)) (D := (((Dmax + q fibOneA Lp) / q fibOneA (Lp - 1) : ℕ) : ℝ) + 1)
    (nS := ((sh.ng * sh.nS : ℕ) : ℝ)) (Bp := (csmp4Bp P : ℝ))
    (cD := 2 * CR * c₉ ^ s * ((A : ℝ) + 1) + A + 2) (ζ := ζ) (ε := ε) (τ := τ)
    (Kw := ((costsKw s : ℕ) : ℝ)) hY1 hζ0 (by linarith only [hε1]) hζKw hτ1
    (le_of_eq (hNp _)) (by positivity) le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _) hZb'
    (by positivity) hD' (Nat.cast_nonneg _) (by positivity)
  exact ⟨_, hTCc, hTCerr⟩

end GelfondSarnak.LocalLaws
