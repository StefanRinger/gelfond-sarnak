import GelfondSarnak.PisotOrbits.Statements
import GelfondSarnak.Pisot.TraceAddressProof
import GelfondSarnak.PisotNumeration.CXMorPrune
import GelfondSarnak.PisotOrbits.Criterion

/-!
# Theorem `c:trace-address` for every Pisot number and both reading directions

Paper, Theorem `c:trace-address` ("Let `β` be a Pisot number, allowing the integer case
`β = k ≥ 2`. [...] It may read in either direction and ignores additional high zeros. For
integral `β` one may take `m = 1`.").

* `ctrace_core`: the carry automaton of `Pisot.traceAddressTheorem_holds`
  (Pisot/TraceAddressProof.lean), copied and generalized: instead of `m > 2C_β` it only uses
  `|mv − Tr(Y)| < m/2` for the genuine greedy part `Y` of `mv` (in the original proof this is
  where `m > 2C_β` enters). The proof is the original one with `C_β` replaced by `m/2`.
* `ctrace_int_exact`: for integral `β = k` the greedy digits are exact, `Tr(Y) = Y = v`
  ("take `m = 1`, `Y = v`, `r = 0`").
* `ctrace_dir`: from the high-first automaton to either direction (`Pisot.lowFirst`).
* `cTraceAddress_holds : CTraceAddressStatement` and
  `cTraceAddressMorphic_holds : CTraceAddressMorphicStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open Classical GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.PisotNumeration

/-- Proof of Theorem `c:trace-address` (copy of `Pisot.traceAddressTheorem_holds`, generalized
to any `m ≥ 1` with `|mv − Tr(Y)| < m/2`): the finite carry automaton, high-first reading. -/
theorem ctrace_core {β : ℝ} (hP : IsPisot β) {L : Type} (A : AddressSystem L) (i0 : ℕ)
    (c : A.E → Fld β)
    (hc : ∀ e i, i0 ≤ i → ((A.cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (c e * gen β ^ i))
    (lab : ℕ → L) (hcov : ∀ v : ℕ, ∃ l y b, A.IsAddress v l y b)
    (hcons : ∀ v : ℕ, ∀ l y b, A.IsAddress v l y b → A.label y b = lab v)
    (m : ℕ) (hm1 : 1 ≤ m)
    (hgenm : ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
      |((m * v : ℕ) : ℝ) -
        (Algebra.trace ℚ (Fld β) (hornerK β (greedyDigitsAt β ((m * v : ℕ) : ℝ) K)) : ℝ)| <
          (m : ℝ) / 2) :
    ∃ (S : Type) (_ : Fintype S) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → L),
      ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
        lab v = o (M.run ((greedyDigitsAt β ((m * v : ℕ) : ℝ) K).map (digitLetter ⌊β⌋₊))
          M.initial) := by
  have hfact : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ1 : 1 < β := hP.2.1
  set q : ℕ := ⌊β⌋₊ with hq
  set Cβ : ℝ := (m : ℝ) / 2 with hCβ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hCβ1 : 0 ≤ Cβ := by positivity
  set Hc : ℝ := ∑ e : A.E, ∑ ψ : Emb β, ‖ψ (c e)‖ with hHc
  set H : ℝ := m * Hc + q with hH
  have hHc0 : 0 ≤ Hc := by positivity
  have hH0 : 0 ≤ H := by positivity
  set E1 := (Finset.univ : Finset (Emb β)).erase (realEmb β) with hE1
  have hγ : ∀ ψ ∈ E1, ‖ψ (gen β)‖ < 1 := fun ψ hψ =>
    norm_emb_gen_lt_one hP ψ (Finset.ne_of_mem_erase hψ)
  set R₁ : ℝ := ∑ ψ ∈ E1, H * (1 - ‖ψ (gen β)‖)⁻¹ with hR₁
  have hR₁0 : 0 ≤ R₁ := Finset.sum_nonneg fun ψ hψ =>
    mul_nonneg hH0 (inv_nonneg.mpr (by linarith [hγ ψ hψ]))
  set bmax : ℝ := ∑ y : A.V, ∑ b ∈ A.term y, |(b : ℝ)| with hbmax
  have hbmax0 : 0 ≤ bmax := by positivity
  set Ucq : ℚ := ∑ i ∈ Finset.range i0, ∑ e : A.E,
    |((A.cost e i : ℤ) : ℚ) - Algebra.trace ℚ (Fld β) (c e * gen β ^ i)| with hUcq
  have hUcq0 : 0 ≤ Ucq := by positivity
  have hcorr : ∀ w : List A.E, w.length ≤ i0 → |A.corr c w| ≤ Ucq := fun w hw =>
    (A.abs_corr_le c w).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hw) fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set X : ℝ := Cβ + m * (bmax + Ucq) + R₁ + H / (β - 1) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ H / (β - 1) := div_nonneg hH0 (by linarith)
    have : (0 : ℝ) ≤ Ucq := by exact_mod_cast hUcq0
    positivity
  set Rall : ℝ := X + R₁ with hRall
  have hRall0 : 0 ≤ Rall := by positivity
  obtain ⟨D, hD0, hDint⟩ := exists_common_multiple c
  set F : Set (Fld β) := carrySet D Rall with hF
  have hFfin : F.Finite := finite_carrySet hD0 Rall
  have h0F : (0 : Fld β) ∈ F := ⟨by simp [isIntegral_zero], fun ψ => by simp [hRall0]⟩
  set Bound : Set (A.Cfg β) := {cfg | cfg.2.1 ∈ F ∧ cfg.2.2.length ≤ i0} with hBound
  have hBfin : Bound.Finite := by
    refine ((Set.finite_univ (α := Option A.V)).prod
      (hFfin.prod (List.finite_length_le A.E i0))).subset ?_
    rintro ⟨q', z, w⟩ ⟨hz, hw⟩
    exact ⟨Set.mem_univ _, hz, hw⟩
  have hstep_sub : ∀ (d : ℕ) (s : Set (A.Cfg β)), s ⊆ Bound →
      A.stepSet c i0 m F d s ⊆ Bound := by
    rintro d s hs cfg' ⟨hFm, cfg, hcfg, x, -, rfl⟩
    refine ⟨hFm, ?_⟩
    cases x with
    | none => exact (hs hcfg).2
    | some e => exact length_lastN_le _ _
  have hinit_sub : A.initSet c i0 m F ⊆ Bound := by
    have : ∀ n, (A.stepSet c i0 m F 0)^[n] {A.cfg0} ⊆ Bound := by
      intro n
      induction n with
      | zero =>
        intro x hx
        rw [Function.iterate_zero_apply, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨h0F, Nat.zero_le _⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hstep_sub 0 _ ih
    rintro cfg ⟨n, hn⟩
    exact this n hn
  let S := {s : Set (A.Cfg β) // s ⊆ Bound}
  have hSfin : Finite S := (Set.Finite.finite_subsets hBfin).to_subtype
  let M : Automaton (q + 1) S :=
    { initial := ⟨A.initSet c i0 m F, hinit_sub⟩
      step := fun δ s => ⟨A.stepSet c i0 m F δ s.1, hstep_sub _ _ s.2⟩ }
  have hrun : ∀ (ds : List (Fin (q + 1))) (s : S), (M.run ds s).1 =
      (ds.map Fin.val).foldl (fun s d => A.stepSet c i0 m F d s) s.1 := by
    intro ds
    induction ds with
    | nil => intro s; rfl
    | cons δ ds ih => intro s; rw [Automaton.run_cons, ih]; rfl
  let Acc : A.Cfg β → ℤ → Prop := fun cfg b => b ∈ A.term (cfg.1.getD A.start) ∧
    |Algebra.trace ℚ (Fld β) cfg.2.1 + m * (b + A.corr c cfg.2.2)| < (m : ℚ) / 2
  let o : S → L := fun s => if h : ∃ cfg ∈ s.1, ∃ b, Acc cfg b then
    A.label ((Classical.choose h).1.getD A.start) (Classical.choose (Classical.choose_spec h).2)
    else lab 0
  refine ⟨S, Fintype.ofFinite S, M, o, ?_⟩
  intro v K hv
  set ds := greedyDigitsAt β ((m * v : ℕ) : ℝ) K with hds
  have hdsle : ∀ d ∈ ds, d ≤ q := greedyDigitsAt_le hβ1 (Nat.cast_nonneg _) K hv
  have hmap : (ds.map (digitLetter q)).map Fin.val = ds := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ds]
    exact List.map_congr_left fun d hd => digitLetter_val (hdsle d hd)
  set fin := ds.foldl (fun s d => A.stepSet c i0 m F d s) (A.initSet c i0 m F) with hfin
  have hfinal : (M.run (ds.map (digitLetter q)) M.initial).1 = fin := by
    rw [hrun, hmap]
  set Y := hornerK β ds with hY
  have hgen : |((m * v : ℕ) : ℝ) - (Algebra.trace ℚ (Fld β) Y : ℝ)| < Cβ := hgenm v K hv
  have htr_m : ∀ (z : Fld β), Algebra.trace ℚ (Fld β) ((m : Fld β) * z) =
      m * Algebra.trace ℚ (Fld β) z := by
    intro z
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  /- The key identity: `Tr(m ∑ c β^i − Y) + m(b + corr) = m v' − Tr(Y)`. -/
  have hkey : ∀ (l : List A.E) (b : ℤ),
      Algebra.trace ℚ (Fld β) ((m : Fld β) * A.pathC c l - Y) +
        m * (b + A.corr c (lastN i0 l)) =
      m * ((b + A.pathValue l : ℤ) : ℚ) - Algebra.trace ℚ (Fld β) Y := by
    intro l b
    rw [map_sub, htr_m]
    push_cast
    rw [A.value_eq c hc l]
    ring
  /- Soundness: every accepting configuration gives the label of `v`. -/
  have hsound : ∀ cfg ∈ fin, ∀ b, Acc cfg b → A.label (cfg.1.getD A.start) b = lab v := by
    rintro cfg hcfg b ⟨hb, hacc⟩
    obtain ⟨l, hl, -, hz, hw⟩ := A.inv_foldl_stepSet c i0 m F ds cfg hcfg
    rw [hz, hw, hkey] at hacc
    set v' : ℤ := b + A.pathValue l with hv'
    have hacc' : |(m : ℝ) * v' - (Algebra.trace ℚ (Fld β) Y : ℝ)| < m / 2 := by
      have := (Rat.cast_lt (K := ℝ)).mpr hacc
      push_cast at this
      exact this
    have h1 : |(m : ℝ) * v' - m * v| < m := by
      have h2 : |((m * v : ℕ) : ℝ) - (Algebra.trace ℚ (Fld β) Y : ℝ)| < m / 2 := hgen
      push_cast at h2
      calc |(m : ℝ) * v' - m * v|
          = |((m : ℝ) * v' - (Algebra.trace ℚ (Fld β) Y : ℝ)) -
              ((m : ℝ) * v - (Algebra.trace ℚ (Fld β) Y : ℝ))| := by ring_nf
        _ ≤ |(m : ℝ) * v' - (Algebra.trace ℚ (Fld β) Y : ℝ)| +
              |(m : ℝ) * v - (Algebra.trace ℚ (Fld β) Y : ℝ)| := abs_sub _ _
        _ < m / 2 + m / 2 := add_lt_add hacc' h2
        _ = m := by ring
    have h3 : |((v' - v : ℤ) : ℝ)| < 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos hm0] at h1
      push_cast
      nlinarith [abs_nonneg ((v' : ℝ) - v)]
    have h4 : |v' - (v : ℤ)| < 1 := by exact_mod_cast h3
    have hvv : v' = v := by
      rw [abs_lt] at h4
      omega
    exact hcons v l _ b ⟨hl, hb, by rw [← hvv]⟩
  /- Completeness: the genuine address gives an accepting configuration. -/
  have hex : ∃ cfg ∈ fin, ∃ b, Acc cfg b := by
    obtain ⟨l, y, b, hl, hb, hvl⟩ := hcov v
    set n := K + 1 with hn
    have hdslen : ds.length = n := by rw [hn]; simp [hds, greedyDigitsAt]
    set N := max n l.length with hN
    set Z := N - n with hZ
    set a := N - l.length with ha
    set xs : List (Option A.E) := List.replicate a none ++ l.map some with hxs
    set digs : List ℕ := List.replicate Z 0 ++ ds with hdigs
    have hxslen : xs.length = N := by simp [hxs]; omega
    have hdigslen : digs.length = N := by simp [hdigs, hdslen]; omega
    set P := xs.zip digs with hP_def
    have hPlen : P.length = N := by simp [hP_def, hxslen, hdigslen]
    have hPfst : P.map Prod.fst = xs := List.map_fst_zip (by omega)
    have hPsnd : P.map Prod.snd = digs := List.map_snd_zip (by omega)
    have hwalk : A.Walk none xs := A.walk_blanks_path l y hl a
    -- the carries
    let zt : ℕ → Fld β := fun t => (A.runFrom c i0 m A.cfg0 (P.take t)).2.1
    let η : ℕ → Fld β := fun t => (m : Fld β) * A.cx c (P.getD t (none, 0)).1 - (P.getD t (none, 0)).2
    have hz0 : zt 0 = 0 := rfl
    have hzrec : ∀ t < N, zt (t + 1) = gen β * zt t + η t := by
      intro t ht
      have htP : t < P.length := by omega
      simp only [zt, η]
      rw [List.take_succ_eq_append_getElem htP, A.runFrom_append]
      rw [show A.runFrom c i0 m (A.runFrom c i0 m A.cfg0 (P.take t)) [P[t]] =
        A.tr c i0 m (A.runFrom c i0 m A.cfg0 (P.take t)) P[t].1 P[t].2 from rfl, A.tr_carry]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htP, Option.getD_some]
    have hdig : ∀ t < N, (P.getD t (none, 0)).2 ≤ q := by
      intro t ht
      have htP : t < P.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htP, Option.getD_some]
      have hmem : P[t] ∈ P := List.getElem_mem htP
      have := (List.of_mem_zip (by rw [← hP_def]; exact hmem)).2
      rw [hdigs, List.mem_append] at this
      rcases this with h | h
      · have h0 : P[t].2 = 0 := List.eq_of_mem_replicate h
        omega
      · exact hdsle _ h
    have hcx : ∀ (ψ : Emb β) (x : Option A.E), ‖ψ (A.cx c x)‖ ≤ Hc := by
      intro ψ x
      cases x with
      | none => show ‖ψ 0‖ ≤ Hc; rw [map_zero, norm_zero]; exact hHc0
      | some e =>
        show ‖ψ (c e)‖ ≤ Hc
        calc ‖ψ (c e)‖ ≤ ∑ ψ' : Emb β, ‖ψ' (c e)‖ :=
              Finset.single_le_sum (f := fun ψ' : Emb β => ‖ψ' (c e)‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ ψ)
          _ ≤ Hc := Finset.single_le_sum (f := fun e : A.E => ∑ ψ' : Emb β, ‖ψ' (c e)‖)
                (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ e)
    have hηb : ∀ (ψ : Emb β), ∀ t < N, ‖ψ (η t)‖ ≤ H := by
      intro ψ t ht
      refine (norm_emb_natCast_mul_sub ψ m _ _).trans ?_
      have h1 := hcx ψ (P.getD t (none, 0)).1
      have h2 : ((P.getD t (none, 0)).2 : ℝ) ≤ q := by exact_mod_cast hdig t ht
      simp only [hH]
      gcongr
    -- stable conjugates
    have hstable : ∀ ψ ∈ E1, ∀ t ≤ N, ‖ψ (zt t)‖ ≤ H * (1 - ‖ψ (gen β)‖)⁻¹ := by
      intro ψ hψ
      refine norm_le_of_forward (hγ ψ hψ) hH0 N (fun t => ψ (zt t)) (fun t => ψ (η t))
        (by show ψ (zt 0) = 0; rw [hz0, map_zero]) (fun t ht => ?_) (fun t ht => hηb ψ t ht)
      show ψ (zt (t + 1)) = ψ (gen β) * ψ (zt t) + ψ (η t)
      rw [hzrec t ht, map_add, map_mul]
    have hstableR : ∀ ψ ∈ E1, ∀ t ≤ N, ‖ψ (zt t)‖ ≤ R₁ := fun ψ hψ t ht =>
      (hstable ψ hψ t ht).trans (Finset.single_le_sum
        (f := fun ψ => H * (1 - ‖ψ (gen β)‖)⁻¹)
        (fun ψ hψ => mul_nonneg hH0 (inv_nonneg.mpr (by linarith [hγ ψ hψ]))) hψ)
    -- the final configuration
    have hPN : P.take N = P := List.take_of_length_le (by omega)
    set cfgN := A.runFrom c i0 m A.cfg0 P with hcfgN
    have hzN : zt N = (m : Fld β) * A.pathC c l - Y := by
      simp only [zt]
      rw [hPN, A.runFrom_carry, hPfst, hPsnd, hxs, A.hornerC_blanks_path, hdigs,
        AddressSystem.hornerK_zeros_append]
      simp [AddressSystem.cfg0, hY]
    have hwN : cfgN.2.2 = lastN i0 l := by
      have hro : ∀ l : List A.E, (l.map some).reduceOption = l := by
        intro l
        induction l with
        | nil => rfl
        | cons e l ih => rw [List.map_cons, List.reduceOption_cons_of_some, ih]
      rw [hcfgN, A.runFrom_window c i0 m A.cfg0 P (Nat.zero_le _), hPfst, hxs]
      show lastN i0 (([] : List A.E) ++ _) = _
      rw [List.reduceOption_append, List.reduceOption_replicate_none, hro, List.nil_append,
        List.nil_append]
    have hyN : cfgN.1.getD A.start = y := by
      rw [hcfgN, A.runFrom_fst, hPfst, hxs, A.walkEnd_blanks]
      exact A.walkEnd_path l (A.cfg0).1 y hl
    -- the trace identity at the end
    have hTrN : Algebra.trace ℚ (Fld β) (zt N) + m * (b + A.corr c (lastN i0 l)) =
        m * (v : ℚ) - Algebra.trace ℚ (Fld β) Y := by
      rw [hzN, hkey, ← hvl]
      push_cast
      ring
    have hTrNR : |(Algebra.trace ℚ (Fld β) (zt N) : ℝ) + m * (b + (A.corr c (lastN i0 l) : ℝ))|
        < Cβ := by
      have := congrArg (fun x : ℚ => (x : ℝ)) hTrN
      push_cast at this
      rw [this]
      push_cast at hgen
      exact hgen
    have hbb : |(b : ℝ)| ≤ bmax :=
      (Finset.single_le_sum (f := fun b : ℤ => |(b : ℝ)|) (fun _ _ => abs_nonneg _) hb).trans
        (Finset.single_le_sum (f := fun y : A.V => ∑ b ∈ A.term y, |(b : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ y))
    have hcc : |(A.corr c (lastN i0 l) : ℝ)| ≤ (Ucq : ℝ) := by
      have := hcorr (lastN i0 l) (length_lastN_le _ _)
      exact_mod_cast this
    have hTrAbs : |(Algebra.trace ℚ (Fld β) (zt N) : ℝ)| ≤ Cβ + m * (bmax + Ucq) := by
      have h1 : |(m : ℝ) * (b + (A.corr c (lastN i0 l) : ℝ))| ≤ m * (bmax + Ucq) := by
        rw [abs_mul, abs_of_pos hm0]
        gcongr
        exact (abs_add_le _ _).trans (add_le_add hbb hcc)
      have h2 := abs_sub_abs_le_abs_sub (Algebra.trace ℚ (Fld β) (zt N) : ℝ)
        (-((m : ℝ) * (b + (A.corr c (lastN i0 l) : ℝ))))
      rw [sub_neg_eq_add, abs_neg] at h2
      linarith
    have hrealN : |((zt N : Fld β) : ℝ)| ≤ Cβ + m * (bmax + Ucq) + R₁ := by
      have htr := trace_eq_real_add (zt N)
      have hre := congrArg Complex.re htr
      simp only [Complex.ofReal_re, Complex.add_re] at hre
      have hE : |(∑ ψ ∈ E1, ψ (zt N)).re| ≤ R₁ := by
        refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
        exact Finset.sum_le_sum fun ψ hψ => hstable ψ hψ N le_rfl
      have : ((zt N : Fld β) : ℝ) = (Algebra.trace ℚ (Fld β) (zt N) : ℝ) -
          (∑ ψ ∈ E1, ψ (zt N)).re := by
        have h' : ((Algebra.trace ℚ (Fld β) (zt N) : ℚ) : ℂ).re =
            (Algebra.trace ℚ (Fld β) (zt N) : ℝ) := by simp
        rw [h'] at hre
        linarith
      rw [this]
      refine (abs_sub _ _).trans ?_
      linarith
    -- physical coordinate by backward solving
    have hphys : ∀ t ≤ N, |((zt t : Fld β) : ℝ)| ≤ X := by
      have := abs_le_of_backward hβ1 hH0 N (fun t => ((zt t : Fld β) : ℝ))
        (fun t => ((η t : Fld β) : ℝ)) (fun t ht => by
          show ((zt (t + 1) : Fld β) : ℝ) = β * ((zt t : Fld β) : ℝ) + ((η t : Fld β) : ℝ)
          rw [hzrec t ht]
          push_cast
          rw [coe_gen]) (fun t ht => by
          have := hηb (realEmb β) t ht
          simpa [realEmb_apply, Complex.norm_real] using this) hrealN
      intro t ht
      have h := this t ht
      simp only [hX]
      linarith
    -- integrality
    have hint : ∀ t, t ≤ N → IsIntegral ℤ ((D : Fld β) * zt t) := by
      intro t
      induction t with
      | zero => intro _; simp [hz0, isIntegral_zero]
      | succ t ih =>
        intro ht
        rw [hzrec t (by omega)]
        have hcxD : IsIntegral ℤ ((D : Fld β) * A.cx c (P.getD t (none, 0)).1) := by
          cases (P.getD t (none, 0)).1 with
          | none => simp [AddressSystem.cx, isIntegral_zero]
          | some e => exact hDint e
        have : (D : Fld β) * (gen β * zt t + η t) = gen β * ((D : Fld β) * zt t) +
            ((m : Fld β) * ((D : Fld β) * A.cx c (P.getD t (none, 0)).1) -
              (D : Fld β) * ((P.getD t (none, 0)).2 : Fld β)) := by
          simp only [η]; ring
        rw [this]
        exact (isIntegral_gen.mul (ih (by omega))).add
          (((isIntegral_natCast _).mul hcxD).sub ((isIntegral_intCast _).mul
            (isIntegral_natCast _)))
    have hzF : ∀ t ≤ N, zt t ∈ F := by
      intro t ht
      refine ⟨hint t ht, fun ψ => ?_⟩
      by_cases hψ : ψ = realEmb β
      · subst hψ
        rw [realEmb_apply, Complex.norm_real, Real.norm_eq_abs]
        have := hphys t ht
        simp only [hRall]
        linarith
      · have := hstableR ψ (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ _⟩) t ht
        simp only [hRall]
        linarith
    -- membership: high zeros first (initial state), then the digits
    have hZN : Z ≤ N := by omega
    set P₁ := P.take Z with hP₁
    set P₂ := P.drop Z with hP₂
    have hP₁len : P₁.length = Z := by rw [hP₁, List.length_take, hPlen]; omega
    have hP₁snd : P₁.map Prod.snd = List.replicate Z 0 := by
      rw [hP₁, List.map_take, hPsnd, hdigs, List.take_left' (by simp)]
    have hP₂snd : P₂.map Prod.snd = ds := by
      rw [hP₂, List.map_drop, hPsnd, hdigs, List.drop_left' (by simp)]
    have hwalk' := A.walk_append none (P₁.map Prod.fst) (P₂.map Prod.fst) (by
      rw [← List.map_append, List.take_append_drop, hPfst]; exact hwalk)
    have hrep : ∀ (k : ℕ) (s : Set (A.Cfg β)),
        (List.replicate k 0).foldl (fun s d => A.stepSet c i0 m F d s) s =
          (A.stepSet c i0 m F 0)^[k] s := by
      intro k
      induction k with
      | zero => intro s; rfl
      | succ k ih =>
        intro s
        rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]
    have hmem1 : A.runFrom c i0 m A.cfg0 P₁ ∈ A.initSet c i0 m F := by
      have := A.mem_foldl_stepSet c i0 m F P₁ A.cfg0 {A.cfg0} rfl hwalk'.1 (by
        intro t ht1 ht2
        rw [hP₁, List.take_take, min_eq_left (by omega)]
        exact hzF t (by omega))
      rw [hP₁snd, hrep] at this
      exact ⟨Z, this⟩
    have hmem2 : cfgN ∈ fin := by
      have hfst1 : (A.runFrom c i0 m A.cfg0 P₁).1 = A.walkEnd none (P₁.map Prod.fst) :=
        A.runFrom_fst c i0 m A.cfg0 P₁
      have := A.mem_foldl_stepSet c i0 m F P₂ _ _ hmem1 (by rw [hfst1]; exact hwalk'.2) (by
        intro t ht1 ht2
        rw [← A.runFrom_append, hP₁, hP₂, ← List.take_add]
        rw [hP₂, List.length_drop, hPlen] at ht2
        exact hzF _ (by omega))
      rw [hP₂snd, ← A.runFrom_append, hP₁, hP₂, List.take_append_drop] at this
      exact this
    refine ⟨cfgN, hmem2, b, ?_, ?_⟩
    · rw [hyN]; exact hb
    · have hz' : cfgN.2.1 = zt N := by
        show (A.runFrom c i0 m A.cfg0 P).2.1 = (A.runFrom c i0 m A.cfg0 (P.take N)).2.1
        rw [hPN]
      rw [hz', hwN, hTrN]
      have h2 : |((m * v : ℕ) : ℝ) - (Algebra.trace ℚ (Fld β) Y : ℝ)| < m / 2 := hgen
      have h3 : |((m * (v : ℚ) - Algebra.trace ℚ (Fld β) Y : ℚ) : ℝ)| < ((m / 2 : ℚ) : ℝ) := by
        push_cast at h2 ⊢; exact h2
      exact_mod_cast h3
  -- conclusion
  show lab v = o (M.run _ M.initial)
  simp only [o]
  split_ifs with h
  · have hmem := hfinal.subset (Classical.choose_spec h).1
    exact (hsound _ hmem _ (Classical.choose_spec (Classical.choose_spec h).2)).symm
  · obtain ⟨cfg, hcfg, hb⟩ := hex
    exact absurd ⟨cfg, hfinal.symm.subset hcfg, hb⟩ h

/-! ### Both reading directions -/

/-- Paper: c:trace-address ("It may read in either direction"): a high-first automaton gives
an automaton for each reading direction (`creadOriented .lowFirst` reverses the word; the
low-first machine is `Pisot.lowFirst`). -/
theorem ctrace_dir {q : ℕ} {L S : Type} [Finite S] (M : Automaton (q + 1) S) (o : S → L)
    (dir : CReadDir) :
    ∃ (S' : Type) (_ : Fintype S') (M' : Automaton (q + 1) S') (o' : S' → L),
      ∀ w : List (Fin (q + 1)), o' (M'.run (creadOriented dir w) M'.initial) = o (M.run w M.initial) := by
  cases dir with
  | highFirst => exact ⟨S, Fintype.ofFinite S, M, o, fun w => rfl⟩
  | lowFirst =>
    refine ⟨S → S, Fintype.ofFinite _, lowFirst M, fun T => o (T M.initial), fun w => ?_⟩
    show o ((lowFirst M).run w.reverse id M.initial) = o (M.run w M.initial)
    rw [lowFirst_run, List.reverse_reverse]
    rfl

/-! ### The integral case: exact greedy digits -/

/-- For `β = n ∈ ℤ` every embedding of `ℚ(β)` is the real one. -/
theorem cemb_eq_real_of_int {β : ℝ} [Fact (IsIntegral ℤ β)] {n : ℤ} (hn : (n : ℝ) = β)
    (ψ : Emb β) : ψ = realEmb β := by
  apply eq_realEmb_of_gen
  have h := aeval_emb_gen ψ
  have hmin : minpoly ℤ β = Polynomial.X - Polynomial.C n := by
    rw [← hn, show (n : ℝ) = algebraMap ℤ ℝ n from (eq_intCast _ n).symm]
    exact minpoly.eq_X_sub_C_of_algebraMap_inj n (algebraMap ℤ ℝ).injective_int
  rw [hmin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero, algebraMap_int_eq,
    eq_intCast] at h
  rw [h]
  subst hn
  push_cast
  rfl

/-- Horner values of digit strings in an integer base are integers. -/
theorem chornerR_int (n : ℤ) (l : List ℕ) : ∃ z : ℤ, hornerR (n : ℝ) l = z := by
  have key : ∀ (l : List ℕ) (a : ℤ), ∃ z : ℤ,
      l.foldl (fun (a : ℝ) (d : ℕ) => (n : ℝ) * a + (d : ℝ)) (a : ℝ) = z := by
    intro l
    induction l with
    | nil => intro a; exact ⟨a, rfl⟩
    | cons d l ih =>
      intro a
      obtain ⟨z, hz⟩ := ih (n * a + d)
      exact ⟨z, by rw [List.foldl_cons]; push_cast at hz ⊢; exact hz⟩
  obtain ⟨z, hz⟩ := key l 0
  exact ⟨z, by rw [hornerR]; push_cast at hz; exact hz⟩

/-- Paper: proof of c:trace-address ("For integral `β`, take `m = 1`, `Y = v`, `r = 0`"):
in an integer base the genuine greedy digits of a nonnegative integer are exact and
`Tr(Y) = Y = x`. -/
theorem ctrace_int_exact {β : ℝ} (hP : IsPisot β) {n : ℤ} (hn : (n : ℝ) = β) (x K : ℕ)
    (hx : (x : ℝ) < β ^ (K + 1)) :
    (Algebra.trace ℚ (Fld β) (hornerK β (greedyDigitsAt β (x : ℝ) K)) : ℝ) = x := by
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  set Y := hornerK β (greedyDigitsAt β (x : ℝ) K) with hY
  have hE : Finset.univ.erase (realEmb β) = (∅ : Finset (Emb β)) := by
    ext ψ
    simp [cemb_eq_real_of_int hn ψ]
  have htr := trace_eq_real_add Y
  rw [hE, Finset.sum_empty, add_zero] at htr
  have htrR : (Algebra.trace ℚ (Fld β) Y : ℝ) = (Y : ℝ) := by
    have := congrArg Complex.re htr
    simpa using this
  rw [htrR, hY, coe_hornerK]
  obtain ⟨z, hz⟩ := chornerR_int n (greedyDigitsAt β (x : ℝ) K)
  have hsub := sub_hornerR_greedy hP.2.1 (Nat.cast_nonneg x) K hx
  rw [← hn] at hsub
  rw [← hn, hz] at *
  rw [hz] at hsub
  have h1 : (0 : ℤ) ≤ (x : ℤ) - z := by exact_mod_cast hsub.1
  have h2 : (x : ℤ) - z < 1 := by exact_mod_cast hsub.2
  have : z = x := by omega
  rw [this]; simp

/-! ### The theorem -/

/-- Paper: Theorem `c:trace-address`, main clause, for every Pisot number (integral case
with `m = 1`) and both reading directions. -/
theorem cTraceAddress_holds : CTraceAddressStatement := by
  intro β hP L A i0 c hc lab hcov hcons
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  obtain ⟨m, hm1, hmint, hgen⟩ : ∃ m : ℕ, 1 ≤ m ∧ ((∃ n : ℤ, (n : ℝ) = β) → m = 1) ∧
      ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
        |((m * v : ℕ) : ℝ) -
          (Algebra.trace ℚ (Fld β) (hornerK β (greedyDigitsAt β ((m * v : ℕ) : ℝ) K)) : ℝ)| <
            (m : ℝ) / 2 := by
    by_cases hint : ∃ n : ℤ, (n : ℝ) = β
    · obtain ⟨n, hn⟩ := hint
      refine ⟨1, le_rfl, fun _ => rfl, fun v K hv => ?_⟩
      rw [ctrace_int_exact hP hn (1 * v) K hv, sub_self, abs_zero]
      norm_num
    · obtain ⟨m, hm1, hmC⟩ : ∃ m : ℕ, 1 ≤ m ∧ 2 * traceConst β < m :=
        ⟨⌈2 * traceConst β⌉₊ + 1, by omega, by push_cast; linarith [Nat.le_ceil (2 * traceConst β)]⟩
      refine ⟨m, hm1, fun h => absurd h hint, fun v K hv => ?_⟩
      have := abs_sub_trace_hornerK_lt hP (Nat.cast_nonneg (m * v)) K hv
      linarith
  obtain ⟨S, hS, M, o, hM⟩ := ctrace_core hP A i0 c hc lab hcov hcons m hm1 hgen
  refine ⟨m, hm1, hmint, fun dir => ?_⟩
  have : Finite S := Finite.of_fintype S
  obtain ⟨S', hS', M', o', hM'⟩ := ctrace_dir M o dir
  exact ⟨S', hS', M', o', fun v K hv => by rw [hM', hM v K hv]⟩

/-- Paper: Theorem `c:trace-address`, "In particular" clause: under `M^{i₀}f(M)u = 0` on the
reachable letters (`f` the minimal polynomial of the Pisot number `β`, integral `β` included,
erasures allowed), the morphic word is read by a finite automaton on the greedy digits of `mv`,
in either direction (`m = 1` for integral `β`). -/
theorem cTraceAddressMorphic_holds : CTraceAddressMorphicStatement := by
  intro P β hP hcrit
  have htr := (cTraceCriterionTrace_holds P β hP).1 hcrit
  obtain ⟨i0, cE, hcE⟩ := cxmor_trace P htr
  exact cTraceAddress_holds β hP ℂ (cxmorSys P) i0 cE hcE P.word
    (fun v => by
      obtain ⟨l, y, b, h⟩ := P.exists_address v
      exact ⟨l, y, b, (cxmor_isAddress_iff P v l y b).2 h⟩)
    (fun v l y b h => P.word_eq_label_of_address v l y b ((cxmor_isAddress_iff P v l y b).1 h))

end GelfondSarnak.PisotOrbits
