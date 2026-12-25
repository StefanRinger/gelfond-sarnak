import GelfondSarnak.Pisot.AddressMachine

/-!
# Proof of Theorem `c:trace-address` (main clause, nonintegral Pisot base)

Paper, Section `sec:pisot`, proof of Theorem `c:trace-address` (VC25). With
`C_β = 1 + ⌊β⌋ ∑_{γ≠β} (1 − |γ|)⁻¹` choose an integer `m > 2C_β`; the genuine greedy part `Y`
of `mv` satisfies `|mv − Tr(Y)| < C_β` (`abs_sub_trace_hornerK_lt`). The machine guesses an
address path synchronized with the digits by high blanks and runs the carry
`z ← βz + (m c_e − d)`. At the end, with the last `i₀` edges and the terminal choice `b`,
`Tr(z) + m(b + corr) = m v' − Tr(Y)` for the value `v'` of the guessed address; acceptance
asks `|m v' − Tr(Y)| < m/2`, which forces `v' = v` (this replaces the residue test modulo `m`
of the paper by the equivalent closeness test; both pin down `r = mv − Tr(Y)`).
Every stable conjugate of a carry is bounded by `H/(1 − |γ|)`, and for an accepting path
the physical coordinate is bounded by solving backward from the endpoint (`abs_le_of_backward`).
Together with a common denominator `D` the carries of accepting paths lie in a finite set
`F` (`finite_carrySet`: the embedding lattice leaves finitely many states); departures are
rejected. The subset construction over the finitely many configurations gives the
deterministic machine; the initial macro state contains everything reached by high zero digits,
so the output does not depend on the number of places.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

open Classical GelfondSarnak.Automata

/-! ### Geometric bounds for the carries -/

/-- Forward bound for a stable conjugate: `‖z_t‖ ≤ H / (1 − |γ|)`. -/
theorem norm_le_of_forward {γ : ℂ} (hγ : ‖γ‖ < 1) {H : ℝ} (hH : 0 ≤ H) (N : ℕ)
    (z η : ℕ → ℂ) (h0 : z 0 = 0) (hrec : ∀ t < N, z (t + 1) = γ * z t + η t)
    (hη : ∀ t < N, ‖η t‖ ≤ H) : ∀ t ≤ N, ‖z t‖ ≤ H * (1 - ‖γ‖)⁻¹ := by
  have h1 : 0 < 1 - ‖γ‖ := by linarith
  intro t
  induction t with
  | zero => intro _; rw [h0, norm_zero]; positivity
  | succ t ih =>
    intro ht
    rw [hrec t (by omega)]
    calc ‖γ * z t + η t‖ ≤ ‖γ‖ * ‖z t‖ + H := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          gcongr
          exact hη t (by omega)
      _ ≤ ‖γ‖ * (H * (1 - ‖γ‖)⁻¹) + H := by gcongr; exact ih (by omega)
      _ = H * (1 - ‖γ‖)⁻¹ := by field_simp; ring

/-- Backward bound for the physical coordinate: solving `x_{t+1} = βx_t + e_t` backward from
`|x_N| ≤ R` gives `|x_t| ≤ R + H/(β − 1)`. -/
theorem abs_le_of_backward {β : ℝ} (hβ : 1 < β) {H R : ℝ} (hH : 0 ≤ H) (N : ℕ) (x e : ℕ → ℝ)
    (hrec : ∀ t < N, x (t + 1) = β * x t + e t) (he : ∀ t < N, |e t| ≤ H) (hN : |x N| ≤ R) :
    ∀ t ≤ N, |x t| ≤ R + H / (β - 1) := by
  have hb : 0 < β - 1 := by linarith
  have hR : 0 ≤ R := (abs_nonneg _).trans hN
  have hHb : 0 ≤ H / (β - 1) := div_nonneg hH hb.le
  have key : ∀ k ≤ N, |x (N - k)| ≤ R + H / (β - 1) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.sub_zero]; linarith
    | succ k ih =>
      intro hk
      have hk' := ih (by omega)
      have ht : N - k = (N - (k + 1)) + 1 := by omega
      rw [ht] at hk'
      set t := N - (k + 1)
      have hx := hrec t (by omega)
      have het := he t (by omega)
      have hxt : x t = (x (t + 1) - e t) / β := by
        rw [hx]; field_simp; ring
      rw [hxt, abs_div, abs_of_pos (by linarith : (0 : ℝ) < β), div_le_iff₀ (by linarith)]
      have h3 : |x (t + 1) - e t| ≤ |x (t + 1)| + |e t| := abs_sub _ _
      have h4 : H ≤ (β - 1) * (R + H / (β - 1)) := by
        rw [mul_add, mul_div_cancel₀ _ hb.ne']
        nlinarith
      nlinarith
  intro t ht
  have := key (N - t) (by omega)
  rwa [Nat.sub_sub_self ht] at this

/-! ### Common denominators and the finite carry set -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A common denominator `D` with `D c_e` integral for all edges. -/
theorem exists_common_multiple {E : Type} [Fintype E] (c : E → Fld β) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ e, IsIntegral ℤ ((D : Fld β) * c e) := by
  choose De hDe hint using fun e => exists_integral_multiple (c e)
  refine ⟨∏ e, De e, Finset.prod_ne_zero_iff.mpr fun e _ => hDe e, fun e => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
  have : (((De e * ∏ e' ∈ Finset.univ.erase e, De e' : ℤ)) : Fld β) * c e =
      ((∏ e' ∈ Finset.univ.erase e, De e' : ℤ) : Fld β) * ((De e : Fld β) * c e) := by
    push_cast; ring
  rw [this]
  exact (isIntegral_intCast _).mul (hint e)

/-- The carry set: `D z` integral and all conjugates bounded by `R`. -/
def carrySet (D : ℤ) (R : ℝ) : Set (Fld β) :=
  {z | IsIntegral ℤ ((D : Fld β) * z) ∧ ∀ ψ : Emb β, ‖ψ z‖ ≤ R}

/-- The embedding lattice leaves finitely many carries. -/
theorem finite_carrySet {D : ℤ} (hD : D ≠ 0) (R : ℝ) : (carrySet D R : Set (Fld β)).Finite := by
  have hD' : (D : Fld β) ≠ 0 := Int.cast_ne_zero.mpr hD
  refine ((finite_integral_bounded (β := β) (|(D : ℝ)| * R)).preimage
    (mul_right_injective₀ hD').injOn).subset ?_
  rintro z ⟨hz, hb⟩
  refine ⟨hz, fun ψ => ?_⟩
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (hb ψ) (abs_nonneg _)

omit [Fact (IsIntegral ℤ β)] in
theorem norm_emb_natCast_mul_sub (ψ : Emb β) (m d : ℕ) (x : Fld β) :
    ‖ψ ((m : Fld β) * x - d)‖ ≤ m * ‖ψ x‖ + d := by
  rw [map_sub, map_mul, map_natCast, map_natCast]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]

/-! ### The theorem -/

/-- Paper, Appendix C, Theorem `c:trace-address`, main clause, for a nonintegral Pisot base
and high-first reading: the finite carry automaton. -/
theorem traceAddressTheorem_holds : TraceAddressTheorem := by
  intro β hP _ L A i0 c hc lab hcov hcons
  have hfact : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ1 : 1 < β := hP.2.1
  set q : ℕ := ⌊β⌋₊ with hq
  set Cβ : ℝ := traceConst β with hCβ
  have hCβ1 : 1 ≤ Cβ := by
    have : 0 ≤ (q : ℝ) * ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
        (1 - ‖ψ (gen β)‖)⁻¹ := by
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun ψ hψ => ?_)
      exact inv_nonneg.mpr (by linarith [norm_emb_gen_lt_one hP ψ (Finset.ne_of_mem_erase hψ)])
    simp only [hCβ, traceConst]
    linarith
  obtain ⟨m, hm1, hmC⟩ : ∃ m : ℕ, 1 ≤ m ∧ 2 * Cβ < m :=
    ⟨⌈2 * Cβ⌉₊ + 1, by omega, by push_cast; linarith [Nat.le_ceil (2 * Cβ)]⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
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
  refine ⟨m, hm1, S, Fintype.ofFinite S, M, o, ?_⟩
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
  have hgen : |((m * v : ℕ) : ℝ) - (Algebra.trace ℚ (Fld β) Y : ℝ)| < Cβ :=
    abs_sub_trace_hornerK_lt hP (Nat.cast_nonneg _) K hv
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
      have h2 : |((m * v : ℕ) : ℝ) - (Algebra.trace ℚ (Fld β) Y : ℝ)| < m / 2 := by linarith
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
      have h2 : |((m * v : ℕ) : ℝ) - (Algebra.trace ℚ (Fld β) Y : ℝ)| < m / 2 := by linarith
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

end

end GelfondSarnak.Pisot
