import GelfondSarnak.Morphic.RationalPairingSplit
import GelfondSarnak.Morphic.TransitionRows

/-!
# Theorem `d:logphase` from Proposition `d:log-factors`

Paper, Theorem d:logphase, first paragraph of the proof: "Apply the fixed recodings of
Lemmas d:erasure and d:cylinder-recoding [...]. Translate an arbitrary two-sided cylinder first,
and use uniform approximation for continuous functions. Take `q = D` times a period of `b`. An
occurrence of the sampled factor uses positions `r = Dn + h` with arbitrary `h`. Encode the
condition `D ∣ r − h` and the multiplier `b((r − h)/D)` in the numerical letters, using the
finitely many `h mod q`. On these positions the phase is `D^{−it}(r − h)^{it}`. Thus it suffices
to prove the following claim, after increasing the scale by the fixed factor `D` and discarding
an initial interval of relative length `δ`."

The claim is Proposition d:log-factors, `LogFactors`; the recoding with cylinder observations and
absolute position residues is Lemma d:cylinder-recoding, `CylinderRecoding`. The orbit closure
consists of one-sided sequences, so forward cylinders suffice; every window of a point of the orbit
closure is a factor of the word (`exists_window_eq`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

/-! ### The statements -/

/-- Statement, proved (`logFactors_of` in `LogFactorsProof.lean`, from `WordGrowthType`,
`ExponentialPhase`, `PolynomialFactorPhase` and `OrderedListPhase`). Paper, Proposition
d:log-factors: "Let `0 < δ < 1` be fixed, `s = N/|t| → ∞`,
and `s/N → 0`. Give the output letters fixed complex values of modulus at most one. For every
factor of length `H`, placed consecutively at real positions `A, A+1, …, A+H−1` in `[δN, N]`,
`∑_{r<H} v_r (A+r)^{it} = o(N)` uniformly over factors and placements." The factors are those of
the (numerical) morphic word `P.word`; `s → ∞` and `s/N → 0` are `|t|/N → 0` and `|t| → ∞`. -/
def LogFactors : Prop :=
  ∀ P : MorphicPresentation, (∀ n, ‖P.word n‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ (N : ℕ → ℕ) (t : ℕ → ℝ), Tendsto N atTop atTop → Tendsto (fun j => |t j|) atTop atTop →
    Tendsto (fun j => |t j| / N j) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ (p H : ℕ) (A : ℝ), δ * N j ≤ A → A + H ≤ N j + 1 →
      ‖∑ r ∈ Finset.range H, P.word (p + r) *
          Complex.exp (((t j * Real.log (A + r) : ℝ) : ℂ) * Complex.I)‖ ≤ ε * N j

/-- Statement, proved (`cylinderRecoding_holds` in `CylinderRecodingProof.lean`). Paper, Lemma
d:cylinder-recoding ("Cylinders and position residues"):
"Starting from a nonerasing presentation, any fixed forward cylinder observation can be presented
as a numerical morphic word by a nonerasing substitution and output morphism. [...] Absolute output
position modulo a fixed integer can also be recorded by a finite alphabet enlargement, after
absorbing a fixed initial level and taking a fixed power." Here in the combined form used for
d:logphase: for a width `L`, a modulus `q` and an observation `Φ(r mod q, w_{[r, r+L)})`, the
observed sequence is a morphic word (every morphic word has a nonerasing presentation,
`exists_nonerasing`). -/
def CylinderRecoding : Prop :=
  ∀ (P : MorphicPresentation) (L q : ℕ), 1 ≤ q → ∀ Φ : ℕ → (Fin L → ℂ) → ℂ,
    (∀ r u, Φ (r + q) u = Φ r u) →
    ∃ P' : MorphicPresentation, ∀ n, P'.word n = Φ n (fun i => P.word (n + i))

/-! ### Windows and sums -/

/-- Every window of a point of the orbit closure is a factor of the word. -/
theorem MorphicPresentation.exists_window_eq (P : MorphicPresentation) {x : ℕ → ℂ}
    (hx : x ∈ P.orbitClosure) (L : ℕ) : ∃ m, ∀ i < L, x i = P.word (m + i) := by
  set π : (ℕ → ℂ) → (Fin L → ℂ) := fun y i => y i with hπ
  have hcont : Continuous π := continuous_pi fun i => continuous_apply _
  set V : Set (Fin L → ℂ) := Set.range fun m : ℕ => fun i : Fin L => P.word (m + i) with hV
  have hfin : V.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin L => (P.outputAlphabet : Set ℂ))
      fun _ => P.outputAlphabet.finite_toSet).subset ?_
    rintro _ ⟨m, rfl⟩ i _
    exact P.word_mem_outputAlphabet _
  have hsub : π '' P.orbitClosure ⊆ V := by
    refine (image_closure_subset_closure_image hcont).trans ?_
    rw [hfin.isClosed.closure_subset_iff]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨m, ?_⟩
    funext i
    show P.word (m + i) = (MorphicPresentation.seqShift^[m] P.word) i
    rw [MorphicPresentation.seqShift_iterate, add_comm]
  obtain ⟨m, hm⟩ := hsub ⟨x, hx, rfl⟩
  exact ⟨m, fun i hi => (congrFun hm ⟨i, hi⟩).symm⟩

/-- A sum over `[0, DK]` of a sequence supported on multiples of `D`. -/
theorem sum_range_mul_add_one_of_support {f : ℕ → ℂ} {D : ℕ} (hD : 1 ≤ D)
    (hf : ∀ r, r % D ≠ 0 → f r = 0) (K : ℕ) :
    ∑ r ∈ Finset.range (D * K + 1), f r = ∑ k ∈ Finset.range (K + 1), f (D * k) := by
  have hinj : ∀ a ∈ Finset.range (K + 1), ∀ b ∈ Finset.range (K + 1), D * a = D * b → a = b :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have := Finset.mem_range.mp hk
    rw [Finset.mem_range]
    have : D * k ≤ D * K := Nat.mul_le_mul_left D (by omega)
    omega
  · intro r hr hnot
    apply hf
    intro h0
    apply hnot
    refine Finset.mem_image.mpr ⟨r / D, ?_, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)⟩
    rw [Finset.mem_range]
    have hr' : r ≤ D * K := by have := Finset.mem_range.mp hr; omega
    have : r / D ≤ K := Nat.div_le_of_le_mul hr'
    omega

/-! ### The reduction -/

theorem norm_cexp_phase (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- Paper: Theorem d:logphase from Proposition d:log-factors and Lemma d:cylinder-recoding
(the reduction in the first paragraph of its proof: uniform cylinder approximation, windows
of the orbit closure as factors of the word, the recoded words
`1_{D ∣ r−h} b((r−h)/D) F(w_{[r, r+H)})` for the finitely many `h mod Dq`, the phase
`n^{it} = D^{−it}(Dn)^{it}`, the scale `DN` and the discarded initial interval of relative
length `δ`). This proves `LogPhase` from `LogFactors` and `CylinderRecoding`. -/
theorem logPhase_of (hLF : LogFactors) (hCR : CylinderRecoding) : LogPhase := by
  intro P D hD b q hq hb F N t hN ht htN ε hε
  classical
  -- bounds for `b` and `F`
  set Cb : ℝ := ∑ k ∈ Finset.range q, ‖b k‖ + 1 with hCbdef
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range q, ‖b k‖ := Finset.sum_nonneg fun k _ => norm_nonneg (b k)
  have hCb1 : 1 ≤ Cb := by linarith
  have hbper : Function.Periodic b q := fun n => hb n
  have hbC : ∀ n, ‖b n‖ ≤ Cb := by
    intro n
    rw [← hbper.map_mod_nat n]
    have : ‖b (n % q)‖ ≤ ∑ k ∈ Finset.range q, ‖b k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (b k))
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    linarith
  set C : ℝ := Cb * (‖F‖ + 1) with hCdef
  have hF0 := norm_nonneg F
  have hC1 : 1 ≤ C := by nlinarith
  have hC0 : 0 < C := by linarith
  have hbF : ∀ n (z : ℂ), ‖z‖ ≤ ‖F‖ → ‖b n * z‖ ≤ C := by
    intro n z hz
    rw [norm_mul]
    calc ‖b n‖ * ‖z‖ ≤ Cb * (‖F‖ + 1) := by
          gcongr
          · exact hbC n
          · linarith
      _ = C := rfl
  -- cylinder approximation
  obtain ⟨H, hH⟩ := P.exists_cylEval_approx F (ε / (4 * Cb)) (by positivity)
  -- the recoded words
  set Q : ℕ := D * q with hQdef
  have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set ext : (Fin H → ℂ) → ℕ → ℂ := fun u i => if h : i < H then u ⟨i, h⟩ else 0 with hext
  set Φ : Fin Q → ℕ → (Fin H → ℂ) → ℂ := fun ρ r u =>
    if r % D = (ρ : ℕ) % D then (C : ℂ)⁻¹ * (b ((r + Q - ρ) % Q / D) * P.cylEval F H (ext u))
    else 0 with hΦdef
  have hΦper : ∀ ρ r u, Φ ρ (r + Q) u = Φ ρ r u := by
    intro ρ r u
    have h1 : (r + Q) % D = r % D := by rw [hQdef, Nat.add_mul_mod_self_left]
    have h2 : (r + Q + Q - ρ) % Q = (r + Q - ρ) % Q := by
      have : r + Q + Q - ρ = (r + Q - ρ) + Q := by have := ρ.2; omega
      rw [this, Nat.add_mod_right]
    simp only [hΦdef, h1, h2]
  choose P' hP' using fun ρ : Fin Q => hCR P H Q hQ (Φ ρ) (hΦper ρ)
  have hP'b : ∀ ρ n, ‖(P' ρ).word n‖ ≤ 1 := by
    intro ρ n
    rw [hP' ρ n]
    simp only [hΦdef]
    split_ifs
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC0.le]
      have := hbF ((n + Q - ρ) % Q / D) (P.cylEval F H (ext fun i => P.word (n + i)))
        (P.norm_cylEval_le F H _)
      calc C⁻¹ * _ ≤ C⁻¹ * C := by gcongr
        _ = 1 := inv_mul_cancel₀ hC0.ne'
    · simp
  -- parameters
  set δ : ℝ := min (1 / 2) (ε / (8 * C)) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδC : δ * C ≤ ε / 8 := by
    have h := min_le_right (1 / 2 : ℝ) (ε / (8 * C))
    calc δ * C ≤ ε / (8 * C) * C := by gcongr
      _ = ε / 8 := by field_simp
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  set ε' : ℝ := ε / (4 * D * C) with hε'def
  have hε' : 0 < ε' := by positivity
  have hND : Tendsto (fun j => D * N j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left (N j) (by omega)) hN
  have htN' : Tendsto (fun j => |t j| / ((D * N j : ℕ) : ℝ)) atTop (𝓝 0) := by
    have e : (fun j => |t j| / ((D * N j : ℕ) : ℝ)) = fun j => |t j| / N j / D := by
      funext j; push_cast; rw [div_div, mul_comm (N j : ℝ)]
    rw [e]
    simpa using htN.div_const (D : ℝ)
  have hev := Filter.eventually_all.mpr fun ρ : Fin Q =>
    hLF (P' ρ) (hP'b ρ) δ hδ0 hδ1 (fun j => D * N j) t hND ht htN' ε' hε'
  filter_upwards [hev] with j hj
  intro y a c ha hc
  set e : ℕ → ℂ := fun n => Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) with hedef
  have he1 : ∀ n, ‖e n‖ = 1 := fun n => norm_cexp_phase _
  set Φ0 : ℕ → ℂ := fun n => P.cylEval F H (P.orbitShift^[D * n] y).1 with hΦ0def
  have hNj : (0 : ℝ) ≤ N j := Nat.cast_nonneg _
  have hcardIcc : ((Finset.Icc a c).card : ℝ) ≤ N j := by
    rw [Nat.card_Icc]
    exact_mod_cast (show c + 1 - a ≤ N j by omega)
  -- Step 1: cylinder approximation
  have hstep1 : ‖∑ n ∈ Finset.Icc a c, e n * b n * F (P.orbitShift^[D * n] y) -
      ∑ n ∈ Finset.Icc a c, e n * b n * Φ0 n‖ ≤ ε / 4 * N j := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc a c, ‖e n * b n * F (P.orbitShift^[D * n] y) - e n * b n * Φ0 n‖
        ≤ ∑ n ∈ Finset.Icc a c, Cb * (ε / (4 * Cb)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [← mul_sub, norm_mul, norm_mul, he1, one_mul]
          have h2 := hH (P.orbitShift^[D * n] y) (P.orbitShift^[D * n] y).1 fun i _ => rfl
          rw [norm_sub_rev] at h2
          exact mul_le_mul (hbC n) h2 (norm_nonneg _) (by linarith)
      _ = (Finset.Icc a c).card * (ε / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ ≤ N j * (ε / 4) := by gcongr
      _ = ε / 4 * N j := by ring
  -- Step 2: the window of `y`
  obtain ⟨m, hm⟩ := P.exists_window_eq y.2 (D * c + H)
  have hΦ0w : ∀ n, n ≤ c → Φ0 n = P.cylEval F H (fun i => P.word (m + D * n + i)) := by
    intro n hn
    refine P.cylEval_congr F H fun i hi => ?_
    rw [MorphicPresentation.orbitShift_iterate_val, MorphicPresentation.seqShift_iterate]
    show y.1 (i + D * n) = P.word (m + D * n + i)
    have hlt : i + D * n < D * c + H := by
      have : D * n ≤ D * c := Nat.mul_le_mul_left D hn
      omega
    rw [hm _ hlt]
    congr 1
    ring
  -- Step 3: split at `a' = max a ⌈δN⌉`
  set a' : ℕ := max a ⌈δ * N j⌉₊ with ha'def
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc a c) (fun n => n < a')
    (fun n => e n * b n * Φ0 n)
  have hlow : ‖∑ n ∈ (Finset.Icc a c).filter (fun n => n < a'), e n * b n * Φ0 n‖ ≤
      ε / 8 * N j := by
    refine (norm_sum_le _ _).trans ?_
    have hsub : (Finset.Icc a c).filter (fun n => n < a') ⊆ Finset.Ico 1 ⌈δ * N j⌉₊ := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Ico]
      refine ⟨by omega, ?_⟩
      rcases le_total a ⌈δ * N j⌉₊ with h | h
      · rw [ha'def, max_eq_right h] at hn; exact hn.2
      · rw [ha'def, max_eq_left h] at hn; omega
    have hcard : (((Finset.Icc a c).filter (fun n => n < a')).card : ℝ) ≤ δ * N j := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h1
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ δ * N j by positivity)
      rcases Nat.eq_zero_or_pos ⌈δ * N j⌉₊ with h0 | h0
      · have : ((Finset.Icc a c).filter (fun n => n < a')).card = 0 := by omega
        rw [this, Nat.cast_zero]; positivity
      · have h3 : ((Finset.Icc a c).filter (fun n => n < a')).card + 1 ≤ ⌈δ * N j⌉₊ := by omega
        have h4 : (((Finset.Icc a c).filter (fun n => n < a')).card : ℝ) + 1 ≤ ⌈δ * N j⌉₊ := by
          exact_mod_cast h3
        linarith
    calc ∑ n ∈ (Finset.Icc a c).filter (fun n => n < a'), ‖e n * b n * Φ0 n‖
        ≤ ∑ n ∈ (Finset.Icc a c).filter (fun n => n < a'), C := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [mul_assoc, norm_mul, he1, one_mul]
          exact hbF n _ (P.norm_cylEval_le F H _)
      _ = ((Finset.Icc a c).filter (fun n => n < a')).card * C := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ * N j * C := by gcongr
      _ = δ * C * N j := by ring
      _ ≤ ε / 8 * N j := by gcongr
  have hfilt : (Finset.Icc a c).filter (fun n => ¬ n < a') = Finset.Icc a' c := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨le_trans (le_max_left _ _) h1, h2⟩, h1⟩
  have hhigh : ‖∑ n ∈ Finset.Icc a' c, e n * b n * Φ0 n‖ ≤ ε / 4 * N j := by
    rcases lt_or_ge c a' with hca | hac
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
    set ρ : Fin Q := ⟨m % Q, Nat.mod_lt _ (by omega)⟩ with hρdef
    have ha'1 : 1 ≤ a' := le_trans ha (le_max_left _ _)
    have hδa' : δ * N j ≤ a' := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hA1 : δ * ((D * N j : ℕ) : ℝ) ≤ ((D * a' : ℕ) : ℝ) := by
      push_cast
      calc δ * (D * N j) = D * (δ * N j) := by ring
        _ ≤ D * a' := by gcongr
    have hA2 : ((D * a' : ℕ) : ℝ) + ((D * (c - a') + 1 : ℕ) : ℝ) ≤ ((D * N j : ℕ) : ℝ) + 1 := by
      have : D * a' + (D * (c - a') + 1) = D * c + 1 := by
        rw [← add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hac]
      rw [← Nat.cast_add, this]
      push_cast
      have : (D : ℝ) * c ≤ D * N j := by exact_mod_cast Nat.mul_le_mul_left D hc
      linarith
    have hbound := hj ρ (m + D * a') (D * (c - a') + 1) ((D * a' : ℕ) : ℝ) hA1 hA2
    -- the recoded sum is a multiple of the high sum
    set g : ℕ → ℂ := fun r => (P' ρ).word (m + D * a' + r) *
      Complex.exp (((t j * Real.log (((D * a' : ℕ) : ℝ) + r) : ℝ) : ℂ) * Complex.I) with hgdef
    have hsupp : ∀ r, r % D ≠ 0 → g r = 0 := by
      intro r hr
      have hw : (P' ρ).word (m + D * a' + r) = 0 := by
        rw [hP' ρ]
        simp only [hΦdef]
        split_ifs with hmod
        swap
        · rfl
        exfalso
        apply hr
        have hρD : (ρ : ℕ) % D = m % D := by
          rw [hρdef]
          exact Nat.mod_mod_of_dvd m (Dvd.intro q rfl)
        rw [hρD] at hmod
        have h1 : (m + r) % D = m % D := by
          rw [← hmod, add_right_comm, Nat.add_mul_mod_self_left]
        have h2 : m + r ≡ m + 0 [MOD D] := by rw [add_zero]; exact h1
        exact Nat.ModEq.add_left_cancel' m h2
      rw [hgdef]
      simp only [hw, zero_mul]
    have hterm : ∀ k, k ≤ c - a' → g (D * k) =
        (C : ℂ)⁻¹ * Complex.exp (((t j * Real.log D : ℝ) : ℂ) * Complex.I) *
          (e (a' + k) * b (a' + k) * Φ0 (a' + k)) := by
      intro k hk
      set n := a' + k with hn
      have hn1 : 1 ≤ n := by omega
      have hnc : n ≤ c := by omega
      have hpos : m + D * a' + D * k = m + D * n := by rw [hn, Nat.mul_add, add_assoc]
      have hw : (P' ρ).word (m + D * n) =
          (C : ℂ)⁻¹ * (b n * Φ0 n) := by
        rw [hP' ρ]
        simp only [hΦdef]
        have hmodD : (m + D * n) % D = (ρ : ℕ) % D := by
          rw [Nat.add_mul_mod_self_left, hρdef]
          exact (Nat.mod_mod_of_dvd m (Dvd.intro q rfl)).symm
        simp only [hmodD, ↓reduceIte]
        have hidx : (m + D * n + Q - (ρ : ℕ)) % Q / D = n % q := by
          have hdm := Nat.mod_add_div m Q
          have e1 : m + D * n + Q - (ρ : ℕ) = D * n + Q * (m / Q + 1) := by
            rw [hρdef]
            show m + D * n + Q - m % Q = D * n + Q * (m / Q + 1)
            rw [Nat.mul_add_one]
            omega
          rw [e1, Nat.add_mul_mod_self_left, hQdef, Nat.mul_mod_mul_left,
            Nat.mul_div_cancel_left _ (by omega)]
        have hcyl : P.cylEval F H (ext fun i : Fin H => P.word (m + D * n + i)) =
            P.cylEval F H (fun i => P.word (m + D * n + i)) :=
          P.cylEval_congr F H fun i hi => by simp only [hext, dif_pos hi]
        rw [hidx, hbper.map_mod_nat, hΦ0w n hnc, hcyl]
      rw [hgdef]
      simp only
      rw [hpos, hw]
      have hlog : Real.log (((D * a' : ℕ) : ℝ) + ((D * k : ℕ) : ℝ)) = Real.log D + Real.log n := by
        rw [← Nat.cast_add, ← Nat.mul_add, ← hn, Nat.cast_mul]
        exact Real.log_mul hD0.ne' (by exact_mod_cast (show n ≠ 0 by omega))
      rw [hlog, hedef]
      simp only
      rw [show ((t j * (Real.log D + Real.log n) : ℝ) : ℂ) * Complex.I =
          ((t j * Real.log D : ℝ) : ℂ) * Complex.I + ((t j * Real.log n : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_add]
      ring
    have hrec : ∑ r ∈ Finset.range (D * (c - a') + 1), g r =
        (C : ℂ)⁻¹ * Complex.exp (((t j * Real.log D : ℝ) : ℂ) * Complex.I) *
          ∑ n ∈ Finset.Icc a' c, e n * b n * Φ0 n := by
      rw [sum_range_mul_add_one_of_support (by omega) hsupp,
        Finset.sum_congr rfl fun k hk => hterm k (by have := Finset.mem_range.mp hk; omega),
        ← Finset.mul_sum]
      congr 1
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        show c + 1 - a' = c - a' + 1 by omega]
    have hbound' : ‖∑ r ∈ Finset.range (D * (c - a') + 1), g r‖ ≤ ε' * ((D * N j : ℕ) : ℝ) := by
      have := hbound
      simpa [hgdef, add_assoc] using this
    rw [hrec, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC0.le,
      norm_cexp_phase, mul_one] at hbound'
    have h3 : ‖∑ n ∈ Finset.Icc a' c, e n * b n * Φ0 n‖ ≤ C * (ε' * ((D * N j : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hbound' hC0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC0.ne', one_mul] at this
    refine h3.trans (le_of_eq ?_)
    rw [hε'def]
    push_cast
    field_simp
  -- assembly
  have hS1 : ∑ n ∈ Finset.Icc a c, e n * b n * Φ0 n =
      ∑ n ∈ (Finset.Icc a c).filter (fun n => n < a'), e n * b n * Φ0 n +
        ∑ n ∈ Finset.Icc a' c, e n * b n * Φ0 n := by
    rw [← hfilt, hsplit]
  have hfin : ‖∑ n ∈ Finset.Icc a c, e n * b n * F (P.orbitShift^[D * n] y)‖ ≤ ε * N j := by
    calc ‖∑ n ∈ Finset.Icc a c, e n * b n * F (P.orbitShift^[D * n] y)‖
        ≤ ‖∑ n ∈ Finset.Icc a c, e n * b n * F (P.orbitShift^[D * n] y) -
            ∑ n ∈ Finset.Icc a c, e n * b n * Φ0 n‖ +
          ‖∑ n ∈ Finset.Icc a c, e n * b n * Φ0 n‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / 4 * N j + (ε / 8 * N j + ε / 4 * N j) := by
          gcongr
          rw [hS1]
          exact (norm_add_le _ _).trans (add_le_add hlow hhigh)
      _ ≤ ε * N j := by nlinarith
  exact hfin

end
end GelfondSarnak.Morphic
