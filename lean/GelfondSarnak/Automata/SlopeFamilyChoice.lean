import GelfondSarnak.Automata.SlopeTemplates

/-!
# The choice of `k` for each comparison family (two slopes, `a = 2`)

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraphs "Comparison families" and
"Preparing the cuts": for every family the integer `k` is chosen by the `1/c`-mesh so that the
other label has the reset just below the cut `Z` with margin (test (2)); the lower values of the
reference label stay in their witnessing cylinders (edge families) or carry exactly at the full
vertex (carry families). All lower bounds are on `ell`, i.e. on the block length `b`, after all
other parameters are fixed.

* `ResetFrame.imageFamily`, `ResetFrame.carryFamily`: the two kinds of families;
* `ResetFrame.image_family_ok`, `ResetFrame.carry_family_ok`: existence of `k` with all
  properties used by the block step and by the comparison tuples.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)

theorem residueLength_ge {c : ℕ} (hc : 1 ≤ c) : c ≤ F.residueLength c := by
  unfold residueLength
  have h1 : 0 < Nat.totient c := Nat.totient_pos.mpr (by omega)
  have h2 : 0 < Nat.card F.transitionGroup := Nat.card_pos
  have h3 : 0 < Nat.card F.transitionGroup * (F.word.length + 1) := Nat.mul_pos h2 (by omega)
  exact Nat.le_mul_of_pos_right c (Nat.mul_pos h1 h3)

theorem imageHead_length (hq : 2 ≤ q) (loop : List (Fin q)) (j : Fin q) (s : Bool) :
    (if s then F.imageControlRight j loop else F.imageControlLeft ⟨0, by omega⟩ loop).length =
      (F.imageControlLeft ⟨0, by omega⟩ loop).length := by
  cases s
  · rfl
  · exact (F.imageControl_lengths ⟨0, by omega⟩ j loop).symm

/-- An edge family (`a = 2`): controls `z 0 z w_σ`, `j z z w_σ`, lower point `Z x_{p-|T|}` and the
increments `⌊Z t⌋ / c` on `T`. -/
def imageFamily (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) {ε : ℝ} (geometry : F.ControlGeometry 2 ε)
    (ell : ℕ) (edge : F.OrientedColorEdge ε) (j : Fin q) (σ : F.transitionGroup) (p : ℕ)
    (T : CubeVertex 2) (k : ℕ) : SlopeFamily q 2 :=
  SlopeFamily.ofHead F hq hc ell (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length
    (fun s => if s then F.imageControlRight j (geometry.loop σ)
      else F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ))
    (F.imageHead_length hq (geometry.loop σ) j) k
    ⌊(q : ℝ) ^ ell * (geometry.start edge + ((p - T.card : ℕ) : ℝ) * geometry.step edge)⌋₊
    (fun f i => if f then 0 else if i ∈ T then ⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ / c else 0)

/-- A carry family (`a = 2`, `C_0 = 4c`, `P = 20 C_0 = 80 c`): controls `[0]_2 z w_σ`,
`[j]_2 z w_σ`, lower point `Z - aP + 4 C_0 = Z - 144 c` and the increments `P/c = 80`. -/
def carryFamily (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) {ε : ℝ} (geometry : F.ControlGeometry 2 ε)
    (ell : ℕ) (j : ℕ) (σ : F.transitionGroup) (k : ℕ) : SlopeFamily q 2 :=
  SlopeFamily.ofHead F hq hc ell (F.carryControlWord hq 0 (geometry.loop σ)).length
    (fun s => F.carryControlWord hq (if s then j else 0) (geometry.loop σ))
    (fun s => by rw [F.carryControlWord_length, F.carryControlWord_length]) k
    (q ^ ell - 144 * c) (fun f _ => if f then 0 else 80)

/-- The cut facts shared by both kinds of families. -/
theorem cut_facts (hq : 2 ≤ q) {c : ℕ} (hc8 : 8 * q ^ F.word.length ≤ c) (ell : ℕ)
    (hell : F.word.length + 1000 * c ≤ ell) :
    q ^ ell = q ^ (ell - F.word.length) * q ^ F.word.length ∧
      1000 * c ≤ q ^ (ell - F.word.length) ∧
      q ^ ell / c ≤ q ^ (ell - F.word.length) / 8 ∧
      8 * (q ^ (ell - F.word.length) / 8) ≤ q ^ (ell - F.word.length) := by
  have hq0 : 0 < q := by omega
  have hZ : q ^ ell = q ^ (ell - F.word.length) * q ^ F.word.length := by
    rw [← pow_add]; congr 1; omega
  have hqℓ : 0 < q ^ F.word.length := pow_pos hq0 _
  refine ⟨hZ, ?_, ?_, Nat.mul_div_le _ _⟩
  · have h1 : 1000 * c < q ^ (1000 * c) := Nat.lt_pow_self (by omega)
    have h2 : q ^ (1000 * c) ≤ q ^ (ell - F.word.length) := Nat.pow_le_pow_right hq0 (by omega)
    omega
  · calc q ^ ell / c ≤ q ^ ell / (8 * q ^ F.word.length) := Nat.div_le_div_left hc8 (by positivity)
      _ = q ^ (ell - F.word.length) / 8 := by rw [hZ, Nat.mul_div_mul_right _ _ hqℓ]

/-- The window of the mesh lemma fits below the cut. -/
theorem window_fits (hq : 2 ≤ q) {c d : ℕ} (hdc : d < c) (hc8 : 8 * q ^ F.word.length ≤ c)
    (ell : ℕ) (hell : F.word.length + 1000 * c ≤ ell) :
    q ^ ell ≤ c * (q ^ ell / c + 1) ∧
      lsdWordValue F.word * q ^ (ell - F.word.length) + (q ^ ell / c + 1) + d ≤ q ^ ell := by
  obtain ⟨hZ, hbig, hZc, h8⟩ := F.cut_facts hq hc8 ell hell
  have hw₀ := lsdWordValue_lt hq F.word
  constructor
  · have h1 := Nat.div_add_mod (q ^ ell) c
    have h2 := Nat.mod_lt (q ^ ell) (show 0 < c by omega)
    rw [Nat.mul_add, mul_one]
    omega
  · have h1 : (lsdWordValue F.word + 1) * q ^ (ell - F.word.length) ≤
        q ^ F.word.length * q ^ (ell - F.word.length) := Nat.mul_le_mul_right _ hw₀
    have h2 : q ^ ell = q ^ F.word.length * q ^ (ell - F.word.length) := by rw [hZ, mul_comm]
    have e : (lsdWordValue F.word + 1) * q ^ (ell - F.word.length) =
        lsdWordValue F.word * q ^ (ell - F.word.length) + q ^ (ell - F.word.length) := by ring
    omega

/-- Paper: b:two-slopes. For an edge family the integer `k` exists with all cut, margin,
residue and cylinder properties. -/
theorem image_family_ok (hq : 2 ≤ q) {c d : ℕ} (hc : 1 ≤ c) (hdc : d < c)
    (hcq : Nat.Coprime q c) (hdc' : Nat.Coprime d c) (hgap : Nat.Coprime F.residueGap c)
    (hc8 : 8 * q ^ F.word.length ≤ c) {ε : ℝ} (hεdef : ε = 1 / (8 * (q : ℝ) ^ F.word.length))
    (geometry : F.ControlGeometry 2 ε) (edge : F.OrientedColorEdge ε) (j : Fin q)
    (σ : F.transitionGroup) (p : ℕ) (hpn : p ≤ geometry.count edge)
    (T : CubeVertex 2) (ell b : ℕ) (hell : F.word.length + 1000 * c ≤ ell)
    (hb : ell + ((F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length + F.residueLength c) +
      1 + (F.word.length + 1) = b)
    (hrob : ∀ (i : Fin (geometry.count edge + 1)) (n : ℕ),
      |(n : ℝ) - (q : ℝ) ^ ell * (geometry.start edge + (i.val : ℝ) * geometry.step edge)| ≤
        5 * ((c : ℝ) + 1) →
      n < q ^ ell ∧ M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell n) =
        M.image Finset.univ (geometry.word edge i))
    (β v : ℕ)
    (hvtop : (β / q ^ (b - (F.word.length + 1)) + d * v) % q ^ (F.word.length + 1) =
      lsdWordValue F.word * q)
    (rc rd : CubeVertex 2 → ℕ) (hrc : ∀ I, rc I ≤ 4 * c) (hrd : ∀ I, rd I ≤ 4 * d) :
    ∃ k, k < c ∧
      (∃ ρ, F.SlopeOtherCut (F.imageFamily hq hc geometry ell edge j σ p T k) c d k b v β ρ rd) ∧
      (∀ s, (F.imageFamily hq hc geometry ell edge j σ p T k).u s % c = k) ∧
      (∀ f i, (F.imageFamily hq hc geometry ell edge j σ p T k).inc f i < q ^ b) ∧
      (∀ f I, (F.imageFamily hq hc geometry ell edge j σ p T k).low c k f I (rc I) < q ^ ell) ∧
      (∀ I, M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell
        ((F.imageFamily hq hc geometry ell edge j σ p T k).low c k false I (rc I))) =
          (geometry.imageAt edge (p - T.card + (T ∩ I).card)).val) ∧
      (∀ I, M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell
        ((F.imageFamily hq hc geometry ell edge j σ p T k).low c k true I (rc I))) =
          (geometry.imageAt edge (p - T.card)).val) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hcnt := geometry.count_gt edge
  obtain ⟨hZ, hbig, hZc, h8⟩ := F.cut_facts hq hc8 ell hell
  obtain ⟨hW, hwin⟩ := F.window_fits hq hdc hc8 ell hell
  obtain ⟨x₀, hx₀def⟩ : ∃ x₀ : ℝ,
      x₀ = geometry.start edge + ((p - T.card : ℕ) : ℝ) * geometry.step edge := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, A = ⌊(q : ℝ) ^ ell * x₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨F2, hF2def⟩ : ∃ F2 : ℕ, F2 = ⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ := ⟨_, rfl⟩
  have hstep := geometry.step_pos edge
  have hstart := geometry.start_pos hq edge
  have hx₀ : 0 ≤ x₀ := by rw [hx₀def]; positivity
  have hTcard : T.card ≤ 2 := by
    have := Finset.card_le_univ T
    simpa using this
  -- the small step
  have h2t : 2 * geometry.step edge < ε := by
    have h1 := geometry.span_lt edge
    have h2 : (2 : ℝ) < geometry.count edge := by exact_mod_cast geometry.count_gt edge
    nlinarith
  have hF2 : 16 * F2 < q ^ (ell - F.word.length) := by
    have h1 : (F2 : ℝ) ≤ (q : ℝ) ^ ell * geometry.step edge := by
      rw [hF2def]; exact Nat.floor_le (by positivity)
    have hZR : (q : ℝ) ^ ell = (q : ℝ) ^ (ell - F.word.length) * (q : ℝ) ^ F.word.length := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hZ
      push_cast at this
      exact this
    have hqℓ : (0 : ℝ) < (q : ℝ) ^ F.word.length := pow_pos hqR _
    have h2 : (q : ℝ) ^ ell * (2 * geometry.step edge) < (q : ℝ) ^ ell * ε :=
      mul_lt_mul_of_pos_left h2t (pow_pos hqR _)
    have h3 : (q : ℝ) ^ ell * ε = (q : ℝ) ^ (ell - F.word.length) / 8 := by
      rw [hεdef, hZR]
      field_simp
    have h4 : (16 * F2 : ℝ) < (q : ℝ) ^ (ell - F.word.length) := by nlinarith
    exact_mod_cast h4
  -- the robust cylinder images along the progression
  have hrobm : ∀ m : ℕ, m ≤ T.card → ∀ n : ℕ,
      |(n : ℝ) - (q : ℝ) ^ ell * (x₀ + m * geometry.step edge)| ≤ 5 * ((c : ℝ) + 1) →
      n < q ^ ell ∧ M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell n) =
        (geometry.imageAt edge (p - T.card + m)).val := by
    intro m hm n hn
    have hi : p - T.card + m ≤ geometry.count edge := by omega
    have h := hrob ⟨p - T.card + m, by omega⟩ n (by
      have e : (q : ℝ) ^ ell * (geometry.start edge +
          (((⟨p - T.card + m, by omega⟩ : Fin (geometry.count edge + 1)).val : ℕ) : ℝ) *
            geometry.step edge) = (q : ℝ) ^ ell * (x₀ + m * geometry.step edge) := by
        rw [hx₀def]
        push_cast
        ring
      rw [e]
      exact hn)
    refine ⟨h.1, ?_⟩
    rw [h.2]
    exact (geometry.imageAt_val edge ⟨p - T.card + m, by omega⟩).symm
  have hA : A + c < q ^ ell := by
    have f1 : (A : ℝ) ≤ (q : ℝ) ^ ell * x₀ := by rw [hAdef]; exact Nat.floor_le (by positivity)
    have f2 : (q : ℝ) ^ ell * x₀ < A + 1 := by rw [hAdef]; exact Nat.lt_floor_add_one _
    have h := hrobm 0 (Nat.zero_le _) (A + c) (by
      rw [abs_le]
      push_cast
      constructor <;> nlinarith)
    exact h.1
  -- the choice of `k`
  obtain ⟨k, hk, hwlo, hwhi⟩ := exists_mesh_residue hc hdc' (q ^ ell) β A
    (lsdWordValue F.word * q ^ (ell - F.word.length)) (q ^ ell / c + 1) (pow_pos hq0 _) hW hwin
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = F.imageFamily hq hc geometry ell edge j σ p T k := ⟨_, rfl⟩
  refine ⟨k, hk, ?_⟩
  rw [← hφ]
  have hφell : φ.ell = ell := by rw [hφ]; rfl
  have hφA : φ.A = A := by rw [hφ, hAdef, hx₀def]; rfl
  have hφlen : φ.len = (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length +
      F.residueLength c := by rw [hφ]; rfl
  have hφinc : ∀ f i, φ.inc f i = if f then 0 else if i ∈ T then F2 / c else 0 := by
    intro f i
    rw [hφ, hF2def]
    rfl
  have he₀ : φ.e₀ c k = (A + q ^ ell * k + (c - 1)) / c := by
    unfold SlopeFamily.e₀
    rw [hφA, hφell]
  have hsum : ∀ f I, ∃ m : ℕ, m ≤ T.card ∧ (f = true → m = 0) ∧ (f = false → m = (T ∩ I).card) ∧
      ∑ i ∈ I, φ.inc f i = m * (F2 / c) := by
    intro f I
    simp only [hφinc]
    cases f
    · refine ⟨(T ∩ I).card, Finset.card_le_card Finset.inter_subset_left, by simp, fun _ => rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, Finset.inter_comm]
    · exact ⟨0, Nat.zero_le _, fun _ => rfl, by simp, by simp⟩
  have hbounds := φ.e₀_bounds hc k
  rw [hφA, hφell] at hbounds
  -- the reference lower values
  have hlowm : ∀ f I, ∃ m : ℕ, m ≤ T.card ∧ (f = true → m = 0) ∧ (f = false → m = (T ∩ I).card) ∧
      |((φ.low c k f I (rc I) : ℕ) : ℝ) - (q : ℝ) ^ ell * (x₀ + m * geometry.step edge)| ≤
        5 * ((c : ℝ) + 1) := by
    intro f I
    obtain ⟨m, hm, hm1, hm2, hsm⟩ := hsum f I
    refine ⟨m, hm, hm1, hm2, ?_⟩
    have hlow : φ.low c k f I (rc I) =
        (c * φ.e₀ c k - q ^ ell * k) + c * (m * (F2 / c)) + rc I := by
      unfold SlopeFamily.low
      rw [hsm, hφell]
    have herr := image_low_error hc (q ^ ell) x₀ (geometry.step edge) hx₀ hstep.le
      (c * φ.e₀ c k - q ^ ell * k) (by push_cast; rw [← hAdef]; omega)
      (by push_cast; rw [← hAdef]; omega) m (by omega) (rc I) (hrc I)
    have e : ((q ^ ell : ℕ) : ℝ) = (q : ℝ) ^ ell := by push_cast; ring
    rw [e, ← hF2def] at herr
    rw [hlow]
    exact herr
  refine ⟨⟨(β + d * φ.e₀ c k) % q ^ ell - lsdWordValue F.word * q ^ (ell - F.word.length),
    ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- the cut of the other label
    have hwin' : lsdWordValue F.word * q ^ (ell - F.word.length) ≤ (β + d * φ.e₀ c k) % q ^ ell := by
      rw [he₀]; exact hwlo
    have hwhi' : (β + d * φ.e₀ c k) % q ^ ell <
        lsdWordValue F.word * q ^ (ell - F.word.length) + (q ^ ell / c + 1) + d := by
      rw [he₀]; exact hwhi
    exact {
      ell_ge := by rw [hφell]; omega
      total := by rw [hφell, hφlen]; exact hb
      top := hvtop
      window := by rw [hφell]; omega
      margin := by
        intro f I
        obtain ⟨m, hm, _, _, hsm⟩ := hsum f I
        have h1 : d * ∑ i ∈ I, φ.inc f i ≤ 2 * F2 := by
          rw [hsm]
          have h2 : c * (F2 / c) ≤ F2 := Nat.mul_div_le F2 c
          have h3 : d * (m * (F2 / c)) ≤ c * (2 * (F2 / c)) :=
            Nat.mul_le_mul hdc.le (Nat.mul_le_mul_right _ (hm.trans hTcard))
          have e : c * (2 * (F2 / c)) = 2 * (c * (F2 / c)) := by ring
          omega
        have h4 := hrd I
        rw [hφell]
        omega
      hc := hc
      hdc := hdc.le
      hA := by rw [hφA, hφell]; omega
      hcl := by
        rw [hφlen]
        have h1 := F.residueLength_ge hc
        have h2 : (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length + F.residueLength c <
            q ^ ((F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length + F.residueLength c) :=
          Nat.lt_pow_self (by omega)
        omega
      hk := hk }
  · intro s
    rw [hφ]
    exact SlopeFamily.ofHead_u_mod F hq hc hcq hgap _ _ _ _ hk _ _ s
  · intro f i
    rw [hφinc]
    have h1 : q ^ (ell - F.word.length) ≤ q ^ b := Nat.pow_le_pow_right hq0 (by omega)
    have h2 : F2 / c ≤ F2 := Nat.div_le_self _ _
    split_ifs <;> omega
  · intro f I
    obtain ⟨m, hm, _, _, herr⟩ := hlowm f I
    exact (hrobm m hm _ herr).1
  · intro I
    obtain ⟨m, hm, _, hm2, herr⟩ := hlowm false I
    rw [← hm2 rfl]
    exact (hrobm m hm _ herr).2
  · intro I
    obtain ⟨m, hm, hm1, _, herr⟩ := hlowm true I
    have h := (hrobm m hm _ herr).2
    rw [hm1 rfl, Nat.add_zero] at h
    exact h

/-- Paper: b:two-slopes. For a carry family the integer `k` exists with all cut, margin
and residue properties; exactly the active full vertex carries into the control. -/
theorem carry_family_ok (hq : 2 ≤ q) {c d : ℕ} (hc : 1 ≤ c) (hdc : d < c)
    (hcq : Nat.Coprime q c) (hdc' : Nat.Coprime d c) (hgap : Nat.Coprime F.residueGap c)
    (hc8 : 8 * q ^ F.word.length ≤ c) {ε : ℝ} (geometry : F.ControlGeometry 2 ε) (j : ℕ)
    (σ : F.transitionGroup) (ell b : ℕ) (hell : F.word.length + 1000 * c ≤ ell)
    (hb : ell + ((F.carryControlWord hq 0 (geometry.loop σ)).length + F.residueLength c) + 1 +
      (F.word.length + 1) = b)
    (β v : ℕ)
    (hvtop : (β / q ^ (b - (F.word.length + 1)) + d * v) % q ^ (F.word.length + 1) =
      lsdWordValue F.word * q)
    (rc rd : CubeVertex 2 → ℕ) (hrc : ∀ I, rc I ≤ 4 * c) (hrd : ∀ I, rd I ≤ 4 * d) :
    ∃ k, k < c ∧
      (∃ ρ, F.SlopeOtherCut (F.carryFamily hq hc geometry ell j σ k) c d k b v β ρ rd) ∧
      (∀ s, (F.carryFamily hq hc geometry ell j σ k).u s % c = k) ∧
      (∀ f i, (F.carryFamily hq hc geometry ell j σ k).inc f i < q ^ b) ∧
      (q ^ ell ≤ (F.carryFamily hq hc geometry ell j σ k).low c k false Finset.univ
          (rc Finset.univ) ∧
        (F.carryFamily hq hc geometry ell j σ k).low c k false Finset.univ (rc Finset.univ) <
          2 * q ^ ell) ∧
      (∀ f I, (f = true ∨ I ≠ Finset.univ) →
        (F.carryFamily hq hc geometry ell j σ k).low c k f I (rc I) < q ^ ell) := by
  have hq0 : 0 < q := by omega
  obtain ⟨hZ, hbig, hZc, h8⟩ := F.cut_facts hq hc8 ell hell
  obtain ⟨hW, hwin⟩ := F.window_fits hq hdc hc8 ell hell
  have hZbig : q ^ (ell - F.word.length) ≤ q ^ ell := Nat.pow_le_pow_right hq0 (by omega)
  obtain ⟨k, hk, hwlo, hwhi⟩ := exists_mesh_residue hc hdc' (q ^ ell) β (q ^ ell - 144 * c)
    (lsdWordValue F.word * q ^ (ell - F.word.length)) (q ^ ell / c + 1) (pow_pos hq0 _) hW hwin
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = F.carryFamily hq hc geometry ell j σ k := ⟨_, rfl⟩
  refine ⟨k, hk, ?_⟩
  rw [← hφ]
  have hφell : φ.ell = ell := by rw [hφ]; rfl
  have hφA : φ.A = q ^ ell - 144 * c := by rw [hφ]; rfl
  have hφlen : φ.len = (F.carryControlWord hq 0 (geometry.loop σ)).length + F.residueLength c := by
    rw [hφ]; rfl
  have hφinc : ∀ f i, φ.inc f i = if f then 0 else 80 := by
    intro f i
    rw [hφ]
    rfl
  have he₀ : φ.e₀ c k = (q ^ ell - 144 * c + q ^ ell * k + (c - 1)) / c := by
    unfold SlopeFamily.e₀
    rw [hφA, hφell]
  have hsum : ∀ f I, ∑ i ∈ I, φ.inc f i = if f then 0 else 80 * I.card := by
    intro f I
    simp only [hφinc]
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_comm]
    · simp
  have hcard : ∀ I : CubeVertex 2, I.card ≤ 2 := fun I => by
    simpa using Finset.card_le_univ I
  have hbounds := φ.e₀_bounds hc k
  rw [hφA, hφell] at hbounds
  have hlow : ∀ f I, φ.low c k f I (rc I) =
      (c * φ.e₀ c k - q ^ ell * k) + c * (if f then 0 else 80 * I.card) + rc I := by
    intro f I
    unfold SlopeFamily.low
    rw [hsum, hφell]
  refine ⟨⟨(β + d * φ.e₀ c k) % q ^ ell - lsdWordValue F.word * q ^ (ell - F.word.length),
    ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hwin' : lsdWordValue F.word * q ^ (ell - F.word.length) ≤ (β + d * φ.e₀ c k) % q ^ ell := by
      rw [he₀]; exact hwlo
    have hwhi' : (β + d * φ.e₀ c k) % q ^ ell <
        lsdWordValue F.word * q ^ (ell - F.word.length) + (q ^ ell / c + 1) + d := by
      rw [he₀]; exact hwhi
    exact {
      ell_ge := by rw [hφell]; omega
      total := by rw [hφell, hφlen]; exact hb
      top := hvtop
      window := by rw [hφell]; omega
      margin := by
        intro f I
        have h1 : d * ∑ i ∈ I, φ.inc f i ≤ 160 * c := by
          rw [hsum]
          have h2 := hcard I
          split_ifs
          · simp
          · have h3 : d * (80 * I.card) ≤ c * (80 * 2) := Nat.mul_le_mul hdc.le (by omega)
            omega
        have h4 := hrd I
        rw [hφell]
        omega
      hc := hc
      hdc := hdc.le
      hA := by rw [hφA, hφell]; omega
      hcl := by
        rw [hφlen]
        have h1 := F.residueLength_ge hc
        have h2 : (F.carryControlWord hq 0 (geometry.loop σ)).length + F.residueLength c <
            q ^ ((F.carryControlWord hq 0 (geometry.loop σ)).length + F.residueLength c) :=
          Nat.lt_pow_self (by omega)
        omega
      hk := hk }
  · intro s
    rw [hφ]
    exact SlopeFamily.ofHead_u_mod F hq hc hcq hgap _ _ _ _ hk _ _ s
  · intro f i
    rw [hφinc]
    have h1 : q ^ (ell - F.word.length) ≤ q ^ b := Nat.pow_le_pow_right hq0 (by omega)
    have h2 : 1 ≤ q ^ F.word.length := Nat.one_le_pow _ _ hq0
    split_ifs <;> omega
  · rw [hlow]
    have h1 := hrc Finset.univ
    have h2 : (Finset.univ : CubeVertex 2).card = 2 := by simp
    simp only [Bool.false_eq_true, ↓reduceIte, h2]
    omega
  · intro f I hfI
    rw [hlow]
    have h1 := hrc I
    rcases hfI with rfl | hI
    · simp only [↓reduceIte]
      omega
    · have h2 : I.card ≤ 1 := by
        have h3 : I.card < (Finset.univ : CubeVertex 2).card := Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr hI)
        simpa using h3
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h3 : c * (80 * I.card) ≤ c * 80 := Nat.mul_le_mul_left _ (by omega)
        omega
      · simp only [↓reduceIte]
        omega

end ResetFrame

end

end GelfondSarnak.Automata
