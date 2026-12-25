import GelfondSarnak.ArithmeticTools.TwoSlopesGapMesh

/-!
# The comparison families of two slopes in cube dimension `a`

Paper, proof of Lemma `b:two-slopes`, paragraphs "Comparison families" and "Actual block inputs
and common outgoing data", for an arbitrary cube dimension `a ≥ 1` (the one-slope part
`Automata/SlopeFamilyChoice.lean` treats `a = 2` and one automaton):

* edge families: controls `z 0 z w_σ`, `j z z w_σ` with appended identity loops, `A = Z x_{n'-|S|}`
  and `P_i = 1_{i∈S} Z t` (`tsImageFamily`);
* carry families: controls `[0]_2 z w_σ`, `[j]_2 z w_σ`, `C_0 = (a+2)c`, `P = 20 C_0`,
  `A = Z - aP + 4C_0` and `P_i = P` (`tsCarryFamily`).

"In slope-`c` units the floor and incoming carry error has absolute value at most `2 C_0`. At a
reference edge comparison, make `b` large enough for every prescribed point, perturbed by
`2 C_0/Z`, to stay inside its witnessing cylinder. […] In the second kind of family exactly the
full vertex has carry one, because its ideal lower value is `Z + 4C_0` and every proper one is at
most `Z - 16C_0`." Here the perturbation bound is `(a+3)(c+1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata
open GelfondSarnak.Automata.ResetFrame

/-! ### The structural facts of a family -/

/-- The structural facts of one family used by its block inputs: the block layout
`b = ell + len + 1 + R`, the room `A + c ≤ Z`, the control length, the prescribed residue `k` of
both control values and the size of the increments. -/
structure TSFamilyBasic {q a : ℕ} (φ : SlopeFamily q a) (c k b R : ℕ) : Prop where
  hc : 1 ≤ c
  total : φ.ell + φ.len + 1 + R = b
  hA : φ.A + c ≤ q ^ φ.ell
  hcl : c + 1 ≤ q ^ φ.len
  hk : k < c
  hres : ∀ s, φ.u s % c = k
  hinc : ∀ f i, φ.inc f i < q ^ b

namespace TSFamilyBasic

variable {q a : ℕ} {φ : SlopeFamily q a} {c k b R : ℕ}

theorem lead_lt (h : TSFamilyBasic φ c k b R) (hq : 2 ≤ q) {v : ℕ} (hv : v < q ^ R) (s : Bool) :
    φ.lead c k (q ^ (b - R)) v s < q ^ b :=
  φ.lead_lt hq h.hc h.total h.hA h.hcl h.hk hv s

/-- Paper, proof of `b:two-slopes`: the block total of a label of slope `e` and offset `D`. -/
theorem foreign_total (e D v : ℕ) (s f : Bool) (r : ℕ) (I : CubeVertex a) :
    slopeTotal e (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) D r I =
      D + e * v * q ^ (b - R) +
        (e * φ.e₀ c k + q ^ φ.ell * (e * (φ.u s / c)) + (e * ∑ i ∈ I, φ.inc f i + r)) := by
  unfold SlopeFamily.lead slopeTotal
  ring

/-- Paper, proof of `b:two-slopes`: "the variations in slope-`c` units, including incoming
carries, are nonnegative and at most `q^{b-R-2} + O_a(C_0) < q^{b-R}`" (for slopes `e ≤ c`). -/
theorem foreign_var_lt (h : TSFamilyBasic φ c k b R) (hq : 2 ≤ q) {e : ℕ} (hec : e ≤ c)
    (s : Bool) (X : ℕ) (hX : X < q ^ φ.ell) :
    e * φ.e₀ c k + q ^ φ.ell * (e * (φ.u s / c)) + X < q ^ (b - R) := by
  have := φ.other_var_lt hq h.hc hec h.total h.hA h.hcl h.hk s X hX
  omega

/-- The slope-`c` lower base: `c ⌈(A + Z k)/c⌉ = A + Z k + h` with `h < c`. -/
theorem main_base (h : TSFamilyBasic φ c k b R) :
    ∃ hh, hh < c ∧ c * φ.e₀ c k = φ.A + q ^ φ.ell * k + hh := by
  have hb := φ.e₀_bounds h.hc k
  exact ⟨c * φ.e₀ c k - (φ.A + q ^ φ.ell * k), by omega, by omega⟩

end TSFamilyBasic

/-! ### Robust cylinder images in dimension `a` -/

section Robust

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)

/-- Copy of `Automata.ResetFrame.exists_robust_threshold` (stated there for `a = 2`) for an
arbitrary cube dimension: one scale above which every point of every progression of the control
geometry has a robust cylinder image. -/
theorem tsRobustThreshold (hq : 2 ≤ q) {a : ℕ} {ε : ℝ} (geometry : F.ControlGeometry a ε)
    (E : ℝ) :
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

end Robust

/-- Paper, proof of `b:two-slopes` ("In slope-`c` units the floor and incoming carry error has
absolute value at most `2 C_0`"), in dimension `a`: the reference lower value of an edge family
is within `(a+3)(c+1)` of `Z (x_0 + m t)`. -/
theorem tsImageLowError {a c : ℕ} (hc : 1 ≤ c) (Z : ℕ) (x₀ t : ℝ) (hx₀ : 0 ≤ x₀) (ht : 0 ≤ t)
    (A' : ℕ) (hA'lo : ⌊(Z : ℝ) * x₀⌋₊ ≤ A') (hA'hi : A' < ⌊(Z : ℝ) * x₀⌋₊ + c) (m : ℕ)
    (hm : m ≤ a) (r : ℕ) (hr : r ≤ slopeCarryBound a c) :
    |((A' + c * (m * (⌊(Z : ℝ) * t⌋₊ / c)) + r : ℕ) : ℝ) - (Z : ℝ) * (x₀ + m * t)| ≤
      (a + 3) * ((c : ℝ) + 1) := by
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hZx : 0 ≤ (Z : ℝ) * x₀ := mul_nonneg hZ0 hx₀
  have hZt : 0 ≤ (Z : ℝ) * t := mul_nonneg hZ0 ht
  have f1 := Nat.floor_le hZx
  have f2 := Nat.lt_floor_add_one ((Z : ℝ) * x₀)
  have g1 := Nat.floor_le hZt
  have g2 := Nat.lt_floor_add_one ((Z : ℝ) * t)
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℕ, F2 = ⌊(Z : ℝ) * t⌋₊ := ⟨_, rfl⟩
  rw [← hF2] at g1 g2 ⊢
  have hd := Nat.div_add_mod F2 c
  have hdm := Nat.mod_lt F2 (show 0 < c by omega)
  have hτlo : c * (F2 / c) ≤ F2 := Nat.mul_div_le F2 c
  have hτhi : F2 < c * (F2 / c) + c := by omega
  have hτlo' : ((c * (F2 / c) : ℕ) : ℝ) ≤ F2 := by exact_mod_cast hτlo
  have hτhi' : (F2 : ℝ) < ((c * (F2 / c) : ℕ) : ℝ) + c := by exact_mod_cast hτhi
  have hA1 : ((⌊(Z : ℝ) * x₀⌋₊ : ℕ) : ℝ) ≤ A' := by exact_mod_cast hA'lo
  have hA2 : (A' : ℝ) < ((⌊(Z : ℝ) * x₀⌋₊ : ℕ) : ℝ) + c := by exact_mod_cast hA'hi
  have hr' : (r : ℝ) ≤ (a + 2) * c := by
    have h := (Nat.cast_le (α := ℝ)).mpr hr
    unfold slopeCarryBound at h
    push_cast at h
    exact h
  have hm' : (m : ℝ) ≤ a := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hval : ((A' + c * (m * (F2 / c)) + r : ℕ) : ℝ) =
      A' + m * ((c * (F2 / c) : ℕ) : ℝ) + r := by
    push_cast
    ring
  rw [hval, abs_le]
  have e1 : (m : ℝ) * ((c * (F2 / c) : ℕ) : ℝ) ≤ m * ((Z : ℝ) * t) :=
    mul_le_mul_of_nonneg_left (hτlo'.trans g1) hm0
  have e2 : (m : ℝ) * ((Z : ℝ) * t - 1 - c) ≤ m * ((c * (F2 / c) : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have e3 : (m : ℝ) * (1 + c) ≤ a * (1 + c) :=
    mul_le_mul_of_nonneg_right hm' (by positivity)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  constructor
  · nlinarith
  · nlinarith

/-! ### The two kinds of families -/

section Families

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)

/-- An edge family in dimension `a`: controls `z 0 z w_σ`, `j z z w_σ` (with the appended
identity loops for the residue `k`), lower point `⌊Z x_{p-|T|}⌋` and the increments `⌊Z t⌋ / c`
on `T` (`0` for the flat choice). -/
def tsImageFamily (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) {a : ℕ} {ε : ℝ}
    (geometry : F.ControlGeometry a ε) (ell : ℕ) (edge : F.OrientedColorEdge ε) (j : Fin q)
    (σ : F.transitionGroup) (p : ℕ) (T : CubeVertex a) (k : ℕ) : SlopeFamily q a :=
  SlopeFamily.ofHead F hq hc ell (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length
    (fun s => if s then F.imageControlRight j (geometry.loop σ)
      else F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ))
    (F.imageHead_length hq (geometry.loop σ) j) k
    ⌊(q : ℝ) ^ ell * (geometry.start edge + ((p - T.card : ℕ) : ℝ) * geometry.step edge)⌋₊
    (fun f i => if f then 0 else if i ∈ T then ⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ / c else 0)

/-- A carry family in dimension `a`: controls `[0]_2 z w_σ`, `[j]_2 z w_σ`, `C_0 = (a+2)c`,
`P = 20 C_0`, lower point `Z + 4 C_0 - a P` and the increments `P / c = 20 (a+2)`. -/
def tsCarryFamily (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) {a : ℕ} {ε : ℝ}
    (geometry : F.ControlGeometry a ε) (ell : ℕ) (j : ℕ) (σ : F.transitionGroup) (k : ℕ) :
    SlopeFamily q a :=
  SlopeFamily.ofHead F hq hc ell (F.carryControlWord hq 0 (geometry.loop σ)).length
    (fun s => F.carryControlWord hq (if s then j else 0) (geometry.loop σ))
    (fun s => by rw [F.carryControlWord_length, F.carryControlWord_length]) k
    (q ^ ell + 4 * slopeCarryBound a c - 20 * a * slopeCarryBound a c)
    (fun f _ => if f then 0 else 20 * (a + 2))

theorem tsControl_room (c len : ℕ) (hlen : c ≤ len) (hq : 2 ≤ q) : c + 1 ≤ q ^ len := by
  have h := Nat.lt_pow_self (n := len) (show 1 < q by omega)
  omega

/-- Paper, proof of `b:two-slopes`: the reference facts of an edge family (`a` arbitrary): the
structural facts, the lower values below the cut and their images along the progression. -/
theorem tsImageFamily_spec (hq : 2 ≤ q) {a c : ℕ} (hc : 1 ≤ c) (hcq : Nat.Coprime q c)
    (hgap : Nat.Coprime F.residueGap c) {ε : ℝ} (hε : ε ≤ 1) (geometry : F.ControlGeometry a ε)
    (edge : F.OrientedColorEdge ε) (j : Fin q) (σ : F.transitionGroup) (p : ℕ)
    (hpn : p ≤ geometry.count edge) (T : CubeVertex a) (ell b R : ℕ)
    (hb : ell + ((F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length +
      F.residueLength c) + 1 + R = b)
    (hrob : ∀ (i : Fin (geometry.count edge + 1)) (n : ℕ),
      |(n : ℝ) - (q : ℝ) ^ ell * (geometry.start edge + (i.val : ℝ) * geometry.step edge)| ≤
        (a + 3) * ((c : ℝ) + 1) →
      n < q ^ ell ∧ M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell n) =
        M.image Finset.univ (geometry.word edge i))
    {k : ℕ} (hk : k < c) (rc : CubeVertex a → ℕ) (hrc : ∀ I, rc I ≤ slopeCarryBound a c)
    (φ : SlopeFamily q a) (hφ : φ = tsImageFamily F hq hc geometry ell edge j σ p T k) :
    TSFamilyBasic φ c k b R ∧ φ.ell = ell ∧
      (∀ f I, φ.low c k f I (rc I) < q ^ ell) ∧
      (∀ I, M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell
        (φ.low c k false I (rc I))) =
          (geometry.imageAt edge (p - T.card + (T ∩ I).card)).val) ∧
      (∀ I, M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell
        (φ.low c k true I (rc I))) = (geometry.imageAt edge (p - T.card)).val) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨x₀, hx₀def⟩ : ∃ x₀ : ℝ,
      x₀ = geometry.start edge + ((p - T.card : ℕ) : ℝ) * geometry.step edge := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, A = ⌊(q : ℝ) ^ ell * x₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨F2, hF2def⟩ : ∃ F2 : ℕ, F2 = ⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ := ⟨_, rfl⟩
  have hstep := geometry.step_pos edge
  have hstart := geometry.start_pos hq edge
  have hx₀ : 0 ≤ x₀ := by rw [hx₀def]; positivity
  have hTcard : T.card ≤ a := by
    have := Finset.card_le_univ T
    simpa using this
  have hcnt := geometry.count_gt edge
  have hrobm : ∀ m : ℕ, m ≤ T.card → ∀ n : ℕ,
      |(n : ℝ) - (q : ℝ) ^ ell * (x₀ + m * geometry.step edge)| ≤ (a + 3) * ((c : ℝ) + 1) →
      n < q ^ ell ∧ M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell n) =
        (geometry.imageAt edge (p - T.card + m)).val := by
    intro m hm n hn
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
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hA : A + c < q ^ ell := by
    have f1 : (A : ℝ) ≤ (q : ℝ) ^ ell * x₀ := by rw [hAdef]; exact Nat.floor_le (by positivity)
    have f2 : (q : ℝ) ^ ell * x₀ < A + 1 := by rw [hAdef]; exact Nat.lt_floor_add_one _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h := hrobm 0 (Nat.zero_le _) (A + c) (by
      rw [abs_le]
      push_cast
      constructor <;> nlinarith)
    exact h.1
  have hφell : φ.ell = ell := by rw [hφ]; rfl
  have hφA : φ.A = A := by rw [hφ, hAdef, hx₀def]; rfl
  have hφlen : φ.len = (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop σ)).length +
      F.residueLength c := by rw [hφ]; rfl
  have hφinc : ∀ f i, φ.inc f i = if f then 0 else if i ∈ T then F2 / c else 0 := by
    intro f i
    rw [hφ, hF2def]
    rfl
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
  have hlowm : ∀ f I, ∃ m : ℕ, m ≤ T.card ∧ (f = true → m = 0) ∧ (f = false → m = (T ∩ I).card) ∧
      |((φ.low c k f I (rc I) : ℕ) : ℝ) - (q : ℝ) ^ ell * (x₀ + m * geometry.step edge)| ≤
        (a + 3) * ((c : ℝ) + 1) := by
    intro f I
    obtain ⟨m, hm, hm1, hm2, hsm⟩ := hsum f I
    refine ⟨m, hm, hm1, hm2, ?_⟩
    have hlow : φ.low c k f I (rc I) =
        (c * φ.e₀ c k - q ^ ell * k) + c * (m * (F2 / c)) + rc I := by
      unfold SlopeFamily.low
      rw [hsm, hφell]
    have herr := tsImageLowError (a := a) hc (q ^ ell) x₀ (geometry.step edge) hx₀ hstep.le
      (c * φ.e₀ c k - q ^ ell * k) (by push_cast; rw [← hAdef]; omega)
      (by push_cast; rw [← hAdef]; omega) m (hm.trans hTcard) (rc I) (hrc I)
    have e : ((q ^ ell : ℕ) : ℝ) = (q : ℝ) ^ ell := by push_cast; ring
    rw [e, ← hF2def] at herr
    rw [hlow]
    exact herr
  have hF2lt : F2 < q ^ ell := by
    have hcnt := geometry.count_gt edge
    have h1 : (1 : ℝ) ≤ geometry.count edge := by exact_mod_cast (show 1 ≤ geometry.count edge by omega)
    have h2 := geometry.span_lt edge
    have ht1 : geometry.step edge < 1 := by nlinarith
    have h3 : (F2 : ℝ) ≤ (q : ℝ) ^ ell * geometry.step edge := by
      rw [hF2def]; exact Nat.floor_le (by positivity)
    have h4 : (q : ℝ) ^ ell * geometry.step edge < (q : ℝ) ^ ell :=
      mul_lt_of_lt_one_right (pow_pos hqR _) ht1
    exact_mod_cast (show (F2 : ℝ) < (q : ℝ) ^ ell by linarith)
  refine ⟨?_, hφell, ?_, ?_, ?_⟩
  · exact {
      hc := hc
      total := by rw [hφell, hφlen]; exact hb
      hA := by rw [hφA, hφell]; omega
      hcl := by
        rw [hφlen]
        exact tsControl_room c _ (le_trans (F.residueLength_ge hc) (Nat.le_add_left _ _)) hq
      hk := hk
      hres := fun s => by
        rw [hφ]
        exact SlopeFamily.ofHead_u_mod F hq hc hcq hgap _ _ _ _ hk _ _ s
      hinc := by
        intro f i
        rw [hφinc]
        have h1 : q ^ ell ≤ q ^ b := Nat.pow_le_pow_right hq0 (by omega)
        have h2 : F2 / c ≤ F2 := Nat.div_le_self _ _
        split_ifs <;> omega }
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

/-- Paper, proof of `b:two-slopes`: the lower point of an edge family lies within `Z × span + 1`
above the common reference point `B_0 = ⌊Z x_0⌋`, and the increments add at most `a ⌊Z t⌋` in
slope-`c` units ("for both kinds, `A + ∑_{i∈I} P_i` differs from `B_0` by at most `ε Z_0/5`"). -/
theorem tsImageFamily_margin (hq : 2 ≤ q) {a c : ℕ} (hc : 1 ≤ c) {ε : ℝ}
    (geometry : F.ControlGeometry a ε) (edge : F.OrientedColorEdge ε) (j : Fin q)
    (σ : F.transitionGroup) (p : ℕ) (hpn : p ≤ geometry.count edge) (T : CubeVertex a)
    (ell k : ℕ) (φ : SlopeFamily q a) (hφ : φ = tsImageFamily F hq hc geometry ell edge j σ p T k) :
    ⌊(q : ℝ) ^ ell * geometry.start edge⌋₊ ≤ φ.A ∧
      (φ.A : ℝ) ≤ ⌊(q : ℝ) ^ ell * geometry.start edge⌋₊ +
        (q : ℝ) ^ ell * ((geometry.count edge : ℝ) * geometry.step edge) + 1 ∧
      (∀ f I, c * ∑ i ∈ I, φ.inc f i ≤ a * ⌊(q : ℝ) ^ ell * geometry.step edge⌋₊) ∧
      ((⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ : ℕ) : ℝ) ≤
        (q : ℝ) ^ ell * geometry.step edge := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hstep := geometry.step_pos edge
  have hstart := geometry.start_pos hq edge
  have hZ : (0 : ℝ) < (q : ℝ) ^ ell := pow_pos hqR _
  have hφA : φ.A = ⌊(q : ℝ) ^ ell * (geometry.start edge +
      ((p - T.card : ℕ) : ℝ) * geometry.step edge)⌋₊ := by rw [hφ]; rfl
  have hφinc : ∀ f i, φ.inc f i = if f then 0 else
      if i ∈ T then ⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ / c else 0 := by
    intro f i; rw [hφ]; rfl
  have hp : ((p - T.card : ℕ) : ℝ) ≤ geometry.count edge := by
    exact_mod_cast (show p - T.card ≤ geometry.count edge by omega)
  have hp0 : (0 : ℝ) ≤ ((p - T.card : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, Nat.floor_le (by positivity)⟩
  · rw [hφA]
    apply Nat.floor_le_floor
    have : 0 ≤ (q : ℝ) ^ ell * (((p - T.card : ℕ) : ℝ) * geometry.step edge) := by positivity
    nlinarith
  · rw [hφA]
    have h1 := Nat.floor_le (show 0 ≤ (q : ℝ) ^ ell * (geometry.start edge +
      ((p - T.card : ℕ) : ℝ) * geometry.step edge) by positivity)
    have h2 := Nat.lt_floor_add_one ((q : ℝ) ^ ell * geometry.start edge)
    have h3 : (q : ℝ) ^ ell * (((p - T.card : ℕ) : ℝ) * geometry.step edge) ≤
        (q : ℝ) ^ ell * ((geometry.count edge : ℝ) * geometry.step edge) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hstep.le) hZ.le
    nlinarith
  · intro f I
    have hTcard : (T ∩ I).card ≤ a := by
      have := Finset.card_le_univ (T ∩ I)
      simpa using this
    simp only [hφinc]
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
      have h1 : c * (⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ / c) ≤
          ⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ := Nat.mul_div_le _ _
      have h2 : (I ∩ T).card ≤ a := by rw [Finset.inter_comm]; exact hTcard
      calc c * ((I ∩ T).card * (⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ / c))
          = (I ∩ T).card * (c * (⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ / c)) := by ring
        _ ≤ a * ⌊(q : ℝ) ^ ell * geometry.step edge⌋₊ := Nat.mul_le_mul h2 h1
    · simp

/-- Paper, proof of `b:two-slopes`: the reference facts of a carry family (`a ≥ 1`): exactly the
active full vertex carries into the control. -/
theorem tsCarryFamily_spec (hq : 2 ≤ q) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hcq : Nat.Coprime q c) (hgap : Nat.Coprime F.residueGap c) {ε : ℝ}
    (geometry : F.ControlGeometry a ε) (j : ℕ) (σ : F.transitionGroup) (ell b R : ℕ)
    (hb : ell + ((F.carryControlWord hq 0 (geometry.loop σ)).length + F.residueLength c) + 1 +
      R = b)
    (hZ : 25 * (a + 1) * slopeCarryBound a c ≤ q ^ ell) {k : ℕ} (hk : k < c)
    (rc : CubeVertex a → ℕ) (hrc : ∀ I, rc I ≤ slopeCarryBound a c)
    (φ : SlopeFamily q a) (hφ : φ = tsCarryFamily F hq hc geometry ell j σ k) :
    TSFamilyBasic φ c k b R ∧ φ.ell = ell ∧
      φ.A = q ^ ell + 4 * slopeCarryBound a c - 20 * a * slopeCarryBound a c ∧
      (∀ f I, c * ∑ i ∈ I, φ.inc f i ≤ 20 * a * slopeCarryBound a c) ∧
      (q ^ ell ≤ φ.low c k false Finset.univ (rc Finset.univ) ∧
        φ.low c k false Finset.univ (rc Finset.univ) < 2 * q ^ ell) ∧
      (∀ f I, (f = true ∨ I ≠ Finset.univ) → φ.low c k f I (rc I) < q ^ ell) := by
  have hq0 : 0 < q := by omega
  set C₀ := slopeCarryBound a c with hC₀
  have hC₀c : 3 * c ≤ C₀ := by rw [hC₀]; unfold slopeCarryBound; nlinarith
  have hφell : φ.ell = ell := by rw [hφ]; rfl
  have hφA : φ.A = q ^ ell + 4 * C₀ - 20 * a * C₀ := by rw [hφ]; rfl
  have hφlen : φ.len = (F.carryControlWord hq 0 (geometry.loop σ)).length +
      F.residueLength c := by rw [hφ]; rfl
  have hφinc : ∀ f i, φ.inc f i = if f then 0 else 20 * (a + 2) := by
    intro f i; rw [hφ]; rfl
  have hsum : ∀ f I, ∑ i ∈ I, φ.inc f i = if f then 0 else 20 * (a + 2) * I.card := by
    intro f I
    simp only [hφinc]
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_comm]
    · simp
  have hcard : ∀ I : CubeVertex a, I.card ≤ a := fun I => by
    simpa using Finset.card_le_univ I
  have hbounds := φ.e₀_bounds hc k
  rw [hφA, hφell] at hbounds
  have hcsum : ∀ I : CubeVertex a, c * (20 * (a + 2) * I.card) = 20 * I.card * C₀ := by
    intro I; rw [hC₀]; unfold slopeCarryBound; ring
  have hlow : ∀ f I, φ.low c k f I (rc I) =
      (c * φ.e₀ c k - q ^ ell * k) + (if f then 0 else 20 * I.card * C₀) + rc I := by
    intro f I
    unfold SlopeFamily.low
    rw [hsum, hφell]
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte, hcsum]
    · simp
  have h20 : 20 * a * C₀ ≤ q ^ ell := by
    have : 20 * a * C₀ ≤ 25 * (a + 1) * C₀ := Nat.mul_le_mul_right _ (by omega)
    omega
  have h20' : 20 * C₀ ≤ 20 * a * C₀ := by nlinarith
  refine ⟨?_, hφell, hφA, ?_, ?_, ?_⟩
  · exact {
      hc := hc
      total := by rw [hφell, hφlen]; exact hb
      hA := by rw [hφA, hφell]; omega
      hcl := by
        rw [hφlen]
        exact tsControl_room c _ (le_trans (F.residueLength_ge hc) (Nat.le_add_left _ _)) hq
      hk := hk
      hres := fun s => by
        rw [hφ]
        exact SlopeFamily.ofHead_u_mod F hq hc hcq hgap _ _ _ _ hk _ _ s
      hinc := by
        intro f i
        rw [hφinc]
        have h1 : q ^ ell ≤ q ^ b := Nat.pow_le_pow_right hq0 (by omega)
        have h2 : 20 * (a + 2) ≤ 20 * a * C₀ := by
          have h4 : 1 ≤ a * c := Nat.mul_le_mul ha hc
          have h5 : 20 * a * C₀ = 20 * (a + 2) * (a * c) := by
            rw [hC₀]; unfold slopeCarryBound; ring
          rw [h5]
          exact Nat.le_mul_of_pos_right _ h4
        have h3 : 20 * a * C₀ < 25 * (a + 1) * C₀ :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        split_ifs <;> omega }
  · intro f I
    rw [hsum]
    split_ifs
    · simp
    · rw [hcsum]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hcard I))
  · rw [hlow]
    have h1 := hrc Finset.univ
    have h2 : (Finset.univ : CubeVertex a).card = a := by simp
    simp only [Bool.false_eq_true, ↓reduceIte, h2]
    omega
  · intro f I hfI
    rw [hlow]
    have h1 := hrc I
    rcases hfI with rfl | hI
    · simp only [↓reduceIte]
      omega
    · have h2 : I.card + 1 ≤ a := by
        have h3 : I.card < (Finset.univ : CubeVertex a).card := Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr hI)
        simp at h3
        omega
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h3 : 20 * I.card * C₀ + 20 * C₀ ≤ 20 * a * C₀ := by nlinarith
        omega
      · simp only [↓reduceIte]
        omega

end Families

end GelfondSarnak.ArithmeticTools
