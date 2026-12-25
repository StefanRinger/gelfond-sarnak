import GelfondSarnak.PisotNumeration.COstKDom

/-!
# Marked Ostrowski cube: the local moves and the orbit bound for `𝒜`

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube` (cube order `2`): the vertices
are `y + c_i` and `y + z + c_i`, `c_{i₀}` the reference offset. "Translating `y_0` by `α q_k`
performs them all. The domains are disjoint by the full vertex's digit at `k-1`, so swapping them
gives a Haar-preserving involution. Disjoint windows commute and preserve all tests. Their
alternating increment is `(-1)^{a+1} a_* θ_0`."

* `costkFwPred`, `costkBwPred`: the forward and changed domains at a center `k`;
* `costk_move_fwd`, `costk_move_bwd`: the local moves;
* `costk_inner_bound`:
  `|∫_y G(y)| ≤ ∫_y exp(-2‖a_*θ_{i₀}‖²)^{#{centers at which y is in a domain}}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ} {ι : Type*}

/-! ### The cube of order two -/

/-- The vertices `y + b z + c_i`. -/
def costkVert (z : ℝ) (c : ι → ℝ) (i : ι) (b : Bool) (y : ℝ) : ℝ :=
  y + (if b then z else 0) + c i

/-- The circle digits of the vertices. -/
def costkDig (a : ℕ → ℕ) (z : ℝ) (c : ι → ℝ) (y : ℝ) : ι → Bool → ℕ → ℕ :=
  fun i b j => circDigit a j (costkVert z c i b y)

/-- `B_c(x) = ∏_i e(θ_i Z_h(x + c_i))` for offsets indexed by `ι`. -/
def costkB [Fintype ι] (a : ℕ → ℕ) (h : ℕ) (θ c : ι → ℝ) (x : ℝ) : ℂ :=
  ∏ i, eR (θ i * (costcZ a h (x + c i) : ℝ))

/-- The cube product of order two, `B_c(y) 𝒞 B_c(y + z)`. -/
def costkG [Fintype ι] (a : ℕ → ℕ) (h : ℕ) (θ c : ι → ℝ) (z y : ℝ) : ℂ :=
  costkB a h θ c y * (starRingEnd ℂ) (costkB a h θ c (y + z))

/-- The phase of the cube product. -/
def costkPhase [Fintype ι] (a : ℕ → ℕ) (h : ℕ) (θ c : ι → ℝ) (z y : ℝ) : ℝ :=
  ∑ i, θ i * ((costcZ a h (costkVert z c i false y) : ℝ) - costcZ a h (costkVert z c i true y))

lemma costk_G_eq [Fintype ι] (h : ℕ) (θ c : ι → ℝ) (z y : ℝ) :
    costkG a h θ c z y = eR (costkPhase a h θ c z y) := by
  unfold costkG costkB costkPhase costkVert
  rw [map_prod, ← prod_mul_distrib, costk_eR_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [costk_conj_eR, ← costk_eR_add]
  simp only [Bool.false_eq_true, ite_false, add_zero, ite_true]
  ring_nf

lemma costk_vert_add (z : ℝ) (c : ι → ℝ) (i : ι) (b : Bool) (y t : ℝ) :
    costkVert z c i b (y + t) = costkVert z c i b y + t := by
  unfold costkVert; ring

lemma costk_vert_sub (z : ℝ) (c : ι → ℝ) (i : ι) (b : Bool) (y t : ℝ) :
    costkVert z c i b (y - t) = costkVert z c i b y - t := by
  unfold costkVert; ring

/-! ### The domains -/

/-- The forward domain at the center `k` (window `[k-U, k+U)`): the proper and full reference
words before the change, and for every external stream a common admissible word. -/
def costkFwPred (a : ℕ → ℕ) (i₀ : ι) (k s U : ℕ) (D : ι → Bool → ℕ → ℕ) : Prop :=
  costkRefFwP k s (D i₀ false) ∧ costkRefFwF k s (D i₀ true) ∧
    ∀ i, i ≠ i₀ → (∀ j, k - U ≤ j → j < k + U → D i false j = D i true j) ∧
      ∃ W, costkAdm a k (k - U) (k + U) (D i false) W

/-- The changed domain at the center `k`. -/
def costkBwPred (a : ℕ → ℕ) (i₀ : ι) (k s U : ℕ) (D : ι → Bool → ℕ → ℕ) : Prop :=
  costkRefBwP k s (D i₀ false) ∧ costkRefBwF k s (D i₀ true) ∧
    ∀ i, i ≠ i₀ → (∀ j, k - U ≤ j → j < k + U → D i false j = D i true j) ∧
      ∃ W, costkAdmNeg a k (k - U) (k + U) (D i false) W

lemma costk_fwPred_congr {i₀ : ι} {k s U : ℕ} (hU : 3 ≤ U) {D D' : ι → Bool → ℕ → ℕ}
    (hDD : ∀ i b j, k - U ≤ j → j < k + U → D i b j = D' i b j) :
    costkFwPred a i₀ k s U D ↔ costkFwPred a i₀ k s U D' := by
  unfold costkFwPred costkRefFwP costkRefFwF
  rw [hDD i₀ false (k - 1) (by omega) (by omega), hDD i₀ false k (by omega) (by omega),
    hDD i₀ false (k + 1) (by omega) (by omega), hDD i₀ true (k - 2) (by omega) (by omega),
    hDD i₀ true (k - 1) (by omega) (by omega), hDD i₀ true k (by omega) (by omega),
    hDD i₀ true (k + 1) (by omega) (by omega), hDD i₀ true (k + 2) (by omega) (by omega)]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  refine imp_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun j => imp_congr_right fun h1 => imp_congr_right fun h2 => by
      rw [hDD i false j h1 h2, hDD i true j h1 h2]
  · exact exists_congr fun W => costk_adm_congr (by omega) fun j h1 h2 => hDD i false j h1 h2

lemma costk_bwPred_congr {i₀ : ι} {k s U : ℕ} (hU : 3 ≤ U) {D D' : ι → Bool → ℕ → ℕ}
    (hDD : ∀ i b j, k - U ≤ j → j < k + U → D i b j = D' i b j) :
    costkBwPred a i₀ k s U D ↔ costkBwPred a i₀ k s U D' := by
  unfold costkBwPred costkRefBwP costkRefBwF
  rw [hDD i₀ false (k - 1) (by omega) (by omega), hDD i₀ false k (by omega) (by omega),
    hDD i₀ false (k + 1) (by omega) (by omega), hDD i₀ true (k - 2) (by omega) (by omega),
    hDD i₀ true (k - 1) (by omega) (by omega), hDD i₀ true k (by omega) (by omega),
    hDD i₀ true (k + 1) (by omega) (by omega), hDD i₀ true (k + 2) (by omega) (by omega)]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  refine imp_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun j => imp_congr_right fun h1 => imp_congr_right fun h2 => by
      rw [hDD i false j h1 h2, hDD i true j h1 h2]
  · exact exists_congr fun W => costk_admNeg_congr (by omega) fun j h1 h2 => hDD i false j h1 h2

/-! ### The local moves -/

lemma costk_dig_lt (hb : Bounded a A) {h : ℕ} (z : ℝ) (c : ι → ℝ) (y : ℝ) (i : ι) (b : Bool)
    {j : ℕ} (hj : j < h) :
    costkDig a z c y i b j = digit a j (cellIndex a h (costkVert z c i b y)) :=
  cost_circDigit_eq hb hj _

lemma costk_dig_add_int (hb : Bounded a A) (z : ℝ) (c : ι → ℝ) (y : ℝ) (m : ℤ) :
    costkDig a z c (y + m) = costkDig a z c y := by
  funext i b j
  unfold costkDig
  rw [costk_vert_add, costk_circDigit_add_int hb]

/-- Paper: c:ostrowski-cube. The forward move at the center `k`: translation by `α q_k` maps
the forward domain into the changed domain, changes vertex digits only on `[k-U, k+U)`, and adds
`a_* θ_{i₀}` to the phase. -/
lemma costk_move_fwd [Fintype ι] [DecidableEq ι] (hb : Bounded a A) {h k s U : ℕ} (hU : 3 ≤ U)
    (hk : U + 2 ≤ k) (hkh : k + U < h) (hs : a (k + 1) = s) (hs1 : 1 ≤ s) {i₀ : ι} {θ c : ι → ℝ}
    {z y : ℝ} (hy : costkFwPred a i₀ k s U (costkDig a z c y)) :
    (∀ i b j, j < h → ¬ (k - U ≤ j ∧ j < k + U) →
      costkDig a z c (y + alpha a * q a k) i b j = costkDig a z c y i b j) ∧
    costkBwPred a i₀ k s U (costkDig a z c (y + alpha a * q a k)) ∧
    costkPhase a h θ c z (y + alpha a * q a k) = costkPhase a h θ c z y + s * θ i₀ := by
  obtain ⟨hP, hF, hX⟩ := hy
  set t := alpha a * q a k
  -- the reference vertices
  have hWP := costk_refP_adm hb (by omega) hs hs1 hP
  obtain ⟨dP, zP⟩ := costk_vert_fwd hb (show 1 ≤ k - 1 by omega) (show k - 1 < k + 2 by omega)
    (show k + 2 < h by omega) hWP
  have hWF := costk_refF_adm hb (by omega) hs hs1 hF
  obtain ⟨dF, zF⟩ := costk_vert_fwd hb (show 1 ≤ k - 2 by omega) (show k - 2 < k + 3 by omega)
    (show k + 3 < h by omega) hWF
  -- the external vertices
  have hext : ∀ i, i ≠ i₀ → ∃ W, costkAdm a k (k - U) (k + U) (costkDig a z c y i false) W ∧
      costkAdm a k (k - U) (k + U) (costkDig a z c y i true) W := by
    intro i hi
    obtain ⟨hcom, W, hW⟩ := hX i hi
    exact ⟨W, hW, (costk_adm_congr (by omega) fun j h1 h2 => hcom j h1 h2).mp hW⟩
  choose! Wx hWx using hext
  have hvt : ∀ i b, costkVert z c i b (y + t) = costkVert z c i b y + t :=
    fun i b => costk_vert_add z c i b y t
  have hdx : ∀ i, i ≠ i₀ → ∀ b, ∀ j, j < h → costkDig a z c (y + t) i b j =
      costkRepl (costkDig a z c y i b) (Wx i) (k - U) (k + U) j := by
    intro i hi b j hj
    unfold costkDig; rw [hvt]
    cases b
    · exact (costk_vert_fwd hb (by omega) (by omega) hkh (hWx i hi).1).1 j hj
    · exact (costk_vert_fwd hb (by omega) (by omega) hkh (hWx i hi).2).1 j hj
  have hdP : ∀ j, j < h → costkDig a z c (y + t) i₀ false j =
      costkRepl (costkDig a z c y i₀ false) (costkSingle k s) (k - 1) (k + 2) j := by
    intro j hj; unfold costkDig; rw [hvt]; exact dP j hj
  have hdF : ∀ j, j < h → costkDig a z c (y + t) i₀ true j =
      costkRepl (costkDig a z c y i₀ true) (costkSingle (k + 1) 1) (k - 2) (k + 3) j := by
    intro j hj; unfold costkDig; rw [hvt]; exact dF j hj
  refine ⟨?_, ?_, ?_⟩
  · -- digits outside the window
    intro i b j hj hout
    by_cases hi : i = i₀
    · subst hi
      cases b
      · rw [hdP j hj, costk_repl_out (by omega)]
      · rw [hdF j hj, costk_repl_out (by omega)]
    · rw [hdx i hi b j hj, costk_repl_out hout]
  · -- the changed domain
    obtain ⟨p1, p2, p3⟩ := hP
    obtain ⟨f1, f2, f3, f4, f5⟩ := hF
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun i hi => ⟨fun j h1 h2 => ?_, ?_⟩⟩
    · rw [hdP _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkSingle, show k - 1 ≠ k by omega]
    · rw [hdP _ (by omega), costk_repl_win (by omega) (by omega)]; simp [costkSingle]
    · rw [hdP _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkSingle]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkSingle, show k - 2 ≠ k + 1 by omega]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkSingle, show k - 1 ≠ k + 1 by omega]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkSingle]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]; simp [costkSingle]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkSingle]
    · rw [hdx i hi false j (by omega), hdx i hi true j (by omega), costk_repl_win h1 h2,
        costk_repl_win h1 h2]
    · refine ⟨costkDig a z c y i false, ?_⟩
      have hback := costk_adm_back (by omega) (costk_circDigit_adm hb _) (hWx i hi).1
      refine (costk_admNeg_congr (by omega) fun j h1 h2 => ?_).mp hback
      rw [hdx i hi false j (by omega)]; rfl
  · -- the phase
    have hZ : ∀ i, ((costcZ a h (costkVert z c i false (y + t)) : ℝ) -
        costcZ a h (costkVert z c i true (y + t))) =
        ((costcZ a h (costkVert z c i false y) : ℝ) - costcZ a h (costkVert z c i true y)) +
          (if i = i₀ then (s : ℝ) else 0) := by
      intro i
      rw [hvt, hvt]
      by_cases hi : i = i₀
      · subst hi
        have e1 : ((costcZ a h (costkVert z c i false y + t) : ℤ) : ℝ) =
            (costcZ a h (costkVert z c i false y) : ℝ) + 1 := by
          rw [zP, costk_sum_Ico3 _ (by omega)]
          obtain ⟨p1, p2, p3⟩ := hP
          simp only [costkDig] at p1 p2 p3
          simp only [costkSingle, show k - 1 ≠ k by omega, show k + 1 ≠ k by omega, ite_false,
            ite_true, p1, p2, p3]
          push_cast [Nat.cast_sub hs1]; ring
        have e2 : ((costcZ a h (costkVert z c i true y + t) : ℤ) : ℝ) =
            (costcZ a h (costkVert z c i true y) : ℝ) + (1 - s) := by
          rw [zF, costk_sum_Ico5 _ (by omega)]
          obtain ⟨f1, f2, f3, f4, f5⟩ := hF
          simp only [costkDig] at f1 f2 f3 f4 f5
          simp only [costkSingle, show k - 2 ≠ k + 1 by omega, show k - 1 ≠ k + 1 by omega,
            show k ≠ k + 1 by omega, show k + 2 ≠ k + 1 by omega, ite_false, ite_true, f1, f2, f3,
            f4, f5]
          push_cast [Nat.cast_sub hs1]; ring
        simp only [Int.cast_natCast] at e1 e2
        rw [e1, e2, ite_eq_left rfl]; ring
      · obtain ⟨h1, h2⟩ := hWx i hi
        have e1 := (costk_vert_fwd hb (by omega) (by omega) hkh h1).2
        have e2 := (costk_vert_fwd hb (by omega) (by omega) hkh h2).2
        have hsum : ∑ j ∈ Ico (k - U) (k + U), ((Wx i j : ℤ) - costkDig a z c y i false j) =
            ∑ j ∈ Ico (k - U) (k + U), ((Wx i j : ℤ) - costkDig a z c y i true j) :=
          sum_congr rfl fun j hj => by
            rw [(hX i hi).1 j (by simp at hj; omega) (by simp at hj; omega)]
        simp only [costkDig] at hsum
        have e1' := congrArg (fun x : ℤ => (x : ℝ)) e1
        have e2' := congrArg (fun x : ℤ => (x : ℝ)) e2
        simp only [Int.cast_add, Int.cast_natCast] at e1' e2'
        rw [e1', e2', hsum, ite_eq_right hi]; ring
    unfold costkPhase
    simp only [hZ, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring

/-- Paper: c:ostrowski-cube. The backward move at the center `k`. -/
lemma costk_move_bwd (hb : Bounded a A) {h k s U : ℕ} (hU : 3 ≤ U)
    (hk : U + 2 ≤ k) (hkh : k + U < h) (hs : a (k + 1) = s) (hs1 : 1 ≤ s) {i₀ : ι} {c : ι → ℝ}
    {z y : ℝ} (hy : costkBwPred a i₀ k s U (costkDig a z c y)) :
    (∀ i b j, j < h → ¬ (k - U ≤ j ∧ j < k + U) →
      costkDig a z c (y - alpha a * q a k) i b j = costkDig a z c y i b j) ∧
    costkFwPred a i₀ k s U (costkDig a z c (y - alpha a * q a k)) := by
  obtain ⟨hP, hF, hX⟩ := hy
  set t := alpha a * q a k
  have hWP := costk_refP_admNeg hb (by omega) hs hs1 hP
  have dP := costk_vert_bwd hb (show 1 ≤ k - 1 by omega) (show k - 1 < k + 2 by omega)
    (show k + 2 < h by omega) hWP
  have hWF := costk_refF_admNeg hb (by omega) hs hs1 hF
  have dF := costk_vert_bwd hb (show 1 ≤ k - 2 by omega) (show k - 2 < k + 3 by omega)
    (show k + 3 < h by omega) hWF
  have hext : ∀ i, i ≠ i₀ → ∃ W, costkAdmNeg a k (k - U) (k + U) (costkDig a z c y i false) W ∧
      costkAdmNeg a k (k - U) (k + U) (costkDig a z c y i true) W := by
    intro i hi
    obtain ⟨hcom, W, hW⟩ := hX i hi
    exact ⟨W, hW, (costk_admNeg_congr (by omega) fun j h1 h2 => hcom j h1 h2).mp hW⟩
  choose! Wx hWx using hext
  have hvt : ∀ i b, costkVert z c i b (y - t) = costkVert z c i b y - t :=
    fun i b => costk_vert_sub z c i b y t
  have hdx : ∀ i, i ≠ i₀ → ∀ b, ∀ j, j < h → costkDig a z c (y - t) i b j =
      costkRepl (costkDig a z c y i b) (Wx i) (k - U) (k + U) j := by
    intro i hi b j hj
    unfold costkDig; rw [hvt]
    cases b
    · exact costk_vert_bwd hb (by omega) (by omega) hkh (hWx i hi).1 j hj
    · exact costk_vert_bwd hb (by omega) (by omega) hkh (hWx i hi).2 j hj
  have hdP : ∀ j, j < h → costkDig a z c (y - t) i₀ false j =
      costkRepl (costkDig a z c y i₀ false) (costkSingle k (s - 1)) (k - 1) (k + 2) j := by
    intro j hj; unfold costkDig; rw [hvt]; exact dP j hj
  have hdF : ∀ j, j < h → costkDig a z c (y - t) i₀ true j =
      costkRepl (costkDig a z c y i₀ true) (costkPair k (s - 1)) (k - 2) (k + 3) j := by
    intro j hj; unfold costkDig; rw [hvt]; exact dF j hj
  refine ⟨?_, ?_⟩
  · intro i b j hj hout
    by_cases hi : i = i₀
    · subst hi
      cases b
      · rw [hdP j hj, costk_repl_out (by omega)]
      · rw [hdF j hj, costk_repl_out (by omega)]
    · rw [hdx i hi b j hj, costk_repl_out hout]
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun i hi => ⟨fun j h1 h2 => ?_, ?_⟩⟩
    · rw [hdP _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkSingle, show k - 1 ≠ k by omega]
    · rw [hdP _ (by omega), costk_repl_win (by omega) (by omega)]; simp [costkSingle]
    · rw [hdP _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkSingle]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkPair, show k - 2 ≠ k - 1 by omega, show k - 2 ≠ k by omega]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkPair]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkPair, show k ≠ k - 1 by omega]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkPair, show k + 1 ≠ k - 1 by omega]
    · rw [hdF _ (by omega), costk_repl_win (by omega) (by omega)]
      simp [costkPair, show k + 2 ≠ k - 1 by omega]
    · rw [hdx i hi false j (by omega), hdx i hi true j (by omega), costk_repl_win h1 h2,
        costk_repl_win h1 h2]
    · refine ⟨costkDig a z c y i false, ?_⟩
      have hback := costk_admNeg_back (by omega) (costk_circDigit_adm hb _) (hWx i hi).1
      refine (costk_adm_congr (by omega) fun j h1 h2 => ?_).mp hback
      rw [hdx i hi false j (by omega)]; rfl

/-! ### The orbit bound -/

open Classical in
/-- Paper: c:ostrowski-cube (the involutions at the centers `κ v`). For centers with
`a_{κ_v + 1} = a_*`, windows `[κ_v - U, κ_v + U)` inside `[2, h)` and pairwise disjoint,
`|∫_y G(y)| ≤ ∫_y exp(-2‖a_* θ_{i₀}‖²)^{#{v : y ∈ fw_v ∪ bw_v}}`. -/
theorem costk_inner_bound [Fintype ι] [DecidableEq ι] (hb : Bounded a A) {h s U N : ℕ}
    (κ : Fin N → ℕ) (hU : 3 ≤ U) (hs1 : 1 ≤ s)
    (hκ : ∀ v, U + 2 ≤ κ v ∧ κ v + U < h ∧ a (κ v + 1) = s)
    (hsep : ∀ v w, v ≠ w → κ v + 2 * U ≤ κ w ∨ κ w + 2 * U ≤ κ v) (i₀ : ι) (θ c : ι → ℝ)
    (z : ℝ) :
    ‖∫ y in Set.Ico (0 : ℝ) 1, costkG a h θ c z y‖ ≤
      ∫ y in Set.Ico (0 : ℝ) 1, Real.exp (-2 * distZ (s * θ i₀) ^ 2) ^
        (univ.filter fun v => y ∈ {y | costkFwPred a i₀ (κ v) s U (costkDig a z c y)} ∪
          {y | costkBwPred a i₀ (κ v) s U (costkDig a z c y)}).card := by
  set fw : Fin N → Set ℝ := fun v => {y | costkFwPred a i₀ (κ v) s U (costkDig a z c y)}
  set bw : Fin N → Set ℝ := fun v => {y | costkBwPred a i₀ (κ v) s U (costkDig a z c y)}
  have hvm : ∀ m : ι × Bool, Measurable fun y : ℝ => costkVert z c m.1 m.2 y := fun m => by
    unfold costkVert; fun_prop
  have hcells : ∀ (P : (ι → Bool → ℕ → ℕ) → Prop) (k : ℕ),
      (∀ D D' : ι → Bool → ℕ → ℕ, (∀ i b j, k - U ≤ j → j < k + U → D i b j = D' i b j) →
        (P D ↔ P D')) → k + U < h → MeasurableSet {y | P (costkDig a z c y)} := by
    intro P k hP hkh
    have := costk_meas_of_cells hb (Ω := ℝ) (M := ι × Bool) h hvm
      (fun V => P fun i b j => digit a j (V (i, b)))
    have e : {y | P (costkDig a z c y)} =
        {y | P fun i b j => digit a j (cellIndex a h (costkVert z c (i, b).1 (i, b).2 y))} := by
      ext y
      exact hP _ _ fun i b j _ hj => costk_dig_lt hb z c y i b (by omega)
    rw [e]; exact this
  have hfw : ∀ v, MeasurableSet (fw v) := fun v =>
    hcells _ (κ v) (fun D D' hDD => costk_fwPred_congr hU hDD) (hκ v).2.1
  have hbw : ∀ v, MeasurableSet (bw v) := fun v =>
    hcells _ (κ v) (fun D D' hDD => costk_bwPred_congr hU hDD) (hκ v).2.1
  have hper : ∀ y : ℝ, costkDig a z c (y + 1) = costkDig a z c y := fun y => by
    have := costk_dig_add_int (a := a) hb z c y 1; simpa using this
  have hfwp : ∀ v y, y + 1 ∈ fw v ↔ y ∈ fw v := fun v y => by
    simp only [fw, Set.mem_ofPred_eq, hper]
  have hbwp : ∀ v y, y + 1 ∈ bw v ↔ y ∈ bw v := fun v y => by
    simp only [bw, Set.mem_ofPred_eq, hper]
  have hd : ∀ v, Disjoint (fw v) (bw v) := fun v => Set.disjoint_left.2 fun y h1 h2 => by
    have e1 := h1.2.1.2.1
    have e2 := h2.2.1.2.1
    rw [e1] at e2; exact one_ne_zero e2
  have hdisj : ∀ v w, w ≠ v → ∀ j, κ w - U ≤ j → j < κ w + U →
      j < h ∧ ¬ (κ v - U ≤ j ∧ j < κ v + U) := by
    intro v w hwv j h1 h2
    have := hκ v; have := hκ w
    rcases hsep v w hwv.symm with h3 | h3 <;> omega
  have hGm : Measurable (costkG a h θ c z) := by
    have : costkG a h θ c z = fun y => eR (costkPhase a h θ c z y) := funext fun y => costk_G_eq h θ c z y
    rw [this]
    refine costk_eR_measurable.comp ?_
    unfold costkPhase
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    exact ((costk_Z_measurable hb h).comp (hvm (i, false))).sub
      ((costk_Z_measurable hb h).comp (hvm (i, true)))
  have hG1 : ∀ y, ‖costkG a h θ c z y‖ ≤ 1 := fun y => by
    rw [costk_G_eq, costk_norm_eR]
  have hGp : ∀ y, costkG a h θ c z (y + 1) = costkG a h θ c z y := fun y => by
    rw [costk_G_eq, costk_G_eq]
    congr 1
    unfold costkPhase
    refine sum_congr rfl fun i _ => ?_
    rw [costk_vert_add, costk_vert_add]
    have h1 := costk_Z_add_int (a := a) hb h (costkVert z c i false y) 1
    have h2 := costk_Z_add_int (a := a) hb h (costkVert z c i true y) 1
    simp only [Int.cast_one] at h1 h2
    rw [h1, h2]
  refine costk_orbit_bound (costkG a h θ c z) hGm hG1 hGp (fun v => alpha a * q a (κ v)) fw bw
    hfw hbw hfwp hbwp hd ?_ ?_ (s * θ i₀) ?_
  · intro v y hy
    obtain ⟨hU1, hU2, hU3⟩ := hκ v
    obtain ⟨m1, m2, _⟩ := costk_move_fwd (θ := θ) hb hU hU1 hU2 hU3 hs1 hy
    refine ⟨m2, fun w hw => ⟨?_, ?_⟩⟩
    · exact costk_fwPred_congr hU fun i b j h1 h2 =>
        m1 i b j (hdisj v w hw j h1 h2).1 (hdisj v w hw j h1 h2).2
    · exact costk_bwPred_congr hU fun i b j h1 h2 =>
        m1 i b j (hdisj v w hw j h1 h2).1 (hdisj v w hw j h1 h2).2
  · intro v y hy
    obtain ⟨hU1, hU2, hU3⟩ := hκ v
    obtain ⟨m1, m2⟩ := costk_move_bwd hb hU hU1 hU2 hU3 hs1 hy
    refine ⟨m2, fun w hw => ⟨?_, ?_⟩⟩
    · exact costk_fwPred_congr hU fun i b j h1 h2 =>
        m1 i b j (hdisj v w hw j h1 h2).1 (hdisj v w hw j h1 h2).2
    · exact costk_bwPred_congr hU fun i b j h1 h2 =>
        m1 i b j (hdisj v w hw j h1 h2).1 (hdisj v w hw j h1 h2).2
  · intro v y hy
    obtain ⟨hU1, hU2, hU3⟩ := hκ v
    obtain ⟨_, _, m3⟩ := costk_move_fwd (θ := θ) hb hU hU1 hU2 hU3 hs1 hy
    rw [costk_G_eq, costk_G_eq, m3, costk_eR_add]

end GelfondSarnak.PisotNumeration.COst
