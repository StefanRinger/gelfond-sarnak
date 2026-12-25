import GelfondSarnak.Pisot.ParamCount

/-!
# The approximation on one residue class (Appendix E, "We detail the approximation of `V(n)`")

"On each resulting interval the candidate orbit table is a bounded function of `x_v`.
Lemma `c:ray-tori` expresses it, on finitely many fixed residue classes, as a translated function
of `t = (β,…,β^{d−1})^t n/M mod 1` on `𝕋^{d−1}`. … Neighborhoods of the remaining hyperplanes
have volume `O_w(δ)` uniformly in their translations … then convolve with product Fejér kernels
of a fixed sufficiently large degree."

* `trialPt`: the joint trial point `(i, k) ↦ p(−(an+b)/(D₀β^{h_i}))_k` of the input `an + b`;
* `trialPt_class`: on the class `n = Mn' + r` it is the parameter image of `n'·(aβ^{j})_j`
  plus the trial point of `r`, up to an integer vector;
* `paramFun`: the table function as a function of the parameters;
* `class_fejer_err`: at an input outside the boundary set the Fejér mean of `paramFun` at the
  parameter point differs from the table function by at most `2B|X|/(4(K+1)ρ'²)`;
* `class_visits_le`: the inputs of the class in the boundary set are counted by `visits_le`
  (nonresonance `ray_nonres`) and the parameter grid count `param_grid_le`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem sum_split_succI (g : Fin (dimP β) → ℝ) :
    ∑ j, g j = g ⟨0, dimP_pos⟩ + ∑ p : Fin (dimP β - 1), g (succI p) := by
  set F : ℕ → ℝ := fun j => if hj : j < dimP β then g ⟨j, hj⟩ else 0 with hF
  have e1 : ∑ j, g j = ∑ j : Fin (dimP β), F j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hF, j.2]
  rw [e1, sum_fin_dimP_split F]
  congr 1
  · simp [hF, dimP_pos]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have hp : (p : ℕ) + 1 < dimP β := by have := p.2; omega
    simp only [hF, hp, ↓reduceDIte]
    rfl

variable (β) in
/-- The joint trial point of the input `a n + b` at the levels `lev` and scale `D`. -/
def trialPt (D : ℕ) {T : ℕ} (lev : Fin T → ℕ) (a b : ℝ) (n : ℕ) : Fin T × Fin (dimP β) → ℝ :=
  fun x => physPoint β (-((a * n + b) / (D * β ^ lev x.1))) x.2

/-- The parameter rotation `(aβ^{j})_{1 ≤ j < d}`. -/
def thetaP (a : ℕ) : Fin (dimP β - 1) → ℝ := fun p => (a : ℝ) * β ^ ((p : ℕ) + 1)

/-- Lemma `c:ray-tori` on a residue class: the trial point of `a(Mn' + r) + b` is the parameter
image of `n'·(aβ^j)_j`, plus the trial point of `ar + b`, plus an integer vector. -/
theorem trialPt_class {D : ℕ} {T : ℕ} (lev : Fin T → ℕ) {M : ℕ}
    {V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ}
    (hV : ∀ (s : ℝ) (i : Fin T), physPoint β (-(s / (D * β ^ lev i))) =
      fun k => ∑ j : Fin (dimP β), s * β ^ (j : ℕ) / M * (V i j k : ℝ)) (hM : 0 < M)
    (a : ℕ) (b : ℝ) (n' r : ℕ) :
    trialPt β D lev a b (M * n' + r) = fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x +
      trialPt β D lev a b r x + (((a * n' : ℕ) : ℤ) * V x.1 ⟨0, dimP_pos⟩ x.2 : ℤ) := by
  funext x
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold trialPt
  rw [hV _ x.1, hV _ x.1]
  simp only
  have e : ∀ j : Fin (dimP β), ((a : ℝ) * ((M * n' + r : ℕ) : ℝ) + b) * β ^ (j : ℕ) / M *
      (V x.1 j x.2 : ℝ) = ((a : ℝ) * (r : ℝ) + b) * β ^ (j : ℕ) / M * (V x.1 j x.2 : ℝ) +
      (a : ℝ) * n' * β ^ (j : ℕ) * (V x.1 j x.2 : ℝ) := by
    intro j
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
    sum_split_succI (fun j => (a : ℝ) * n' * β ^ (j : ℕ) * (V x.1 j x.2 : ℝ))]
  unfold linY thetaP
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  have e2 : ∑ p : Fin (dimP β - 1), (a : ℝ) * n' * β ^ ((succI p : Fin (dimP β)) : ℕ) *
      (V x.1 (succI p) x.2 : ℝ) = ∑ p : Fin (dimP β - 1), (V x.1 (succI p) x.2 : ℝ) *
        ((n' : ℝ) * ((a : ℝ) * β ^ ((p : ℕ) + 1))) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [succI]
    ring
  rw [e2]
  simp
  ring

theorem e2Bad_add_int {D : ℕ} {P : Fin (dimP β) → ℝ} {ε : ℝ} {J₀ : ℕ} {t : ℝ} {T : ℕ}
    {Cs : Fin T → Finset ℝ} {ρ δ : ℝ} (Y : Fin T × Fin (dimP β) → ℝ)
    (e : Fin T × Fin (dimP β) → ℤ) :
    e2Bad D P ε J₀ t Cs ρ δ (fun x => Y x + e x) ↔ e2Bad D P ε J₀ t Cs ρ δ Y := by
  have h1 : ∀ x : Fin T × Fin (dimP β), dZ ((D : ℝ) * (Y x + e x) - P x.2) =
      dZ ((D : ℝ) * Y x - P x.2) := fun x => by
    rw [show (D : ℝ) * (Y x + e x) - P x.2 = ((D : ℝ) * Y x - P x.2) + (((D : ℤ) * e x : ℤ) : ℝ)
      by push_cast; ring, dZ_add_int]
  have h2 : ∀ i, boxTest D P ε (fun k => Y (i, k) + e (i, k)) ↔ boxTest D P ε (fun k => Y (i, k)) :=
    fun i => boxTest_add_int (fun k => Y (i, k)) (fun k => e (i, k))
  have h3 : ∀ i, chartRem β D P J₀ t (fun k => Y (i, k) + e (i, k)) =
      chartRem β D P J₀ t (fun k => Y (i, k)) :=
    fun i => chartRem_add_int D P J₀ t (fun k => Y (i, k)) (fun k => e (i, k))
  unfold e2Bad
  simp only [h1, h2, h3]

/-- The parameter image moves by at most `∑_p |V_p| ρ'` modulo one when the parameters move by
less than `ρ'` modulo one. -/
theorem dZ_linY_sub_le {T : ℕ} (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    {s s' : Fin (dimP β - 1) → ℝ} {ρ' : ℝ} (hss : ∀ p, dZ (s' p - s p) < ρ')
    (x : Fin T × Fin (dimP β)) :
    dZ (linY β V s' x - linY β V s x) ≤
      (∑ p, |(V x.1 (succI p) x.2 : ℝ)|) * ρ' := by
  unfold linY
  rw [← Finset.sum_sub_distrib]
  have e : ∑ p, ((V x.1 (succI p) x.2 : ℝ) * s' p - (V x.1 (succI p) x.2 : ℝ) * s p) =
      ∑ p, ((V x.1 (succI p) x.2 : ℤ) : ℝ) * (s' p - s p) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [e]
  refine (dZ_lin_le _ _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hss p).le (abs_nonneg _)

open Classical in
/-- Paper, Appendix E (counting the boundary set on one residue class): the parameters of the
class that put the joint trial point into the boundary set are counted by `visits_le`, with the
nonresonance `ray_nonres`, and the parameter grid count. -/
theorem class_visits_le (hβ : 1 < β) {D : ℕ} (hD : 0 < D) (P : Fin (dimP β) → ℝ) {ε : ℝ}
    (hε : ε ≤ 1 / 8) (J₀ : ℕ) (t : ℝ) {T : ℕ} (Cs : Fin T → Finset ℝ)
    (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ) (γ : Fin T × Fin (dimP β) → ℝ)
    {ρ' ρ Lsum δ : ℝ} (hρ' : 0 < ρ') (hρ : 0 < ρ)
    (hLsum : ∀ x : Fin T × Fin (dimP β), ∑ p, |(V x.1 (succI p) x.2 : ℝ)| ≤ Lsum)
    (hρρ' : Lsum * ρ' < ρ) (hDρ : (D : ℝ) * ρ ≤ 1 / 8) (hδ : 0 ≤ δ) {Kf Gf : ℕ} (hKG : Kf < Gf)
    {a : ℕ} (ha : 0 < a)
    (prow : Fin T × Fin (dimP β) → Fin (dimP β - 1))
    (hprow : ∀ x, V x.1 (succI (prow x)) x.2 ≠ 0)
    (pcol : Fin T → Fin (dimP β - 1))
    (hpcol : ∀ i, phys β (fun k => (V i (succI (pcol i)) k : ℝ)) ≠ 0) (N : ℕ) :
    (1 - (Fintype.card (Fin (dimP β - 1)) : ℝ) / (4 * (Kf + 1) * ρ' ^ 2)) *
        (((range N).filter fun n' : ℕ => e2Bad D P ε J₀ t Cs ρ δ
          (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x + γ x)).card : ℝ) ≤
      N * ((Gf : ℝ) ^ (Fintype.card (Fin (dimP β - 1)) - 1) *
        (∑ x : Fin T × Fin (dimP β),
            2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5) * (2 * (2 * (D * ρ)) * Gf + 1)) +
          ∑ i, ((Cs i).card : ℝ) * ((∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ)) *
            (2 * ((δ + β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ))) / β ^ J₀) * Gf /
              |(D : ℝ) * phys β (fun k => (V i (succI (pcol i)) k : ℝ))| + 1))) /
        (Gf : ℝ) ^ Fintype.card (Fin (dimP β - 1))) + Cres Kf (thetaP (β := β) a) := by
  classical
  set E : Set (Fin (dimP β - 1) → ℝ) :=
    {s | e2Bad D P ε J₀ t Cs ρ δ (fun x => linY β V s x + γ x)} with hE
  have hres : ∀ ι : Fin (dimP β - 1) → Fin (Kf + 1) × Fin (Kf + 1), freqF ι ≠ 0 →
      ePhase (dotR (freqF ι) (thetaP (β := β) a)) ≠ 1 := fun ι hι => ray_nonres ha _ hι
  have hv := visits_le hKG hρ' (thetaP (β := β) a) hres E 0 N
  have e1 : ((range N).filter (fun n : ℕ => (n : ℝ) • thetaP (β := β) a + 0 ∈ E)) =
      (range N).filter fun n' : ℕ => e2Bad D P ε J₀ t Cs ρ δ
        (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x + γ x) := by
    refine Finset.filter_congr fun n _ => ?_
    simp [hE]
  rw [e1] at hv
  have hsub : ((univ : Finset (Fin (dimP β - 1) → Fin Gf)).filter
      fun c => ∃ e ∈ E, Near ρ' e (gridPt Gf c)) ⊆
      (univ : Finset (Fin (dimP β - 1) → Fin Gf)).filter fun c =>
        e2Relax D P ε J₀ t Cs ρ δ (fun x => linY β V (gridPt Gf c) x + γ x) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    obtain ⟨-, e, he, hnear⟩ := hc
    have he' : e2Bad D P ε J₀ t Cs ρ δ (fun x => linY β V e x + γ x) := he
    refine ⟨Finset.mem_univ _, e2Relax_of_near hβ hD hε J₀ t Cs hDρ he' fun x => ?_⟩
    have h1 := dZ_linY_sub_le V (s := e) (s' := gridPt Gf c)
      (fun p => by rw [dZ_sub_comm]; exact hnear p) x
    have : linY β V (gridPt Gf c) x + γ x - (linY β V e x + γ x) =
        linY β V (gridPt Gf c) x - linY β V e x := by ring
    rw [this]
    calc _ ≤ _ := h1
      _ ≤ Lsum * ρ' := mul_le_mul_of_nonneg_right (hLsum x) hρ'.le
      _ < ρ := hρρ'
  have hG0 : 0 < Gf := by omega
  have hgrid := param_grid_le hβ hD P ε J₀ t Cs V γ hρ hδ hG0 prow hprow pcol hpcol
  have hx := (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hgrid
  have hQ : (0 : ℝ) < (Gf : ℝ) ^ Fintype.card (Fin (dimP β - 1)) := by positivity
  have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hQ.le) (Nat.cast_nonneg N)
  linarith

section Frame

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The table function as a function of the ray parameters, translated by `γ`. -/
def paramFun (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ)
    (L : ℕ) (P : Fin (dimP β) → ℝ) (ε : ℝ) (J₀ : ℕ) (t : ℝ) (K : ℕ) {T : ℕ}
    (lev : Fin T → ℕ) (U : Finset (S → S)) (Th : ℕ)
    (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ) (γ : Fin T × Fin (dimP β) → ℝ)
    (s : Fin (dimP β - 1) → ℝ) : ℂ :=
  tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _)) P ε J₀ t K lev U Th (fun x => linY β V s x + γ x)

theorem norm_paramFun_le (Fr : PisotFrame (lowFirst M) β) {H : ℕ} {tab : TermTable β S H}
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ lw T, ‖tab lw T‖ ≤ B) (I : Fin H → ℕ) (L : ℕ)
    (P : Fin (dimP β) → ℝ) (ε : ℝ) (J₀ : ℕ) (t : ℝ) (K : ℕ) {T : ℕ} (lev : Fin T → ℕ)
    (U : Finset (S → S)) (Th : ℕ) (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (γ : Fin T × Fin (dimP β) → ℝ) (s : Fin (dimP β - 1) → ℝ) :
    ‖paramFun Fr tab I L P ε J₀ t K lev U Th V γ s‖ ≤ B :=
  norm_tableFun_le Fr hB0 hB I L _ P ε J₀ t K lev U Th _

/-- Paper, Appendix E ("convolve with product Fejér kernels of a fixed sufficiently large
degree. The result … differs by at most `2β^{−cw}` away from these neighborhoods"): if the joint
trial point `Y` is the parameter image of `s` translated by `γ` up to an integer vector, and `Y`
keeps the margins and the digit stability of `tableFun_locally_const` at radius `ρ`, then the
Fejér mean of the parameter function at `s` differs from the table function at `Y` by at most
`2B|X|/(4(K+1)ρ'²)`, where `∑_p |V_p| ρ' < ρ`. -/
theorem class_fejer_err (hW : WeakFiniteness) (hP : IsPisot β)
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ lw T, ‖tab lw T‖ ≤ B) (I : Fin H → ℕ) (L : ℕ)
    (P : Fin (dimP β) → ℝ) {ε : ℝ} (hε : ε ≤ 1 / 4) (J₀ : ℕ) {t : ℝ} (htZ : t ∈ ZInv β) (K : ℕ)
    {T : ℕ} (lev : Fin T → ℕ) (hLm : ∀ i, L ≤ lev i - J₀) (U : Finset (S → S)) (Th : ℕ)
    (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ) (γ : Fin T × Fin (dimP β) → ℝ)
    {ρ' ρ Lsum : ℝ} (hρ' : 0 < ρ')
    (hLsum : ∀ x : Fin T × Fin (dimP β), ∑ p, |(V x.1 (succI p) x.2 : ℝ)| ≤ Lsum)
    (hρρ' : Lsum * ρ' < ρ) (hρD : (Fr.D0 (Nat.succ_pos _) : ℝ) * ρ ≤ 1 / 4)
    (s : Fin (dimP β - 1) → ℝ) (e : Fin T × Fin (dimP β) → ℤ)
    {Y : Fin T × Fin (dimP β) → ℝ} (hY : Y = fun x => linY β V s x + γ x + e x)
    (hmargin : ∀ i k, (Fr.D0 (Nat.succ_pos _) : ℝ) * ρ ≤
      |dZ ((Fr.D0 (Nat.succ_pos _) : ℝ) * Y (i, k) - P k) - ε|)
    (hstab : ∀ i, boxTest (Fr.D0 (Nat.succ_pos _)) P ε (fun k => Y (i, k)) → ∀ r' : ℝ,
      |r' - chartRem β (Fr.D0 (Nat.succ_pos _)) P J₀ t (fun k => Y (i, k))| ≤
        β ^ J₀ * ((Fr.D0 (Nat.succ_pos _) : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)) →
      (∀ l < lev i - J₀, dg β r' l =
        dg β (chartRem β (Fr.D0 (Nat.succ_pos _)) P J₀ t (fun k => Y (i, k))) l) ∧
      ∀ j, ∀ l < lev i - J₀, dg β (r' + I j / β ^ (lev i - J₀)) l =
        dg β (chartRem β (Fr.D0 (Nat.succ_pos _)) P J₀ t (fun k => Y (i, k)) +
          I j / β ^ (lev i - J₀)) l)
    {Kf Gf : ℕ} (hKG : Kf < Gf) :
    ‖fejerApprox Kf Gf (paramFun Fr tab I L P ε J₀ t K lev U Th V γ) s -
        tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _)) P ε J₀ t K lev U Th Y‖ ≤
      2 * B * ((Fintype.card (Fin (dimP β - 1)) : ℝ) / (4 * (Kf + 1) * ρ' ^ 2)) := by
  have hΦs : paramFun Fr tab I L P ε J₀ t K lev U Th V γ s =
      tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _)) P ε J₀ t K lev U Th Y := by
    rw [hY]
    exact (tableFun_add_int hW hP Fr tab I L P ε J₀ htZ K lev U Th _ e).symm
  have hloc : ∀ c : Fin (dimP β - 1) → Fin Gf, Near ρ' s (gridPt Gf c) →
      paramFun Fr tab I L P ε J₀ t K lev U Th V γ (gridPt Gf c) =
        paramFun Fr tab I L P ε J₀ t K lev U Th V γ s := by
    intro c hc
    rw [hΦs]
    have h1 : paramFun Fr tab I L P ε J₀ t K lev U Th V γ (gridPt Gf c) =
        tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _)) P ε J₀ t K lev U Th
          (fun x => linY β V (gridPt Gf c) x + γ x + e x) :=
      (tableFun_add_int hW hP Fr tab I L P ε J₀ htZ K lev U Th _ e).symm
    rw [h1]
    refine tableFun_locally_const hW hP Fr tab I L P hε J₀ htZ K lev hLm U Th hρD hmargin hstab
      fun x => ?_
    have h2 := dZ_linY_sub_le V (s := s) (s' := gridPt Gf c) (fun p => by
      rw [dZ_sub_comm]; exact hc p) x
    have : linY β V (gridPt Gf c) x + γ x + e x - Y x = linY β V (gridPt Gf c) x - linY β V s x := by
      rw [hY]; ring
    rw [this]
    calc _ ≤ _ := h2
      _ ≤ Lsum * ρ' := mul_le_mul_of_nonneg_right (hLsum x) hρ'.le
      _ < ρ := hρρ'
  have := norm_fejerApprox_sub_le hKG hρ'
    (fun z => norm_paramFun_le Fr hB0 hB I L P ε J₀ t K lev U Th V γ z) s hloc
  rwa [hΦs] at this

end Frame

end

end GelfondSarnak.Pisot
