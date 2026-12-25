import GelfondSarnak.Morphic.CylinderRecodingProof

/-!
# Phase sums over tiles of a morphic word

Basic notions for Proposition `d:log-factors`: the phase `x^{it}`, the phase sum
`∑_{r<|v|} v_r (A+r)^{it}` of a word `v` placed at `A`, the complete substituted words
(tiles) `U_k(a) = πσ^k(a)` with lengths `L_k(a)`, and polynomial and exponential letters
(paper: "Call a letter polynomial if `λ_a = 1`, exponential otherwise"; here a letter is
polynomial when its tile lengths are bounded by a polynomial in the level).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology

/-! ### Phase sums -/

/-- The phase `x^{it} = e^{it log x}`. -/
def phase (t x : ℝ) : ℂ := Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I)

theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The phase sum `∑_{r<|v|} v_r (A + r)^{it}`. -/
def phaseSum (t A : ℝ) (v : List ℂ) : ℂ :=
  ∑ r ∈ Finset.range v.length, v.getD r 0 * phase t (A + r)

@[simp] theorem phaseSum_nil (t A : ℝ) : phaseSum t A [] = 0 := by simp [phaseSum]

theorem phaseSum_append (t A : ℝ) (v v' : List ℂ) :
    phaseSum t A (v ++ v') = phaseSum t A v + phaseSum t (A + v.length) v' := by
  unfold phaseSum
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hr)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    congr 2
    push_cast
    ring

/-- The trivial bound. -/
theorem norm_phaseSum_le (t A : ℝ) {v : List ℂ} (hv : ∀ z ∈ v, ‖z‖ ≤ 1) :
    ‖phaseSum t A v‖ ≤ v.length := by
  unfold phaseSum
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ Finset.range v.length, ‖v.getD r 0 * phase t (A + r)‖
      ≤ ∑ r ∈ Finset.range v.length, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [norm_mul, norm_phase, mul_one, List.getD_eq_getElem _ _ (Finset.mem_range.mp hr)]
        exact hv _ (List.getElem_mem _)
    _ = v.length := by simp

/-! ### Admissible phase bounds -/

/-- The scale data of `d:log-factors`: `N → ∞`, `|t| → ∞` and `s/N = 1/|t|`, `s = N/|t| → ∞`,
written as `|t|/N → 0`. -/
def ScaleSeq (N : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  Tendsto N atTop atTop ∧ Tendsto (fun j => |t j|) atTop atTop ∧
    Tendsto (fun j => |t j| / N j) atTop (𝓝 0)

/-- Every admissible placement of `w` (start `A ≥ δN`, end `A + |w| ≤ N + 1`) has phase sum
of norm at most `B`. -/
def PhaseBound (t δ N B : ℝ) (w : List ℂ) : Prop :=
  ∀ A : ℝ, δ * N ≤ A → A + w.length ≤ N + 1 → ‖phaseSum t A w‖ ≤ B

section PhaseBound

variable {t δ N : ℝ}

theorem PhaseBound.mono {B B' : ℝ} {w : List ℂ} (h : PhaseBound t δ N B w) (hB : B ≤ B') :
    PhaseBound t δ N B' w := fun A h1 h2 => (h A h1 h2).trans hB

theorem PhaseBound.append {B B' : ℝ} {v w : List ℂ} (hv : PhaseBound t δ N B v)
    (hw : PhaseBound t δ N B' w) : PhaseBound t δ N (B + B') (v ++ w) := by
  intro A h1 h2
  rw [List.length_append, Nat.cast_add] at h2
  rw [phaseSum_append]
  have hv0 : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  exact (norm_add_le _ _).trans (add_le_add (hv A h1 (by linarith)) (hw _ (by linarith)
    (by linarith)))

theorem phaseBound_nil : PhaseBound t δ N 0 [] := fun A _ _ => by simp

/-- The trivial bound by the length. -/
theorem phaseBound_of_length_le {B : ℝ} {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1)
    (hB : (w.length : ℝ) ≤ B) : PhaseBound t δ N B w :=
  fun A _ _ => (norm_phaseSum_le t A hw).trans hB

/-- A bound for long words and the trivial bound for short ones. -/
theorem phaseBound_of_large {ε η : ℝ} {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1) (hδ : 0 ≤ δ)
    (hN : 0 ≤ N) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ε * N ≤ w.length → PhaseBound t δ N (η * w.length) w) :
    PhaseBound t δ N (ε * N + η * (N + 1)) w := by
  intro A h1 h2
  have hA : 0 ≤ A := le_trans (mul_nonneg hδ hN) h1
  by_cases hl : ε * N ≤ w.length
  · refine (h hl A h1 h2).trans ?_
    have : η * w.length ≤ η * (N + 1) := mul_le_mul_of_nonneg_left (by linarith) hη
    nlinarith [mul_nonneg hε hN]
  · push Not at hl
    refine (norm_phaseSum_le t A hw).trans ?_
    nlinarith [mul_nonneg hη (show (0 : ℝ) ≤ N + 1 by linarith)]

/-- Prefixes of a concatenation. -/
theorem phaseBound_take_flatten {B : ℝ} (_hB : 0 ≤ B) (ls : List (List ℂ))
    (h : ∀ x ∈ ls, ∀ n, PhaseBound t δ N B (x.take n)) (n : ℕ) :
    PhaseBound t δ N (ls.length * B) (ls.flatten.take n) := by
  induction ls generalizing n with
  | nil => simpa using (phaseBound_nil : PhaseBound t δ N 0 [])
  | cons x ls ih =>
    rw [List.flatten_cons, List.take_append, List.length_cons]
    refine ((h x List.mem_cons_self n).append
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (n - x.length))).mono (le_of_eq ?_)
    push_cast; ring

/-- Suffixes of a concatenation. -/
theorem phaseBound_drop_flatten {B : ℝ} (_hB : 0 ≤ B) (ls : List (List ℂ))
    (h : ∀ x ∈ ls, ∀ p, PhaseBound t δ N B (x.drop p)) (p : ℕ) :
    PhaseBound t δ N (ls.length * B) (ls.flatten.drop p) := by
  induction ls generalizing p with
  | nil => simpa using (phaseBound_nil : PhaseBound t δ N 0 [])
  | cons x ls ih =>
    rw [List.flatten_cons, List.drop_append, List.length_cons]
    refine ((h x List.mem_cons_self p).append
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (p - x.length))).mono (le_of_eq ?_)
    push_cast; ring

/-- Factors of a concatenation: a factor of one piece, or a suffix of a piece followed by a
prefix of the remaining concatenation. -/
theorem phaseBound_factor_flatten {Bf Bs Bp : ℝ} (hBf : 0 ≤ Bf) (hBs : 0 ≤ Bs) (hBp : 0 ≤ Bp)
    (ls : List (List ℂ))
    (hf : ∀ x ∈ ls, ∀ p n, PhaseBound t δ N Bf ((x.drop p).take n))
    (hs : ∀ x ∈ ls, ∀ p, PhaseBound t δ N Bs (x.drop p))
    (hp : ∀ x ∈ ls, ∀ n, PhaseBound t δ N Bp (x.take n)) (p n : ℕ) :
    PhaseBound t δ N (max Bf (Bs + ls.length * Bp)) ((ls.flatten.drop p).take n) := by
  induction ls generalizing p n with
  | nil => simpa using (phaseBound_nil : PhaseBound t δ N 0 []).mono (le_max_left _ _ |>.trans' hBf)
  | cons x ls ih =>
    have hf' : ∀ y ∈ ls, ∀ p n, PhaseBound t δ N Bf ((y.drop p).take n) :=
      fun y hy => hf y (List.mem_cons_of_mem _ hy)
    have hs' : ∀ y ∈ ls, ∀ p, PhaseBound t δ N Bs (y.drop p) :=
      fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hp' : ∀ y ∈ ls, ∀ n, PhaseBound t δ N Bp (y.take n) :=
      fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hmono : max Bf (Bs + ls.length * Bp) ≤ max Bf (Bs + (x :: ls).length * Bp) := by
      refine max_le_max le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hBp))
      simp
    rw [List.flatten_cons, List.drop_append, List.take_append]
    by_cases hpx : x.length ≤ p
    · rw [List.drop_eq_nil_of_le hpx]
      simpa using (ih hf' hs' hp' (p - x.length) n).mono hmono
    · push Not at hpx
      have hlen : (x.drop p).length = x.length - p := List.length_drop
      by_cases hn : n ≤ x.length - p
      · rw [hlen, Nat.sub_eq_zero_of_le hn, List.take_zero, List.append_nil]
        exact (hf x List.mem_cons_self p n).mono (le_max_left _ _)
      · push Not at hn
        rw [List.take_of_length_le (by rw [hlen]; omega), Nat.sub_eq_zero_of_le hpx.le,
          List.drop_zero]
        refine ((hs x List.mem_cons_self p).append
          (phaseBound_take_flatten hBp ls hp' _)).mono ?_
        refine le_trans ?_ (le_max_right _ _)
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hBp)
        simp

end PhaseBound

/-! ### Tiles -/

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-- The tile length `L_k(a) = |U_k(a)|` as a natural number. -/
def tileLength (k : ℕ) (a : P.Letter) : ℕ := (P.tile k a).length

theorem letterIter_succ (k : ℕ) (a : P.Letter) :
    P.letterIter (k + 1) a = (P.subst a).flatMap (P.letterIter k) := by
  show (substWord P.subst)^[k + 1] [a] = _
  rw [iterate_substWord_add_single]
  simp only [Function.iterate_one, substWord, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rfl

theorem tileLength_succ (k : ℕ) (a : P.Letter) :
    P.tileLength (k + 1) a = ((P.subst a).map (P.tileLength k)).sum := by
  rw [tileLength, tile_succ, List.length_flatMap]
  rfl

/-- Output letters have modulus at most one. -/
def OneBounded : Prop := ∀ a, ∀ z ∈ P.out a, ‖z‖ ≤ 1

theorem mem_tile_norm_le (h : P.OneBounded) (k : ℕ) (a : P.Letter) :
    ∀ z ∈ P.tile k a, ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hz
  exact h c z hc

/-- A letter is polynomial when its tile lengths grow at most polynomially. -/
def IsPolyLetter (a : P.Letter) : Prop :=
  ∃ C : ℝ, ∃ d : ℕ, ∀ k, (P.tileLength k a : ℝ) ≤ C * ((k : ℝ) + 1) ^ d

variable {P}

theorem tileLength_le_of_mem {k : ℕ} {a c : P.Letter} (hc : c ∈ P.subst a) :
    P.tileLength k c ≤ P.tileLength (k + 1) a := by
  rw [tileLength_succ]
  exact List.le_sum_of_mem (M := ℕ) (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- A polynomial letter has only polynomial children. -/
theorem IsPolyLetter.of_mem {a c : P.Letter} (ha : P.IsPolyLetter a) (hc : c ∈ P.subst a) :
    P.IsPolyLetter c := by
  obtain ⟨C, d, hC⟩ := ha
  refine ⟨C * 2 ^ d, d, fun k => ?_⟩
  have h1 : (P.tileLength k c : ℝ) ≤ P.tileLength (k + 1) a := by exact_mod_cast tileLength_le_of_mem hc
  have hC0 : 0 ≤ C := by
    have := hC 0
    have h0 : (0 : ℝ) ≤ P.tileLength 0 a := Nat.cast_nonneg _
    simp at this
    linarith
  calc (P.tileLength k c : ℝ) ≤ C * (((k + 1 : ℕ) : ℝ) + 1) ^ d := h1.trans (hC (k + 1))
    _ ≤ C * (2 * ((k : ℝ) + 1)) ^ d := by
        gcongr
        push_cast
        linarith
    _ = C * 2 ^ d * ((k : ℝ) + 1) ^ d := by rw [mul_pow]; ring

/-- A letter all of whose children are polynomial is polynomial. -/
theorem isPolyLetter_of_children {a : P.Letter} (h : ∀ c ∈ P.subst a, P.IsPolyLetter c) :
    P.IsPolyLetter a := by
  classical
  choose C d hC using h
  set D : ℕ := ((P.subst a).attach.map fun c => d c.1 c.2).sum with hD
  set K : ℝ := ((P.subst a).attach.map fun c => |C c.1 c.2|).sum with hK
  refine ⟨K + P.tileLength 0 a, D, fun k => ?_⟩
  have hK0 : 0 ≤ K := List.sum_nonneg fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rcases k with _ | k
  · simp [hK0]
  · rw [tileLength_succ]
    have hsum : (((P.subst a).map (P.tileLength k)).sum : ℝ) ≤ K * ((k : ℝ) + 1) ^ D := by
      rw [show ((P.subst a).map (P.tileLength k)) = (P.subst a).attach.map
        (fun c => P.tileLength k c.1) by rw [List.map_attach_eq_pmap]; simp]
      push_cast
      rw [hK, ← List.sum_map_mul_right, List.map_map]
      refine List.sum_le_sum fun ⟨c, hc⟩ _ => ?_
      simp only [Function.comp_apply]
      have hdc : d c hc ≤ D := by
        rw [hD]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩)
      calc (P.tileLength k c : ℝ) ≤ C c hc * ((k : ℝ) + 1) ^ d c hc := hC c hc k
        _ ≤ |C c hc| * ((k : ℝ) + 1) ^ D := by
            gcongr
            all_goals first
              | exact le_abs_self _
              | linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
              | exact hdc
    push_cast at hsum ⊢
    have hpow : ((k : ℝ) + 1) ^ D ≤ ((k : ℝ) + 1 + 1) ^ D := by
      gcongr; linarith
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 + 1 by positivity) D,
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ (P.tileLength 0 a : ℝ))]

/-- An exponential letter has an exponential child. -/
theorem exists_exp_child {a : P.Letter} (ha : ¬ P.IsPolyLetter a) :
    ∃ c ∈ P.subst a, ¬ P.IsPolyLetter c := by
  by_contra h
  push Not at h
  exact ha (isPolyLetter_of_children h)

/-- Polynomial letters have only polynomial descendants. -/
theorem IsPolyLetter.of_mem_letterIter {a c : P.Letter} (ha : P.IsPolyLetter a) {k : ℕ}
    (hc : c ∈ P.letterIter k a) : P.IsPolyLetter c := by
  induction k generalizing c with
  | zero =>
    have : c = a := by simpa [letterIter] using hc
    exact this ▸ ha
  | succ k ih =>
    rw [letterIter_succ', List.mem_flatMap] at hc
    obtain ⟨x, hx, hcx⟩ := hc
    exact (ih hx).of_mem hcx

variable (P)

/-! ### Complete words and ordered lists -/

/-- The complete word `U_k(v) = πσ^k(v)` of a source word `v`. -/
def tileW (k : ℕ) (v : List P.Letter) : List ℂ := v.flatMap (P.tile k)

/-- The increasing ordered list `U_b(v) U_{b+1}(v) ⋯ U_{b+m-1}(v)`. -/
def incList (v : List P.Letter) (b m : ℕ) : List ℂ :=
  (List.range m).flatMap fun i => P.tileW (b + i) v

/-- The decreasing ordered list `U_{b+m-1}(v) ⋯ U_{b+1}(v) U_b(v)`. -/
def decList (v : List P.Letter) (b m : ℕ) : List ℂ :=
  (List.range m).reverse.flatMap fun i => P.tileW (b + i) v

@[simp] theorem incList_zero (v : List P.Letter) (b : ℕ) : P.incList v b 0 = [] := rfl

@[simp] theorem decList_zero (v : List P.Letter) (b : ℕ) : P.decList v b 0 = [] := rfl

theorem decList_succ (v : List P.Letter) (b m : ℕ) :
    P.decList v b (m + 1) = P.tileW (b + m) v ++ P.decList v b m := by
  simp [decList, List.range_succ]

theorem incList_succ (v : List P.Letter) (b m : ℕ) :
    P.incList v b (m + 1) = P.tileW b v ++ P.incList v (b + 1) m := by
  rw [incList, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.add_zero, Nat.succ_eq_add_one, incList]
  congr 1
  refine List.flatMap_congr fun i _ => ?_
  rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem incList_succ' (v : List P.Letter) (b m : ℕ) :
    P.incList v b (m + 1) = P.incList v b m ++ P.tileW (b + m) v := by
  simp [incList, List.range_succ]

theorem mem_tileW_norm_le (h : P.OneBounded) (k : ℕ) (v : List P.Letter) :
    ∀ z ∈ P.tileW k v, ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hz
  exact P.mem_tile_norm_le h k c z hc

theorem mem_incList_norm_le (h : P.OneBounded) (v : List P.Letter) (b m : ℕ) :
    ∀ z ∈ P.incList v b m, ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hz
  exact P.mem_tileW_norm_le h _ v z hi

theorem mem_decList_norm_le (h : P.OneBounded) (v : List P.Letter) (b m : ℕ) :
    ∀ z ∈ P.decList v b m, ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hz
  exact P.mem_tileW_norm_le h _ v z hi

end MorphicPresentation

end
end GelfondSarnak.Morphic
