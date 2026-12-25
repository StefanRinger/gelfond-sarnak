import GelfondSarnak.LocalLaws.RankPlltModel

/-!
# Inner segments of the word model and their moments

Paper, Section `cllt:pisot-inner`, "The inner model is a segment of the cap chain of length
`L + O(w)`, with its actual initial row. Lemma `a:markov-moments`, including the change of centre
by `O(w)`, gives `E|Y₂|^{2r} ≤ 4(CL)^r r!`".

* `MarkovGraph.sum_chain_drop`, `MarkovGraph.sum_chain_take`: the Markov property of path sums
  (the first `a` edges are summed into the row `(P^a)_{i·}`; edges after the segment sum to one);
* `innerModelSum β h w x = ∑_{w ≤ i < h − w} e_i(x)`, the inner digit sum of the model;
* `model_inner_moments`: `E|Y₂(U)|^{2r} ≤ 4(CL)^r r!` for `Y₂ = ∑_{i∈𝓘} e_i(U) − μ_+L`,
  uniformly in `h, w, r` and `L` with `L ≤ h ≤ L + 1`, `2w < h` and `4μ_+²(2w+1)² ≤ L`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration MeasureTheory

namespace MarkovGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MarkovGraph V E)

theorem chainWeight_cons (i : V) (e : E) (l : List E) :
    G.chainWeight i (e :: l) = if G.src e = i then G.prob e * G.chainWeight (G.tgt e) l else 0 :=
  rfl

/-- Summing out the first `a` edges of a path: `∑_w p_i(w)F(w_{>a}) = ∑_j (P^a)_{ij} E_j F`. -/
theorem sum_chain_drop (b : ℕ) : ∀ (a : ℕ) (i : V) (F : List E → ℂ),
    ∑ w : Fin (b + a) → E, (G.chainWeight i (List.ofFn w) : ℂ) * F ((List.ofFn w).drop a) =
      ∑ j, (((G.mat ^ a) i j : ℝ) : ℂ) *
        ∑ v : Fin b → E, (G.chainWeight j (List.ofFn v) : ℂ) * F (List.ofFn v) := by
  intro a
  induction a with
  | zero =>
    intro i F
    simp only [pow_zero, List.drop_zero, Nat.add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  | succ a ih =>
    intro i F
    set S : V → ℂ := fun j =>
      ∑ v : Fin b → E, (G.chainWeight j (List.ofFn v) : ℂ) * F (List.ofFn v) with hS
    rw [show b + (a + 1) = (b + a) + 1 from rfl,
      sum_fin_succ (b + a) (fun l => (G.chainWeight i l : ℂ) * F (l.drop (a + 1)))]
    have h1 : ∀ e : E, ∑ w : Fin (b + a) → E,
        (G.chainWeight i (e :: List.ofFn w) : ℂ) * F ((e :: List.ofFn w).drop (a + 1)) =
        if G.src e = i then (G.prob e : ℂ) * ∑ j, (((G.mat ^ a) (G.tgt e) j : ℝ) : ℂ) * S j
        else 0 := by
      intro e
      rw [← ih (G.tgt e) F]
      simp only [chainWeight_cons, List.drop_succ_cons]
      split_ifs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        push_cast
        ring
      · simp
    rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.sum_filter]
    have h2 : ∀ e : E, (G.prob e : ℂ) * ∑ j, (((G.mat ^ a) (G.tgt e) j : ℝ) : ℂ) * S j =
        ∑ j, ((G.prob e : ℂ) * (((G.mat ^ a) (G.tgt e) j : ℝ) : ℂ)) * S j := by
      intro e
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [pow_succ', Matrix.mul_apply]
    push_cast
    rw [← G.sum_edges_fiber' i (fun e k => (G.prob e : ℂ) * (((G.mat ^ a) k j : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold mat
    push_cast
    rw [Finset.sum_mul]

/-- Edges after a segment sum to one: `∑_w p_j(w)F(w_{≤b}) = E_j F` over paths of length
`c + b`. -/
theorem sum_chain_take (c : ℕ) : ∀ (b : ℕ) (j : V) (F : List E → ℂ),
    ∑ w : Fin (c + b) → E, (G.chainWeight j (List.ofFn w) : ℂ) * F ((List.ofFn w).take b) =
      ∑ v : Fin b → E, (G.chainWeight j (List.ofFn v) : ℂ) * F (List.ofFn v) := by
  intro b
  induction b with
  | zero =>
    intro j F
    have hR : ∑ v : Fin 0 → E, (G.chainWeight j (List.ofFn v) : ℂ) * F (List.ofFn v) = F [] := by
      rw [Fintype.sum_unique]
      simp [chainWeight]
    rw [hR]
    simp only [List.take_zero, Nat.add_zero]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, G.sum_chainWeight c j]
    simp
  | succ b ih =>
    intro j F
    rw [show c + (b + 1) = (c + b) + 1 from rfl,
      sum_fin_succ (c + b) (fun l => (G.chainWeight j l : ℂ) * F (l.take (b + 1))),
      sum_fin_succ b (fun l => (G.chainWeight j l : ℂ) * F l)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [chainWeight_cons, List.take_succ_cons]
    split_ifs
    · have := ih (G.tgt e) (fun l => F (e :: l))
      rw [show (∑ w : Fin (c + b) → E, ((G.prob e * G.chainWeight (G.tgt e) (List.ofFn w) : ℝ) : ℂ)
          * F (e :: (List.ofFn w).take b)) = (G.prob e : ℂ) * ∑ w : Fin (c + b) → E,
          (G.chainWeight (G.tgt e) (List.ofFn w) : ℂ) * F (e :: (List.ofFn w).take b) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_; push_cast; ring, this,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      push_cast
      ring
    · simp

end MarkovGraph

section Seg

variable {β : ℝ} (hP : IsPisot β)

theorem capLabels_drop (l : List (CapE hP)) (a : ℕ) :
    (capLabels hP l).drop a = capLabels hP (l.drop a) := by
  unfold capLabels; rw [List.map_drop]

theorem capLabels_take (l : List (CapE hP)) (b : ℕ) :
    (capLabels hP l).take b = capLabels hP (l.take b) := by
  unfold capLabels; rw [List.map_take]

/-- The Markov property of the cap chain for a function of the middle segment
`(positions a, …, a + b − 1)` of a path of length `(c + b) + a`. -/
theorem capPathSum_segment (a b c : ℕ) (c₀ : CapV hP) (F : List ℕ → ℂ) :
    capPathSum hP ((c + b) + a) c₀ (fun l => F ((l.drop a).take b)) =
      ∑ j, ((((capGraph hP).mat ^ a) c₀ j : ℝ) : ℂ) * capPathSum hP b j F := by
  unfold capPathSum
  have := (capGraph hP).sum_chain_drop (c + b) a c₀
    (fun l => F ((capLabels hP l).take b))
  simp only [capLabels_drop] at this ⊢
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := (capGraph hP).sum_chain_take c b j (fun l => F (capLabels hP l))
  simp only [capLabels_take] at this ⊢
  exact this

/-- The real path sum `∑_w p_c(w) F(labels w)`. -/
def capPathSumR (n : ℕ) (c : CapV hP) (F : List ℕ → ℝ) : ℝ :=
  ∑ w : Fin n → CapE hP, (capGraph hP).chainWeight c (List.ofFn w) * F (capLabels hP (List.ofFn w))

theorem capPathSum_ofReal (n : ℕ) (c : CapV hP) (F : List ℕ → ℝ) :
    capPathSum hP n c (fun l => (F l : ℂ)) = (capPathSumR hP n c F : ℂ) := by
  unfold capPathSum capPathSumR
  push_cast
  rfl

/-- `model_cylinder` for real functions. -/
theorem model_cylinder_real (h : ℕ) (F : List ℕ → ℝ) :
    IntegrableOn (fun x => F (lowerDigits β x h)) (Set.Ico 0 (β ^ h)) ∧
      (β ^ h)⁻¹ * ∫ x in Set.Ico 0 (β ^ h), F (lowerDigits β x h) =
        capPathSumR hP h (capOne hP) F := by
  obtain ⟨hI, hJ⟩ := model_cylinder hP h (fun l => (F l : ℂ))
  refine ⟨by simpa using hI.re, ?_⟩
  rw [capPathSum_ofReal, integral_complex_ofReal] at hJ
  exact_mod_cast hJ

/-- The real Markov property of a middle segment, as a path expectation from the row
`(P^a)_{c₀·}`. -/
theorem capPathSumR_segment (a b c : ℕ) (c₀ : CapV hP) (F : List ℕ → ℝ) :
    capPathSumR hP ((c + b) + a) c₀ (fun l => F ((l.drop a).take b)) =
      (capGraph hP).pathExpect (fun j => ((capGraph hP).mat ^ a) c₀ j) b
        (fun l => F (capLabels hP l)) := by
  have := capPathSum_segment hP a b c c₀ (fun l => (F l : ℂ))
  rw [capPathSum_ofReal] at this
  simp_rw [capPathSum_ofReal] at this
  unfold MarkovGraph.pathExpect
  exact_mod_cast this

theorem list_sum_map_range (f : ℕ → ℝ) (b : ℕ) :
    ((List.range b).map f).sum = ∑ j ∈ Finset.range b, f j := by
  induction b with
  | zero => simp
  | succ b ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The inner digit sum `∑_{w ≤ i < h − w} e_i(x)` of the model input. -/
def innerModelSum (β : ℝ) (h w : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico w (h - w), (digitAt β x i : ℝ)

theorem innerModelSum_eq_segment (h w : ℕ) (hw : 2 * w ≤ h) (x : ℝ) :
    innerModelSum β h w x =
      ((((lowerDigits β x h).drop w).take (h - 2 * w)).map (fun d : ℕ => (d : ℝ))).sum := by
  unfold innerModelSum lowerDigits
  rw [← List.map_drop, ← List.map_take, List.map_map, List.range_eq_range', List.drop_range',
    List.take_range'_of_length_ge (by omega), List.range'_eq_map_range, List.map_map,
    list_sum_map_range, Finset.sum_Ico_eq_sum_range]
  rw [show h - w - w = h - 2 * w by omega]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  simp only [Function.comp_apply]
  congr 2
  omega

theorem capLabels_sum (l : List (CapE hP)) (μ : ℝ) :
    ((capLabels hP l).map (fun d : ℕ => (d : ℝ))).sum =
      markovCentredSum (capReward hP) μ l + μ * l.length := by
  induction l with
  | nil => simp [capLabels, markovCentredSum]
  | cons e l ih =>
    simp only [capLabels, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    simp only [markovCentredSum, List.map_cons, List.sum_cons, capReward]
    push_cast
    ring

include hP in
/-- Paper, Section `cllt:pisot-inner` ("Lemma a:markov-moments, including the change of centre
by `O(w)`, gives `E|Y₂|^{2r} ≤ 4(CL)^r r!`"): the even moments of the centred inner model sum
`Y₂(U) = ∑_{w ≤ i < h−w} e_i(U) − μ_+L`, uniformly in `h, w, r, L` with `L ≤ h ≤ L + 1`,
`2w < h` and `4μ_+²(2w+1)² ≤ L` (the paper's `w = o(√L)`). -/
theorem model_inner_moments {μ σsq : ℝ} (hc : PlltCapConstants β μ σsq) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (h w r : ℕ) (L : ℝ), 1 ≤ r → 2 * w < h → 1 ≤ L → (h : ℝ) ≤ L + 1 →
      L ≤ h → 4 * μ ^ 2 * (2 * w + 1) ^ 2 ≤ L →
      IntegrableOn (fun x => |innerModelSum β h w x - μ * L| ^ (2 * r)) (Set.Ico 0 (β ^ h)) ∧
        (β ^ h)⁻¹ * ∫ x in Set.Ico 0 (β ^ h), |innerModelSum β h w x - μ * L| ^ (2 * r) ≤
          4 * (C * L) ^ r * (r.factorial : ℝ) := by
  obtain ⟨π, hh, hd⟩ := (pllt_capConstants_iff hP μ σsq).1 hc
  obtain ⟨⟨C, ρ, δ, K, hC, -, -, -, -, F, -, hall⟩, -⟩ :=
    (markovMoments_of_nonempty _ _ (capGraph hP) (capGraph_primitive hP) (capReward hP)).2
      π hh μ σsq hd
  refine ⟨8 * C + 1, by linarith, ?_⟩
  intro h w r L hr hwh hL hhL hLh hwL
  set m := h - 2 * w with hm
  have hm1 : 1 ≤ m := by omega
  set ν : CapV hP → ℝ := fun j => ((capGraph hP).mat ^ w) (capOne hP) j with hν
  have hst := (capGraph hP).isStochMat_mat.pow w
  have hν0 : ∀ j, 0 ≤ ν j := fun j => hst.1 _ _
  have hν1 : ∑ j, ν j = 1 := hst.2 _
  have heven := ((hall ν hν0 hν1).1 m r hm1 hr)
  set Fl' : List ℕ → ℝ := fun l => |(l.map (fun d : ℕ => (d : ℝ))).sum - μ * L| ^ (2 * r)
    with hFl'
  set Fl : List ℕ → ℝ := fun l => Fl' ((l.drop w).take m) with hFl
  have hfun : (fun x => |innerModelSum β h w x - μ * L| ^ (2 * r)) =
      fun x => Fl (lowerDigits β x h) := by
    funext x
    rw [innerModelSum_eq_segment h w (by omega) x]
  obtain ⟨hI, hJ⟩ := model_cylinder_real hP h Fl
  rw [hfun]
  refine ⟨hI, ?_⟩
  rw [hJ]
  have hseg : capPathSumR hP h (capOne hP) Fl =
      (capGraph hP).pathExpect ν m (fun l => Fl' (capLabels hP l)) := by
    have := capPathSumR_segment hP w m w (capOne hP) Fl'
    rw [show (w + m) + w = h by omega] at this
    exact this
  rw [hseg]
  -- the pointwise bound
  set s : ℕ → ℝ := fun n => μ * ((n : ℝ) - L) with hs
  have hpt : ∀ l : List (CapE hP), Fl' (capLabels hP l) ≤
      2 ^ (2 * r - 1) * (|markovCentredSum (capReward hP) μ l| ^ (2 * r) +
        |s l.length| ^ (2 * r)) := by
    intro l
    simp only [hFl']
    rw [capLabels_sum hP l μ]
    have e : markovCentredSum (capReward hP) μ l + μ * l.length - μ * L =
        markovCentredSum (capReward hP) μ l + s l.length := by simp only [hs]; ring
    rw [e]
    calc |markovCentredSum (capReward hP) μ l + s l.length| ^ (2 * r)
        ≤ (|markovCentredSum (capReward hP) μ l| + |s l.length|) ^ (2 * r) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _
      _ ≤ _ := add_pow_le (abs_nonneg _) (abs_nonneg _) _
  have hle := (capGraph hP).pathExpect_mono hν0 m hpt
  rw [MarkovGraph.pathExpect_const_mul, MarkovGraph.pathExpect_add] at hle
  have hconst : (capGraph hP).pathExpect ν m (fun l => |s l.length| ^ (2 * r)) =
      |s m| ^ (2 * r) := by
    rw [← (capGraph hP).pathExpect_const hν1 m (|s m| ^ (2 * r))]
    unfold MarkovGraph.pathExpect
    simp only [List.length_ofFn]
  rw [hconst] at hle
  refine hle.trans ?_
  -- numerics
  have hL0 : 0 < L := by linarith
  have hmL : (m : ℝ) ≤ 2 * L := by
    have : (m : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h (2 * w)
    linarith
  have hsm : |s m| ^ (2 * r) ≤ (L / 4) ^ r := by
    rw [pow_mul, sq_abs]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ r
    simp only [hs]
    have hmw : (m : ℝ) = h - 2 * w := by
      rw [hm, Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : |(m : ℝ) - L| ≤ 2 * w + 1 := by
      rw [abs_le, hmw]; constructor <;> linarith
    have h2 : ((m : ℝ) - L) ^ 2 ≤ (2 * w + 1) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg μ]
  have hCm : (C * m) ^ r ≤ (2 * C * L) ^ r :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) r
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
  have h2r : (2 : ℝ) ^ (2 * r - 1) * 2 = 4 ^ r := by
    rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega, pow_mul]; norm_num
  have hA : (2 : ℝ) ^ (2 * r - 1) * (4 * (C * m) ^ r * r.factorial) ≤
      2 * ((8 * C + 1) * L) ^ r * r.factorial := by
    have : (2 : ℝ) ^ (2 * r - 1) * (4 * (2 * C * L) ^ r) = 2 * (8 * C * L) ^ r := by
      have e : (8 * C * L) = 4 * (2 * C * L) := by ring
      rw [e, mul_pow (4 : ℝ) (2 * C * L) r]
      linear_combination (2 * (2 * C * L) ^ r) * h2r
    have hp : (8 * C * L) ^ r ≤ ((8 * C + 1) * L) ^ r :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) r
    have h2p : (0 : ℝ) ≤ 2 ^ (2 * r - 1) := by positivity
    calc (2 : ℝ) ^ (2 * r - 1) * (4 * (C * m) ^ r * r.factorial)
        ≤ (2 : ℝ) ^ (2 * r - 1) * (4 * (2 * C * L) ^ r * r.factorial) := by
          gcongr
      _ = 2 * (8 * C * L) ^ r * r.factorial := by rw [← this]; ring
      _ ≤ 2 * ((8 * C + 1) * L) ^ r * r.factorial := by gcongr
  have hB : (2 : ℝ) ^ (2 * r - 1) * (L / 4) ^ r ≤ ((8 * C + 1) * L) ^ r * r.factorial := by
    have : (2 : ℝ) ^ (2 * r - 1) * (L / 4) ^ r = L ^ r / 2 := by
      have h2' : (2 : ℝ) ^ (2 * r - 1) = 4 ^ r / 2 := by
        rw [eq_div_iff (by norm_num)]; exact h2r
      rw [h2', div_mul_eq_mul_div, ← mul_pow, show 4 * (L / 4) = L by ring]
    rw [this]
    have hp : L ^ r ≤ ((8 * C + 1) * L) ^ r :=
      pow_le_pow_left₀ hL0.le (by nlinarith) r
    have hpos : 0 ≤ ((8 * C + 1) * L) ^ r := by positivity
    nlinarith
  have hpos : 0 ≤ ((8 * C + 1) * L) ^ r * r.factorial := by positivity
  calc 2 ^ (2 * r - 1) * ((capGraph hP).pathExpect ν m
          (fun l => |markovCentredSum (capReward hP) μ l| ^ (2 * r)) + |s m| ^ (2 * r))
      ≤ 2 ^ (2 * r - 1) * (4 * (C * m) ^ r * r.factorial + (L / 4) ^ r) := by
        gcongr
    _ = 2 ^ (2 * r - 1) * (4 * (C * m) ^ r * r.factorial) + 2 ^ (2 * r - 1) * (L / 4) ^ r := by
        ring
    _ ≤ 2 * ((8 * C + 1) * L) ^ r * r.factorial + ((8 * C + 1) * L) ^ r * r.factorial :=
        add_le_add hA hB
    _ ≤ 4 * ((8 * C + 1) * L) ^ r * r.factorial := by nlinarith

end Seg

end GelfondSarnak.LocalLaws
