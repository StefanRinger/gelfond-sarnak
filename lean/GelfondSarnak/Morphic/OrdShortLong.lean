import GelfondSarnak.Morphic.OrdRegimes

/-!
# Ordered lists: the cases `L = 0` and `L = ∞`

Paper, Appendix E, proof of Lemma `d:ordered-lists`.

* `OrdSeq.tendsto_short`: if all pieces have length `o(s)`, replace the letters of each piece by
  the piece mean (`norm_phaseSum_sub_mean_le`), the piece means by their common limit
  (`exists_wordMean`), discarding finitely many small indices, and apply the derivative bound
  (`norm_sum_phase_le`) to the whole interval.
* `OrdSeq.tendsto_long`: pieces of length at least `Rs` are complete words, covered by the
  hypothesis; the shorter pieces carry a vanishing proportion of the length.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

theorem phaseSum_map_one (t A : ℝ) (w : List ℂ) :
    phaseSum t A (w.map fun _ => (1 : ℂ)) = ∑ r ∈ range w.length, phase t (A + r) := by
  unfold phaseSum
  rw [List.length_map]
  refine sum_congr rfl fun r hr => ?_
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact mem_range.mp hr),
    List.getElem_map, one_mul]

theorem norm_sum_phase_le_card (t A : ℝ) (L : ℕ) : ‖∑ r ∈ range L, phase t (A + r)‖ ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_phase]

theorem norm_mean_le_one {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1) :
    ‖w.sum / (w.length : ℂ)‖ ≤ 1 := by
  by_cases hne : w = []
  · subst hne; simp
  have hl0 : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hne
  rw [norm_div, Complex.norm_natCast, div_le_one hl0]
  have hms := norm_multiset_sum_le (↑w : Multiset ℂ)
  rw [Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe] at hms
  refine hms.trans ?_
  have := List.sum_le_length_nsmul (w.map norm) 1 (fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact hw z hz)
  simpa using this

theorem sum_ite_idx_lt_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (dec : Bool) (b K I : ℕ) :
    ∑ k ∈ range K, (if ordIdx dec b K k < I then f (ordIdx dec b K k) else 0) ≤
      I * ∑ j ∈ range I, f j := by
  set M := ∑ j ∈ range I, f j with hM
  have h1 : ∑ k ∈ range K, (if ordIdx dec b K k < I then f (ordIdx dec b K k) else 0) ≤
      ∑ k ∈ range K, (if ordIdx dec b K k < I then M else 0) := by
    refine sum_le_sum fun k _ => ?_
    split_ifs with h
    · exact single_le_sum (f := f) (fun j _ => hf j) (mem_range.mpr h)
    · exact le_rfl
  refine h1.trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hM0 : 0 ≤ M := sum_nonneg fun j _ => hf j
  refine mul_le_mul_of_nonneg_right ?_ hM0
  have : ((range K).filter fun k => ordIdx dec b K k < I).card ≤ (range I).card := by
    refine card_le_card_of_injOn (ordIdx dec b K) (fun k hk => ?_) ?_
    · exact mem_range.mpr (mem_filter.mp hk).2
    · exact (ordIdx_injOn dec b K).mono (by
        intro k hk; exact (mem_filter.mp (Finset.mem_coe.mp hk)).1)
  rw [card_range] at this
  exact_mod_cast this

namespace MorphicPresentation

variable {Q : MorphicPresentation}

/-- The phases over the pieces, put together, are the phases over the whole interval. -/
theorem sum_pieces_phase (t A : ℝ) (dec : Bool) (v : List Q.Letter) (b K : ℕ) :
    ∑ k ∈ range K, ∑ r ∈ range (Q.tileW (ordIdx dec b K k) v).length,
        phase t (Q.ordStart dec v b K A k + r) =
      ∑ r ∈ range (Q.ordList dec v b K).length, phase t (A + r) := by
  have key := phaseSum_flatMap t A
    (fun k => (Q.tileW (ordIdx dec b K k) v).map fun _ => (1 : ℂ)) K
  rw [← List.map_flatMap, phaseSum_map_one] at key
  rw [ordList, key]
  refine sum_congr rfl fun k _ => ?_
  simp only [phaseSum_map_one, List.length_map, ordStart]

end MorphicPresentation

namespace OrdSeq

variable {Q : MorphicPresentation} {v : List Q.Letter} {δ : ℝ} (D : OrdSeq Q v δ)

open MorphicPresentation

/-- Paper, Appendix E, proof of Lemma `d:ordered-lists`, case `L = 0`. -/
theorem tendsto_short (hδ : 0 < δ) (hob : Q.OneBounded) {m : ℂ}
    (hm : Tendsto (fun i => (Q.tileW i v).sum / ((Q.tileW i v).length : ℂ)) atTop (𝓝 m))
    (hshort : ∀ θ : ℝ, 0 < θ → ∀ᶠ n in atTop, ∀ k < D.K n, D.len n k ≤ θ * D.s n) :
    Tendsto (fun n => ‖D.S n‖ / D.H n) atTop (𝓝 0) := by
  refine tendsto_ratio_zero (fun n => norm_nonneg _) (fun η hη => ?_)
    (D.tendsto_H.eventually_gt_atTop 0)
  set μ : ℕ → ℂ := fun i => (Q.tileW i v).sum / ((Q.tileW i v).length : ℂ) with hμ
  have hμ1 : ∀ i, ‖μ i‖ ≤ 1 := fun i => norm_mean_le_one (Q.mem_tileW_norm_le hob i v)
  have hm1 : ‖m‖ ≤ 1 := le_of_tendsto hm.norm (Eventually.of_forall hμ1)
  obtain ⟨I, hI⟩ := eventually_atTop.mp
    (hm.eventually (Metric.closedBall_mem_nhds m (show 0 < η / 5 by positivity)))
  set MI : ℝ := ∑ j ∈ range I, ((Q.tileW j v).length : ℝ) with hMI
  have hMI0 : 0 ≤ MI := sum_nonneg fun _ _ => by positivity
  filter_upwards [hshort (η * δ / 10) (by positivity),
    D.tendsto_H.eventually_ge_atTop (10 * I * MI / η),
    D.big.eventually_ge_atTop (20 / η),
    D.scale.2.2.eventually (Iic_mem_nhds (show (0 : ℝ) < η * δ / 5 by positivity)),
    D.eventually_N_pos, D.eventually_t_pos] with n hsh hHI hbig htN hN ht
  -- notation
  set t := D.t n
  set A := D.A n
  set K := D.K n
  set N : ℝ := (D.N n : ℝ) with hNdef
  set s := D.s n with hsdef
  set H := D.H n with hHdef
  have hNn : 0 < D.N n := by rw [hNdef] at hN; exact_mod_cast hN
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast hNn
  have hts : |t| * s = N := D.abs_t_mul_s ht
  have hs0 : 0 < s := by rw [hsdef, OrdSeq.s]; exact div_pos hN ht
  have hH0 : 0 ≤ H := D.H_nonneg n
  have hA0 : 0 < A := D.A_pos hδ hN
  set W : ℕ → List ℂ := fun k => Q.tileW (ordIdx D.dec (D.b n) K k) v with hW
  set Ak : ℕ → ℝ := fun k => Q.ordStart D.dec v (D.b n) K A k with hAk
  set P : ℕ → ℂ := fun k => ∑ r ∈ range (W k).length, phase t (Ak k + r) with hP
  have hadm := fun k (hk : k < K) => ordStart_admissible (D.lo n) (D.hi n) hk
  -- the decomposition
  have hS : D.S n = ∑ k ∈ range K, (phaseSum t (Ak k) (W k) - μ (ordIdx D.dec (D.b n) K k) * P k) +
      ∑ k ∈ range K, (μ (ordIdx D.dec (D.b n) K k) - m) * P k +
      m * ∑ r ∈ range (Q.ordList D.dec v (D.b n) K).length, phase t (A + r) := by
    rw [S, phaseSum_ordList, ← sum_pieces_phase, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [hP, hAk, hW]
    ring
  rw [hS]
  -- the three bounds
  have hX : ∀ k < K, ‖phaseSum t (Ak k) (W k) - μ (ordIdx D.dec (D.b n) K k) * P k‖ ≤
      2 * (η * δ / 10) / δ * D.len n k := by
    intro k hk
    obtain ⟨h1, -⟩ := hadm k hk
    have hAk0 : 0 < Ak k := lt_of_lt_of_le (by positivity) h1
    have h2 := norm_phaseSum_sub_mean_le t (Ak k) hAk0 (w := W k)
      (Q.mem_tileW_norm_le hob (ordIdx D.dec (D.b n) K k) v)
    have hl := hsh k hk
    have hl0 : 0 ≤ D.len n k := by unfold len; positivity
    refine h2.trans ?_
    have hlen : ((W k).length : ℝ) = D.len n k := rfl
    rw [hlen, div_le_iff₀ hAk0]
    have h3 : 2 * |t| * D.len n k ^ 2 ≤ 2 * |t| * D.len n k * (η * δ / 10 * s) := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    have h4 : 2 * |t| * D.len n k * (η * δ / 10 * s) = 2 * (η * δ / 10) / δ * D.len n k * (δ * N) := by
      rw [← hts]; field_simp
    have h5 : 2 * (η * δ / 10) / δ * D.len n k * (δ * N) ≤
        2 * (η * δ / 10) / δ * D.len n k * Ak k :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hY : ∀ k < K, ‖(μ (ordIdx D.dec (D.b n) K k) - m) * P k‖ ≤
      η / 5 * D.len n k + (if ordIdx D.dec (D.b n) K k < I then 2 * D.len n k else 0) := by
    intro k _
    have hP1 : ‖P k‖ ≤ D.len n k := norm_sum_phase_le_card t _ _
    have hl0 : 0 ≤ D.len n k := by unfold len; positivity
    rw [norm_mul]
    split_ifs with h
    · have : ‖μ (ordIdx D.dec (D.b n) K k) - m‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hμ1 (ordIdx D.dec (D.b n) K k)])
      have h2 : ‖μ (ordIdx D.dec (D.b n) K k) - m‖ * ‖P k‖ ≤ 2 * D.len n k :=
        mul_le_mul this hP1 (norm_nonneg _) (by norm_num)
      have : 0 ≤ η / 5 * D.len n k := by positivity
      linarith
    · push Not at h
      have h1 := hI _ h
      rw [dist_eq_norm] at h1
      rw [add_zero]
      exact mul_le_mul h1 hP1 (norm_nonneg _) (by positivity)
  have hZ : ‖m * ∑ r ∈ range (Q.ordList D.dec v (D.b n) K).length, phase t (A + r)‖ ≤
      2 * (η / 5) * H := by
    rw [norm_mul]
    have h1 := norm_sum_phase_le t A hA0 (by
      intro h0; rw [h0, abs_zero] at ht; exact lt_irrefl _ ht) (Q.ordList D.dec v (D.b n) K).length
    have hHn : ((Q.ordList D.dec v (D.b n) K).length : ℝ) = H := rfl
    rw [hHn] at h1
    have hhi : A + H ≤ N + 1 := D.hi n
    have h2 : (2 * A + H) / |t| ≤ η / 5 * H := by
      have hbig' : 20 / η ≤ H / s := hbig
      rw [div_le_div_iff₀ (by positivity) hs0] at hbig'
      rw [div_le_iff₀ ht]
      have h3 : 2 * A + H ≤ 4 * N := by linarith
      have h4 : 4 * N = 4 * (|t| * s) := by rw [hts]
      have h5 : |t| * (20 * s) ≤ |t| * (H * η) := mul_le_mul_of_nonneg_left hbig' (abs_nonneg _)
      linarith
    have h3 : H * |t| / A ≤ η / 5 * H := by
      have htN' : |t| / N ≤ η * δ / 5 := htN
      rw [div_le_iff₀ (by positivity)] at htN'
      rw [div_le_iff₀ hA0]
      have h5 : δ * N ≤ A := D.lo n
      have h6 := mul_le_mul_of_nonneg_left htN' hH0
      have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ η / 5 * H by positivity)
      linarith
    calc ‖m‖ * ‖∑ r ∈ range (Q.ordList D.dec v (D.b n) K).length, phase t (A + r)‖
        ≤ 1 * ((2 * A + H) / |t| + H * |t| / A) :=
          mul_le_mul hm1 h1 (norm_nonneg _) (by norm_num)
      _ ≤ 2 * (η / 5) * H := by linarith
  -- assembly
  have hsumX : ‖∑ k ∈ range K, (phaseSum t (Ak k) (W k) - μ (ordIdx D.dec (D.b n) K k) * P k)‖ ≤
      η / 5 * H := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun k hk => hX k (mem_range.mp hk)).trans (le_of_eq ?_)
    rw [← mul_sum, ← H_eq_len, ← hHdef]
    field_simp
    ring
  have hsumY : ‖∑ k ∈ range K, (μ (ordIdx D.dec (D.b n) K k) - m) * P k‖ ≤
      η / 5 * H + 2 * (I * MI) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun k hk => hY k (mem_range.mp hk)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← H_eq_len]
    have h1 := sum_ite_idx_lt_le (fun i => 2 * ((Q.tileW i v).length : ℝ)) (fun i => by positivity)
      D.dec (D.b n) K I
    rw [← mul_sum] at h1
    have h2 : ∑ k ∈ range K, (if ordIdx D.dec (D.b n) K k < I then 2 * D.len n k else 0) =
        ∑ k ∈ range K, (if ordIdx D.dec (D.b n) K k < I then
          2 * ((Q.tileW (ordIdx D.dec (D.b n) K k) v).length : ℝ) else 0) := rfl
    linarith
  have hHI' : 2 * (I * MI) ≤ η / 5 * H := by
    rw [div_le_iff₀ hη] at hHI
    linarith
  calc ‖∑ k ∈ range K, (phaseSum t (Ak k) (W k) - μ (ordIdx D.dec (D.b n) K k) * P k) +
        ∑ k ∈ range K, (μ (ordIdx D.dec (D.b n) K k) - m) * P k +
        m * ∑ r ∈ range (Q.ordList D.dec v (D.b n) K).length, phase t (A + r)‖
      ≤ η / 5 * H + (η / 5 * H + 2 * (I * MI)) + 2 * (η / 5) * H :=
        (norm_add₃_le).trans (add_le_add (add_le_add hsumX hsumY) hZ)
    _ ≤ η * H := by linarith

/-- Paper, Appendix E, proof of Lemma `d:ordered-lists`, case `L = ∞`. -/
theorem tendsto_long (hob : Q.OneBounded)
    (hCW : ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ n in atTop, ∀ i : ℕ,
      R * D.s n ≤ (Q.tileW i v).length →
        PhaseBound (D.t n) δ (D.N n) (η * (Q.tileW i v).length) (Q.tileW i v))
    (hlow : ∀ R η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∑ i ∈ range (D.K n), (if ((Q.tileW (D.b n + i) v).length : ℝ) < R * D.s n then
        ((Q.tileW (D.b n + i) v).length : ℝ) else 0) ≤ η * D.H n) :
    Tendsto (fun n => ‖D.S n‖ / D.H n) atTop (𝓝 0) := by
  refine tendsto_ratio_zero (fun n => norm_nonneg _) (fun η hη => ?_)
    (D.tendsto_H.eventually_gt_atTop 0)
  obtain ⟨R, hR⟩ := hCW (η / 2) (half_pos hη)
  filter_upwards [hR, hlow R (η / 2) (half_pos hη)] with n h1 h2
  set K := D.K n
  have hpiece : ∀ k < K, ‖phaseSum (D.t n) (Q.ordStart D.dec v (D.b n) K (D.A n) k)
      (Q.tileW (ordIdx D.dec (D.b n) K k) v)‖ ≤
      (if ((Q.tileW (ordIdx D.dec (D.b n) K k) v).length : ℝ) < R * D.s n then
        ((Q.tileW (ordIdx D.dec (D.b n) K k) v).length : ℝ) else 0) +
        η / 2 * ((Q.tileW (ordIdx D.dec (D.b n) K k) v).length : ℝ) := by
    intro k hk
    obtain ⟨ha1, ha2⟩ := ordStart_admissible (D.lo n) (D.hi n) hk
    have hl0 : (0 : ℝ) ≤ ((Q.tileW (ordIdx D.dec (D.b n) K k) v).length : ℝ) := by positivity
    split_ifs with h
    · have := norm_phaseSum_le (D.t n) (Q.ordStart D.dec v (D.b n) K (D.A n) k)
        (Q.mem_tileW_norm_le hob (ordIdx D.dec (D.b n) K k) v)
      nlinarith
    · push Not at h
      rw [zero_add]
      exact h1 _ h _ ha1 ha2
  have hS : ‖D.S n‖ ≤ ∑ k ∈ range K, ((if ((Q.tileW (ordIdx D.dec (D.b n) K k) v).length : ℝ) <
      R * D.s n then ((Q.tileW (ordIdx D.dec (D.b n) K k) v).length : ℝ) else 0) +
        η / 2 * ((Q.tileW (ordIdx D.dec (D.b n) K k) v).length : ℝ)) := by
    rw [S, phaseSum_ordList]
    exact (norm_sum_le _ _).trans (sum_le_sum fun k hk => hpiece k (mem_range.mp hk))
  rw [sum_add_distrib, ← mul_sum] at hS
  have e1 := sum_ordIdx (fun i => (if ((Q.tileW i v).length : ℝ) < R * D.s n then
    ((Q.tileW i v).length : ℝ) else 0)) D.dec (D.b n) K
  have e2 := sum_ordIdx (fun i => ((Q.tileW i v).length : ℝ)) D.dec (D.b n) K
  rw [e1, e2, ← H_eq] at hS
  linarith

end OrdSeq

end

end GelfondSarnak.Morphic
