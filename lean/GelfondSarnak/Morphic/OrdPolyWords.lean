import GelfondSarnak.Morphic.OrdFourier

/-!
# Polynomial words: growth, means and consecutive Fourier sums

Paper, Appendix E, subsection "Growth types and limiting profiles of complete words", for
polynomial words: lengths `L_i(v) ∼ c i^d` (`exists_wordType`), means
`S_i(v)/L_i(v) → m_v` (`exists_wordMean`), and consecutive normalized Fourier sums close
(`fourierCS_tile`, `fourierCS_tileW`; this replaces the limiting profile in the proof of
Lemma `d:ordered-lists`, see `OrdFourier.lean`).

The closeness is proved by induction over the reachable letters: a recurrent polynomial letter
satisfies `U_{i+1}(a) = U_i(v) U_i(a) U_i(w)` with sides of relative length `o(1)`
(d:polynomial-word-shape); a transient letter is a concatenation of its children with converging
length proportions.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- Two positive sequences with growth types at rate one have converging proportions. -/
theorem tendsto_prop_of_growthLim {f g : ℕ → ℝ} {d1 d2 : ℕ} {κ1 κ2 : ℝ} (hκ1 : 0 < κ1)
    (hκ2 : 0 < κ2) (hf : GrowthLim f d1 1 κ1) (hg : GrowthLim g d2 1 κ2) :
    ∃ q : ℝ, Tendsto (fun j => f j / (f j + g j)) atTop (𝓝 q) := by
  set D := max d1 d2 with hD
  have up : ∀ {h : ℕ → ℝ} {e : ℕ} {κ : ℝ}, 0 < κ → GrowthLim h e 1 κ → e ≤ D →
      ∃ κ' : ℝ, 0 ≤ κ' ∧ (e = D → κ' = κ) ∧ GrowthLim h D 1 κ' := by
    intro h e κ hκ hh heD
    rcases heD.lt_or_eq with hlt | heq
    · exact ⟨0, le_rfl, fun h' => absurd h' hlt.ne, hh.lower one_pos (Or.inr ⟨rfl, hlt⟩)⟩
    · exact ⟨κ, hκ.le, fun _ => rfl, heq ▸ hh⟩
  obtain ⟨κ1', h10, h1e, hf'⟩ := up hκ1 hf (le_max_left _ _)
  obtain ⟨κ2', h20, h2e, hg'⟩ := up hκ2 hg (le_max_right _ _)
  have hpos : 0 < κ1' + κ2' := by
    rcases le_total d1 d2 with h | h
    · have : κ2' = κ2 := h2e (by rw [hD, max_eq_right h])
      linarith
    · have : κ1' = κ1 := h1e (by rw [hD, max_eq_left h])
      linarith
  refine ⟨κ1' / (κ1' + κ2'), ?_⟩
  have hs := hf'.add hg'
  unfold GrowthLim at hf' hs
  have h := hf'.div hs hpos.ne'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hp : (0 : ℝ) < (j : ℝ) ^ D * 1 ^ j := by positivity
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hp.ne']

/-- Consecutive values of a growth sequence at rate one have ratio tending to one. -/
theorem tendsto_succ_div_of_growthLim {f : ℕ → ℝ} {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hf : GrowthLim f d 1 κ) : Tendsto (fun j => f (j + 1) / f j) atTop (𝓝 1) := by
  have h1 := hf.shift one_pos
  rw [mul_one] at h1
  unfold GrowthLim at hf h1
  have h := h1.div hf hκ.ne'
  rw [div_self hκ.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hp : (0 : ℝ) < (j : ℝ) ^ d * 1 ^ j := by positivity
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hp.ne']

namespace MorphicPresentation

variable {Q : MorphicPresentation}

/-- Polynomial letters have growth rate one. -/
theorem exists_polyType (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) {c : Q.Letter} (hc : Q.IsPolyLetter c) :
    ∃ d : ℕ, ∃ κ : ℝ, 0 < κ ∧ GrowthLim (fun j => (Q.tileLength j c : ℝ)) d 1 κ := by
  obtain ⟨lam, hlam, d, κ, hκ, hg⟩ := exists_growthLim hPF hne hcl c
  have h1 : 1 ≤ lam := hg.one_le_lam hlam (fun j => by exact_mod_cast one_le_tileLength hne j c)
  obtain ⟨C, e, hC⟩ := hc
  have h2 : lam ≤ 1 := lam_le_one_of_poly hlam hκ hg hC (fun k => Nat.cast_nonneg _)
  obtain rfl : lam = 1 := le_antisymm h2 h1
  exact ⟨d, κ, hκ, hg⟩

theorem length_tileW (j : ℕ) (v : List Q.Letter) :
    ((Q.tileW j v).length : ℝ) = (v.map fun c => (Q.tileLength j c : ℝ)).sum := by
  rw [tileW, List.length_flatMap]
  push_cast
  rw [List.map_map]
  rfl

theorem tileW_cons (j : ℕ) (c : Q.Letter) (v : List Q.Letter) :
    Q.tileW j (c :: v) = Q.tile j c ++ Q.tileW j v := by
  simp [tileW]

theorem tileW_ne_nil (hne : Q.Nonerasing) (j : ℕ) {v : List Q.Letter} (hv : v ≠ []) :
    Q.tileW j v ≠ [] := by
  obtain ⟨c, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [tileW_cons]
  simp [tile_ne_nil Q hne j c]

/-- The lengths of a nonempty polynomial word have a growth type at rate one. -/
theorem exists_wordType (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) {v : List Q.Letter} (hv : ∀ c ∈ v, Q.IsPolyLetter c)
    (hvne : v ≠ []) :
    ∃ d : ℕ, ∃ κ : ℝ, 0 < κ ∧ GrowthLim (fun j => ((Q.tileW j v).length : ℝ)) d 1 κ := by
  induction v with
  | nil => exact absurd rfl hvne
  | cons c v ih =>
    obtain ⟨d1, κ1, hκ1, h1⟩ := exists_polyType hPF hne hcl (hv c List.mem_cons_self)
    by_cases hv' : v = []
    · subst hv'
      refine ⟨d1, κ1, hκ1, h1.congr fun j => ?_⟩
      simp [tileW, tileLength]
    obtain ⟨d2, κ2, hκ2, h2⟩ := ih (fun c' hc' => hv c' (List.mem_cons_of_mem _ hc')) hv'
    set D := max d1 d2 with hD
    have up : ∀ {h : ℕ → ℝ} {e : ℕ} {κ : ℝ}, 0 < κ → GrowthLim h e 1 κ → e ≤ D →
        ∃ κ' : ℝ, 0 ≤ κ' ∧ (e = D → κ' = κ) ∧ GrowthLim h D 1 κ' := by
      intro h e κ hκ hh heD
      rcases heD.lt_or_eq with hlt | heq
      · exact ⟨0, le_rfl, fun h' => absurd h' hlt.ne, hh.lower one_pos (Or.inr ⟨rfl, hlt⟩)⟩
      · exact ⟨κ, hκ.le, fun _ => rfl, heq ▸ hh⟩
    obtain ⟨κ1', h10, h1e, h1'⟩ := up hκ1 h1 (le_max_left _ _)
    obtain ⟨κ2', h20, h2e, h2'⟩ := up hκ2 h2 (le_max_right _ _)
    have hpos : 0 < κ1' + κ2' := by
      rcases le_total d1 d2 with h | h
      · have : κ2' = κ2 := h2e (by rw [hD, max_eq_right h])
        linarith
      · have : κ1' = κ1 := h1e (by rw [hD, max_eq_left h])
        linarith
    refine ⟨D, κ1' + κ2', hpos, (h1'.add h2').congr fun j => ?_⟩
    rw [tileW_cons, List.length_append, Nat.cast_add]
    rfl

/-- The means of the complete words of a nonempty polynomial word converge. -/
theorem exists_wordMean (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) {v : List Q.Letter}
    (hv : ∀ c ∈ v, Q.IsPolyLetter c) (hvne : v ≠ []) :
    ∃ m : ℂ, Tendsto (fun j => (Q.tileW j v).sum / ((Q.tileW j v).length : ℂ)) atTop (𝓝 m) := by
  -- the sums and lengths divided by `j^D`
  have key : ∀ v : List Q.Letter, (∀ c ∈ v, Q.IsPolyLetter c) → v ≠ [] →
      ∃ D : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ M : ℂ,
        Tendsto (fun j : ℕ => ((Q.tileW j v).length : ℝ) / (j : ℝ) ^ D) atTop (𝓝 κ) ∧
        Tendsto (fun j : ℕ => (Q.tileW j v).sum / ((j : ℝ) ^ D : ℂ)) atTop (𝓝 M) := by
    intro v hv hvne
    induction v with
    | nil => exact absurd rfl hvne
    | cons c v ih =>
      obtain ⟨d1, κ1, hκ1, h1⟩ := exists_polyType hPF hne hcl (hv c List.mem_cons_self)
      obtain ⟨m1, hm1⟩ := exists_mean hPF hne hcl hob c
      -- the letter, at any degree `D ≥ d1`
      have hlet : ∀ D, d1 ≤ D → ∃ κ' : ℝ, 0 ≤ κ' ∧ (d1 = D → κ' = κ1) ∧
          Tendsto (fun j : ℕ => (Q.tileLength j c : ℝ) / (j : ℝ) ^ D) atTop (𝓝 κ') ∧
          Tendsto (fun j : ℕ => Q.tileTotal j c / ((j : ℝ) ^ D : ℂ)) atTop (𝓝 (m1 * κ')) := by
        intro D hD
        have hG : ∃ κ' : ℝ, 0 ≤ κ' ∧ (d1 = D → κ' = κ1) ∧
            GrowthLim (fun j => (Q.tileLength j c : ℝ)) D 1 κ' := by
          rcases hD.lt_or_eq with hlt | heq
          · exact ⟨0, le_rfl, fun h' => absurd h' hlt.ne, h1.lower one_pos (Or.inr ⟨rfl, hlt⟩)⟩
          · exact ⟨κ1, hκ1.le, fun _ => rfl, heq ▸ h1⟩
        obtain ⟨κ', h0, he, hG⟩ := hG
        have hL : Tendsto (fun j : ℕ => (Q.tileLength j c : ℝ) / (j : ℝ) ^ D) atTop (𝓝 κ') := by
          unfold GrowthLim at hG
          simpa using hG
        refine ⟨κ', h0, he, hL, ?_⟩
        have hLc := (Complex.continuous_ofReal.tendsto κ').comp hL
        have h := hm1.mul hLc
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with j hj
        have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
        have hL0 : ((Q.tileLength j c : ℝ) : ℂ) ≠ 0 := by
          have := one_le_tileLength hne j c
          exact_mod_cast (show Q.tileLength j c ≠ 0 by omega)
        have hp : (((j : ℝ) ^ D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hj0 D).ne'
        simp only [Function.comp_apply]
        push_cast at hL0 hp ⊢
        field_simp
      by_cases hv' : v = []
      · subst hv'
        obtain ⟨κ', h0, he, hL, hS⟩ := hlet d1 le_rfl
        refine ⟨d1, κ1, hκ1, m1 * κ1, ?_, ?_⟩
        · rw [← he rfl]
          refine hL.congr fun j => ?_
          simp [tileW, tileLength]
        · rw [← he rfl]
          refine hS.congr fun j => ?_
          simp [tileW, tileTotal]
      obtain ⟨d2, κ2, hκ2, M2, hL2, hS2⟩ := ih (fun c' hc' => hv c' (List.mem_cons_of_mem _ hc')) hv'
      rcases le_total d1 d2 with hd | hd
      · obtain ⟨κ', h0, _, hL, hS⟩ := hlet d2 hd
        refine ⟨d2, κ' + κ2, by linarith, m1 * κ' + M2, ?_, ?_⟩
        · refine (hL.add hL2).congr fun j => ?_
          rw [tileW_cons, List.length_append, Nat.cast_add, add_div]
          rfl
        · refine (hS.add hS2).congr fun j => ?_
          rw [tileW_cons, List.sum_append, add_div]
          rfl
      · -- the letter dominates or ties
        have hup : ∀ {h : ℕ → ℝ} {S : ℕ → ℂ} {κ : ℝ} {M : ℂ},
            Tendsto (fun j : ℕ => h j / (j : ℝ) ^ d2) atTop (𝓝 κ) →
            Tendsto (fun j : ℕ => S j / ((j : ℝ) ^ d2 : ℂ)) atTop (𝓝 M) →
            ∃ κ'' : ℝ, ∃ M' : ℂ, (d1 = d2 → κ'' = κ) ∧
              Tendsto (fun j : ℕ => h j / (j : ℝ) ^ d1) atTop (𝓝 κ'') ∧
              Tendsto (fun j : ℕ => S j / ((j : ℝ) ^ d1 : ℂ)) atTop (𝓝 M') := by
          intro h S κ M hh hS
          rcases hd.lt_or_eq with hlt | heq
          · -- divide by the extra power `j^{d1-d2} → ∞`
            have hinv : Tendsto (fun j : ℕ => ((j : ℝ) ^ (d1 - d2))⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp
                tendsto_natCast_atTop_atTop)
            refine ⟨0, 0, fun h' => absurd h' (Nat.ne_of_gt hlt), ?_, ?_⟩
            · have := hh.mul hinv
              rw [mul_zero] at this
              refine this.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with j hj
              have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
              rw [← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_cancel' hlt.le]
            · have hinvc := (Complex.continuous_ofReal.tendsto 0).comp hinv
              have := hS.mul hinvc
              rw [Complex.ofReal_zero, mul_zero] at this
              refine this.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with j hj
              have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
              simp only [Function.comp_apply]
              push_cast
              rw [← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_cancel' hlt.le]
          · subst heq
            exact ⟨κ, M, fun _ => rfl, hh, hS⟩
        obtain ⟨κ2', M2', _, hL2', hS2'⟩ := hup hL2 hS2
        have h20 : 0 ≤ κ2' := ge_of_tendsto' hL2' (fun j => by positivity)
        obtain ⟨κ', h0, he, hL, hS⟩ := hlet d1 le_rfl
        refine ⟨d1, κ' + κ2', by rw [he rfl]; linarith, m1 * κ' + M2', ?_, ?_⟩
        · refine (hL.add hL2').congr fun j => ?_
          rw [tileW_cons, List.length_append, Nat.cast_add, add_div]
          rfl
        · refine (hS.add hS2').congr fun j => ?_
          rw [tileW_cons, List.sum_append, add_div]
          rfl
  obtain ⟨D, κ, hκ, M, hL, hS⟩ := key v hv hvne
  refine ⟨M / κ, ?_⟩
  have hLc := (Complex.continuous_ofReal.tendsto κ).comp hL
  have h := hS.div hLc (by exact_mod_cast hκ.ne')
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hp : (((j : ℝ) ^ D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hj0 D).ne'
  simp only [Function.comp_apply, Pi.div_apply]
  push_cast at hp ⊢
  rw [div_div_div_cancel_right₀ hp]

/-- Shifting the index preserves closeness of consecutive Fourier sums. -/
theorem fourierCS_of_shift {W : ℕ → List ℂ} (h : FourierCS fun i => W (i + 1)) : FourierCS W := by
  intro Y ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h Y ε hε)
  exact eventually_atTop.mpr ⟨n + 1, fun i hi => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact hn k (by omega)⟩

/-- Consecutive Fourier sums of a concatenation of letters with this property are close. -/
theorem fourierCS_tileW_of (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) {v : List Q.Letter}
    (hv : ∀ c ∈ v, Q.IsPolyLetter c) (hcs : ∀ c ∈ v, FourierCS fun i => Q.tile i c)
    (hvne : v ≠ []) : FourierCS fun i => Q.tileW i v := by
  induction v with
  | nil => exact absurd rfl hvne
  | cons c v ih =>
    by_cases hv' : v = []
    · subst hv'
      have h := hcs c List.mem_cons_self
      intro Y ε hε
      filter_upwards [h Y ε hε] with i hi
      simpa [tileW] using hi
    have hv1 : ∀ c' ∈ v, Q.IsPolyLetter c' := fun c' hc' => hv c' (List.mem_cons_of_mem _ hc')
    have ih' := ih hv1 (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) hv'
    obtain ⟨d1, κ1, hκ1, h1⟩ := exists_polyType hPF hne hcl (hv c List.mem_cons_self)
    obtain ⟨d2, κ2, hκ2, h2⟩ := exists_wordType hPF hne hcl hv1 hv'
    obtain ⟨q, hq⟩ := tendsto_prop_of_growthLim hκ1 hκ2 h1 h2
    have hcons : ∀ i, Q.tileW i (c :: v) = Q.tile i c ++ Q.tileW i v := fun i => tileW_cons i c v
    simp only [hcons]
    refine FourierCS.append (hcs c List.mem_cons_self) ih' (fun i => mem_tile_norm_le Q hob i c)
      (fun i => mem_tileW_norm_le Q hob i v) (fun i => tile_ne_nil Q hne i c)
      (fun i => tileW_ne_nil hne i hv') (q := q) ?_
    refine hq.congr fun i => ?_
    rw [List.length_append, Nat.cast_add]
    rfl

/-- Consecutive normalized Fourier sums of the complete words of a polynomial letter are close,
by induction over the reachable letters. -/
theorem fourierCS_tile (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) :
    ∀ c : Q.Letter, Q.IsPolyLetter c → FourierCS fun i => Q.tile i c := by
  have key : ∀ n, ∀ c : Q.Letter, (Q.reach c).card = n → Q.IsPolyLetter c →
      FourierCS fun i => Q.tile i c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c hn hc
    by_cases hcc : c ∈ Q.subst c
    · -- recurrent: `U_{i+1}(c) = U_i(v) U_i(c) U_i(w)`
      obtain ⟨v, w, hs⟩ := List.append_of_mem hcc
      obtain ⟨d, κ, hκ, hg⟩ := exists_polyType hPF hne hcl hc
      have hratio := tendsto_succ_div_of_growthLim hκ hg
      have hrho : Tendsto (fun i => (((Q.tileW i v).length + (Q.tileW i w).length : ℕ) : ℝ) /
          (Q.tile i c).length) atTop (𝓝 0) := by
        have h := hratio.sub_const 1
        rw [sub_self] at h
        refine h.congr fun i => ?_
        have hL := congrArg List.length (tile_succ_split hs i)
        simp only [List.length_append] at hL
        have hL0 : (0 : ℝ) < Q.tileLength i c := by
          have := one_le_tileLength hne i c
          exact_mod_cast (show 0 < Q.tileLength i c by omega)
        simp only [tileLength] at hL0 ⊢
        rw [hL]
        push_cast
        field_simp
        ring
      intro Y ε hε
      have hbound : Tendsto (fun i => (2 + 2 * |Y|) * ((((Q.tileW i v).length +
          (Q.tileW i w).length : ℕ) : ℝ) / (Q.tile i c).length)) atTop (𝓝 0) := by
        simpa using hrho.const_mul (2 + 2 * |Y|)
      filter_upwards [hbound.eventually (ge_mem_nhds hε)] with i hi y hy
      rw [tile_succ_split hs i]
      refine (norm_fourierMean_perturb_le (mem_tileW_norm_le Q hob i v)
        (mem_tile_norm_le Q hob i c) (mem_tileW_norm_le Q hob i w) (tile_ne_nil Q hne i c) y).trans
        (le_trans ?_ hi)
      have : |y| ≤ |Y| := hy.trans (le_abs_self Y)
      push_cast
      refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · -- transient: a concatenation of the children
      have hch : ∀ c' ∈ Q.subst c, FourierCS fun i => Q.tile i c' := by
        intro c' hc'
        have hca : c' ≠ c := fun h => hcc (h ▸ hc')
        have hac : c ∉ Q.subst c' := by
          intro h
          exact hcc (mem_subst_of_mem_two hcl (by
            rw [letterIter_two]; exact List.mem_flatMap.mpr ⟨c', hc', h⟩))
        exact ih _ (hn ▸ card_reach_lt hcl hc' hca hac) c' rfl (hc.of_mem hc')
      have hsub : Q.subst c ≠ [] := hne.1 c
      have hW := fourierCS_tileW_of hPF hne hcl hob (fun c' hc' => hc.of_mem hc') hch hsub
      refine fourierCS_of_shift ?_
      have he : ∀ i, Q.tile (i + 1) c = Q.tileW i (Q.subst c) := fun i => by
        rw [tile_succ]; rfl
      simp only [he]
      exact hW
  exact fun c hc => key _ c rfl hc

/-- Consecutive normalized Fourier sums of the complete words of a nonempty polynomial word are
close. -/
theorem fourierCS_tileW (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) {v : List Q.Letter}
    (hv : ∀ c ∈ v, Q.IsPolyLetter c) (hvne : v ≠ []) : FourierCS fun i => Q.tileW i v :=
  fourierCS_tileW_of hPF hne hcl hob hv (fun c hc => fourierCS_tile hPF hne hcl hob c (hv c hc))
    hvne

end MorphicPresentation

end

end GelfondSarnak.Morphic
