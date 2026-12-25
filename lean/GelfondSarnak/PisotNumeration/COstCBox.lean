import GelfondSarnak.PisotNumeration.COstCGrid

/-!
# Box counts for linear flows (for c:ostrowski-directions)

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-directions`: "Every tested geometric
sum over either sampling interval is `O(Q^{-4000})`. Fejér approximation gives discrepancy
`O(Q^{-300})` … using cutoff `Q^{600}`."

`costc_box_count`: if no nonzero frequency `k` with `|k_i| ≤ K` is `δ`-close to resonance for the
flow `n ↦ nθ + γ` on `𝕋^X`, then for every box `∏ [b_i, b_i + ℓ_i)` the proportion of
`n < N` visiting it differs from its volume by at most
`18|X|/√(K+1) + (K+1)^{2|X|}/(δN)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The box `{y : {y_i − b_i} < ℓ_i}` of `𝕋^X`. -/
def costcBox (b ℓ : X → ℝ) : Set (X → ℝ) := {y | ∀ i, Int.fract (y i - b i) < ℓ i}

open Classical in
theorem costc_card_near_box {G : ℕ} (hG : 0 < G) (b ℓ : X → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) {ρ : ℝ}
    (hρ : 0 < ρ) :
    (((univ : Finset (X → Fin G)).filter
      (fun c => ∃ e ∈ costcBox b ℓ, Near ρ e (gridPt G c))).card : ℝ) /
        (G : ℝ) ^ Fintype.card X ≤ ∏ i, min 1 (ℓ i + 2 * ρ + 1 / G) := by
  classical
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  set T : X → Finset (Fin G) := fun i => (univ : Finset (Fin G)).filter (fun c : Fin G =>
    ∃ e : ℝ, Int.fract (e - b i) < ℓ i ∧ dZ (e - ((c : ℕ) : ℝ) / G) < ρ) with hT
  have hsub : (univ : Finset (X → Fin G)).filter
      (fun c => ∃ e ∈ costcBox b ℓ, Near ρ e (gridPt G c)) ⊆ Fintype.piFinset T := by
    intro c hc
    obtain ⟨e, he, hn⟩ := (Finset.mem_filter.1 hc).2
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e i, he i, hn i⟩
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  have hc : (((univ : Finset (X → Fin G)).filter
      (fun c => ∃ e ∈ costcBox b ℓ, Near ρ e (gridPt G c))).card : ℝ) ≤ ∏ i, ((T i).card : ℝ) := by
    exact_mod_cast hcard
  rw [div_le_iff₀ (by positivity)]
  refine hc.trans ?_
  rw [← Finset.card_univ (α := X), ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have h1 : ((T i).card : ℝ) ≤ G := by
    have := Finset.card_filter_le (univ : Finset (Fin G)) (fun c : Fin G =>
      ∃ e : ℝ, Int.fract (e - b i) < ℓ i ∧ dZ (e - ((c : ℕ) : ℝ) / G) < ρ)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h2 := costc_card_near_arc hG (b i) (ℓ i) (hℓ i) hρ
  rcases min_cases 1 (ℓ i + 2 * ρ + 1 / G) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm]; linarith
  · rw [hm]
    have : (G : ℝ) * (ℓ i + 2 * ρ) + 1 = (ℓ i + 2 * ρ + 1 / G) * G := by field_simp
    linarith

/-- The complement of an arc is an arc. -/
theorem costc_fract_compl {x b ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (h : ¬ Int.fract (x - b) < ℓ) :
    Int.fract (x - (b + ℓ)) < 1 - ℓ := by
  push Not at h
  have h1 := Int.fract_lt_one (x - b)
  have : Int.fract (x - (b + ℓ)) = Int.fract (x - b) - ℓ := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, ⌊x - b⌋, ?_⟩
    rw [Int.fract]; ring
  rw [this]; linarith

open Classical in
theorem costc_card_near_compl {G : ℕ} (hG : 0 < G) (b ℓ : X → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i)
    (hℓ1 : ∀ i, ℓ i ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    (((univ : Finset (X → Fin G)).filter
      (fun c => ∃ e ∈ (costcBox b ℓ)ᶜ, Near ρ e (gridPt G c))).card : ℝ) /
        (G : ℝ) ^ Fintype.card X ≤ 1 - ∏ i, max 0 (ℓ i - 2 * ρ - 1 / G) := by
  classical
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  set T : X → Finset (Fin G) := fun i => (univ : Finset (Fin G)).filter (fun c : Fin G =>
    ∃ e : ℝ, Int.fract (e - (b i + ℓ i)) < 1 - ℓ i ∧ dZ (e - ((c : ℕ) : ℝ) / G) < ρ) with hT
  set D : X → Finset (Fin G) := fun i => univ \ T i with hD
  have hsub : (univ : Finset (X → Fin G)).filter
      (fun c => ∃ e ∈ (costcBox b ℓ)ᶜ, Near ρ e (gridPt G c)) ⊆ univ \ Fintype.piFinset D := by
    intro c hc
    obtain ⟨e, he, hn⟩ := (Finset.mem_filter.1 hc).2
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro hall
    have he' : ¬ ∀ i, Int.fract (e i - b i) < ℓ i := he
    push Not at he'
    obtain ⟨i, hi⟩ := he'
    have hi' := costc_fract_compl (hℓ0 i) (not_lt.2 hi)
    have := Finset.mem_sdiff.1 (hall i)
    exact this.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, e i, hi', hn i⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_piFinset] at hcard
  have hprod : ∏ i, (D i).card ≤ G ^ Fintype.card X := by
    calc ∏ i, (D i).card ≤ ∏ _i : X, G := Finset.prod_le_prod' fun i _ => by
          have := Finset.card_le_univ (D i); rwa [Fintype.card_fin] at this
      _ = G ^ Fintype.card X := by rw [Finset.prod_const, Finset.card_univ]
  have hc : (((univ : Finset (X → Fin G)).filter
      (fun c => ∃ e ∈ (costcBox b ℓ)ᶜ, Near ρ e (gridPt G c))).card : ℝ) ≤
      (G : ℝ) ^ Fintype.card X - ∏ i, ((D i).card : ℝ) := by
    have := Nat.cast_le (α := ℝ) |>.2 hcard
    rw [Nat.cast_sub hprod] at this
    push_cast at this
    exact this
  rw [div_le_iff₀ (by positivity)]
  refine hc.trans ?_
  have hlow : (∏ i, max 0 (ℓ i - 2 * ρ - 1 / G)) * (G : ℝ) ^ Fintype.card X ≤
      ∏ i, ((D i).card : ℝ) := by
    rw [← Finset.card_univ (α := X), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have hDc : ((D i).card : ℝ) = G - (T i).card := by
      rw [hD]
      simp only
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by have := Finset.card_le_univ (T i); rwa [Fintype.card_fin] at this)]
    have h2 := costc_card_near_arc hG (b i + ℓ i) (1 - ℓ i) (by linarith [hℓ1 i]) hρ
    rcases max_cases 0 (ℓ i - 2 * ρ - 1 / G) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, zero_mul]; positivity
    · rw [hm, hDc]
      have : (ℓ i - 2 * ρ - 1 / G) * G = G - (G * (1 - ℓ i + 2 * ρ) + 1) := by field_simp; ring
      linarith
  linarith

/-- The resonance constant is at most `(K+1)^{2|X|}/(2δ)` if all nonzero frequencies are
`δ`-far from resonance. -/
theorem costc_Cres_le {K : ℕ} {δ : ℝ} (hδ : 0 < δ) (θ : X → ℝ)
    (hres : ∀ k : X → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δ ≤ dZ (dotR k θ)) :
    Cres K θ ≤ ((K : ℝ) + 1) ^ (2 * Fintype.card X) / (2 * δ) := by
  classical
  unfold Cres
  have h : ∀ ι : X → Fin (K + 1) × Fin (K + 1),
      (if ePhase (dotR (freqF ι) θ) = 1 then 0 else 2 / ‖ePhase (dotR (freqF ι) θ) - 1‖) ≤
        1 / (2 * δ) := by
    intro ι
    split_ifs with he
    · positivity
    · have hne : freqF ι ≠ 0 := by
        intro h0; apply he; rw [h0, dotR_zero_left, ePhase_zero]
      have hb : ∀ i, |freqF ι i| ≤ (K : ℤ) := by
        intro i
        have h1 := (ι i).1.2; have h2 := (ι i).2.2
        simp only [freqF]
        rw [abs_le]; constructor <;> omega
      have hd := hres _ hne hb
      have h4 := norm_ePhase_sub_one_ge (dotR (freqF ι) θ)
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
  calc _ ≤ ∑ _ι : X → Fin (K + 1) × Fin (K + 1), 1 / (2 * δ) := Finset.sum_le_sum fun ι _ => h ι
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← pow_two, ← pow_mul]
      ring

open Classical in
/-- Paper: c:ostrowski-directions (Fejér approximation). Two-sided box count for a linear
flow on `𝕋^X` with no `δ`-near resonance up to height `K`. -/
theorem costc_box_count {K N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (θ γ b ℓ : X → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1)
    (hres : ∀ k : X → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δ ≤ dZ (dotR k θ)) :
    |(((range N).filter (fun n : ℕ => ∀ i, Int.fract ((n : ℝ) * θ i + γ i - b i) < ℓ i)).card :
        ℝ) / N - ∏ i, ℓ i| ≤
      18 * Fintype.card X / Real.sqrt (K + 1) + ((K : ℝ) + 1) ^ (2 * Fintype.card X) / (δ * N) := by
  classical
  set m := Fintype.card X with hm
  set s := Real.sqrt ((K : ℝ) + 1) with hs
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hK1
  have hs0 : 0 < s := by linarith
  have hss : s * s = (K : ℝ) + 1 := Real.mul_self_sqrt (by linarith)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set G := K + 1 with hG
  have hG0 : 0 < G := Nat.succ_pos K
  have hGr : (G : ℝ) = K + 1 := by rw [hG]; push_cast; ring
  set ρ := 1 / s with hρ
  have hρ0 : 0 < ρ := by positivity
  set τ := (m : ℝ) * ((12 / ρ + 3 / (G * ρ ^ 2)) / (K + 1)) with hτ
  have hτle : τ ≤ 15 * m / s := by
    have e1 : (12 / ρ + 3 / (G * ρ ^ 2)) / (K + 1) = 12 / s + 3 / (s * s) := by
      rw [hρ, hGr, ← hss]; field_simp
    have e2 : 3 / (s * s) ≤ 3 / s := by
      apply div_le_div_of_nonneg_left (by norm_num) hs0; nlinarith
    rw [hτ, e1]
    have hm0 : (0 : ℝ) ≤ m := by positivity
    calc (m : ℝ) * (12 / s + 3 / (s * s)) ≤ m * (12 / s + 3 / s) := by gcongr
      _ = 15 * m / s := by ring
  have hτ0 : 0 ≤ τ := by positivity
  have hfar : ∀ y : X → ℝ, ∑ c : X → Fin G,
      (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) ≤
        (G : ℝ) ^ Fintype.card X * τ := by
    intro y
    have := costc_fejerD_far_sum (K := K) (G := G) (by omega) hρ0 y
    calc _ ≤ _ := this
      _ = _ := by rw [hτ]; ring
  have hres' : ∀ ι : X → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 →
      ePhase (dotR (freqF ι) θ) ≠ 1 := by
    intro ι hne he
    have hb : ∀ i, |freqF ι i| ≤ (K : ℤ) := by
      intro i
      have h1 := (ι i).1.2; have h2 := (ι i).2.2
      simp only [freqF]
      rw [abs_le]; constructor <;> omega
    have hd := hres _ hne hb
    obtain ⟨z, hz⟩ := (ePhase_eq_one_iff _).1 he
    rw [hz, dZ_intCast] at hd
    linarith
  have hCres := costc_Cres_le hδ θ hres
  set Cr := Cres K θ with hCr
  have hCr0 : 0 ≤ Cr := by
    rw [hCr]; unfold Cres
    exact Finset.sum_nonneg fun ι _ => by split_ifs <;> positivity
  -- the two visit bounds
  have hv1 := costc_visits_le (by omega : K < G) θ hfar hres' (costcBox b ℓ) γ N
  have hv2 := costc_visits_le (by omega : K < G) θ hfar hres' (costcBox b ℓ)ᶜ γ N
  have hnb := costc_card_near_box hG0 b ℓ hℓ0 hρ0
  have hnc := costc_card_near_compl hG0 b ℓ hℓ0 hℓ1 hρ0
  set V := ((range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ costcBox b ℓ)).card with hV
  set W := ((range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ (costcBox b ℓ)ᶜ)).card with hW
  have hVW : V + W = N := by
    rw [hV, hW]
    have := Finset.card_filter_add_card_filter_not (s := range N)
      (fun n : ℕ => (n : ℝ) • θ + γ ∈ costcBox b ℓ)
    rw [card_range] at this
    simpa only [Set.mem_compl_iff] using this
  have hVeq : ((range N).filter (fun n : ℕ => ∀ i, Int.fract ((n : ℝ) * θ i + γ i - b i) < ℓ i)) =
      (range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ costcBox b ℓ) := by
    refine Finset.filter_congr fun n _ => ?_
    simp [costcBox]
  rw [hVeq, ← hV]
  -- products
  set ε := 2 * ρ + 1 / (G : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεle : ε ≤ 3 / s := by
    have : 1 / (G : ℝ) ≤ 1 / s := by
      rw [hGr]; apply one_div_le_one_div_of_le hs0; nlinarith
    have e3 : 3 / s = 2 * (1 / s) + 1 / s := by ring
    rw [hε, hρ, e3]; linarith
  set PP := ∏ i, ℓ i with hPP
  have hU := costc_abs_prod_sub_prod_le univ (fun i => min 1 (ℓ i + 2 * ρ + 1 / G)) ℓ
    (fun i => le_min zero_le_one (by linarith [hℓ0 i])) (fun i => min_le_left _ _) hℓ0 hℓ1
  have hL := costc_abs_prod_sub_prod_le univ (fun i => max 0 (ℓ i - 2 * ρ - 1 / G)) ℓ
    (fun i => le_max_left _ _) (fun i => max_le zero_le_one (by linarith [hℓ1 i])) hℓ0 hℓ1
  have hsumU : ∑ i, |min 1 (ℓ i + 2 * ρ + 1 / G) - ℓ i| ≤ m * ε := by
    calc _ ≤ ∑ _i : X, ε := Finset.sum_le_sum fun i _ => by
          rw [abs_le]; constructor
          · have := le_min (hℓ1 i) (show ℓ i ≤ ℓ i + 2 * ρ + 1 / G by linarith)
            linarith
          · have := min_le_right 1 (ℓ i + 2 * ρ + 1 / G); linarith
      _ = m * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsumL : ∑ i, |max 0 (ℓ i - 2 * ρ - 1 / G) - ℓ i| ≤ m * ε := by
    calc _ ≤ ∑ _i : X, ε := Finset.sum_le_sum fun i _ => by
          rw [abs_le]; constructor
          · have := le_max_right 0 (ℓ i - 2 * ρ - 1 / G); linarith
          · have := max_le (hℓ0 i) (show ℓ i - 2 * ρ - 1 / G ≤ ℓ i by linarith)
            linarith
      _ = m * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hU' := (abs_le.1 (hU.trans hsumU)).2
  have hL' := (abs_le.1 (hL.trans hsumL)).1
  -- assemble
  have hVN : (V : ℝ) ≤ N := by exact_mod_cast (show V ≤ N by omega)
  have hWN : (W : ℝ) ≤ N := by exact_mod_cast (show W ≤ N by omega)
  have hVW' : (V : ℝ) + W = N := by exact_mod_cast hVW
  obtain ⟨SB, hv1', hSB⟩ : ∃ SB : ℝ, (1 - τ) * (V : ℝ) ≤ N * SB + Cr ∧ SB ≤ PP + m * ε :=
    ⟨_, hv1, hnb.trans (by linarith)⟩
  obtain ⟨SW, hv2', hSW⟩ : ∃ SW : ℝ, (1 - τ) * (W : ℝ) ≤ N * SW + Cr ∧
      SW ≤ 1 - (PP - m * ε) := by
    refine ⟨_, ?_, hnc.trans (by linarith)⟩
    rw [hW]
    convert hv2 using 6
  have hx1 : (N : ℝ) * SB ≤ N * (PP + m * ε) := mul_le_mul_of_nonneg_left hSB hNr.le
  have hx2 : (N : ℝ) * SW ≤ N * (1 - (PP - m * ε)) := mul_le_mul_of_nonneg_left hSW hNr.le
  have hτV : τ * (V : ℝ) ≤ τ * N := mul_le_mul_of_nonneg_left hVN hτ0
  have hτW : τ * (W : ℝ) ≤ τ * N := mul_le_mul_of_nonneg_left hWN hτ0
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hmε : (m : ℝ) * ε ≤ 3 * m / s := by
    calc (m : ℝ) * ε ≤ m * (3 / s) := mul_le_mul_of_nonneg_left hεle hm0
      _ = 3 * m / s := by ring
  have ha : (N : ℝ) * (m * ε) ≤ N * (3 * m / s) := mul_le_mul_of_nonneg_left hmε hNr.le
  have hb : τ * N ≤ 15 * m / s * N := mul_le_mul_of_nonneg_right hτle hNr.le
  set R := ((K : ℝ) + 1) ^ (2 * m) / (δ * N) with hR
  have hc : Cr ≤ N * R := by
    have e : (N : ℝ) * R = ((K : ℝ) + 1) ^ (2 * m) / δ := by rw [hR]; field_simp
    rw [e]
    refine hCres.trans ?_
    rw [← hm]
    exact div_le_div_of_nonneg_left (by positivity) hδ (by linarith)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hNr]
    linear_combination hv2' + hx2 + hτW + ha + hb + hc - hVW'
  · rw [sub_le_iff_le_add, div_le_iff₀ hNr]
    linear_combination hv1' + hx1 + hτV + ha + hb + hc

end

end GelfondSarnak.PisotNumeration.COst
