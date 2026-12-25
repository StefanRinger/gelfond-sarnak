import GelfondSarnak.Pisot.ClassApprox

/-!
# Cut sets and residue classes (Appendix E, the approximation `Z`)

* `exists_stab_cuts`: for the depth `m` there is a finite set of cuts such that a remainder `r`
  farther than `δ` from all of them keeps its first `m` digits, and those of its increments
  `r + I_j β^{−m}`, under perturbations of size `δ` (`digits_cuts`, `digits_stable`);
* `sum_ePhase_res`: `∑_{s<M} e(ms/M)` is `M` or `0` according as `M ∣ m`;
* `residue_trig`: functions that are trigonometric polynomials in `n' = ⌊n/M⌋` on each class
  `n mod M` form one trigonometric polynomial in `n` with the fixed frequencies
  `(s + λ_ι)/M` ("expanding it and the residue indicators gives the fixed frequencies
  `(h·(β,…,β^{d−1}) + a)/M`").
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Cut sets for the digits of a remainder and of its increments. -/
theorem exists_stab_cuts (hβ : 1 < β) {H : ℕ} (I : Fin H → ℕ) (m : ℕ) :
    ∃ C : Finset ℝ, ∀ r δ : ℝ, δ ≤ r → r + δ < 1 → (∀ j, r + I j / β ^ m + δ < 1) →
      (∀ q ∈ C, δ < |q - r|) → ∀ r' : ℝ, |r' - r| ≤ δ →
        (∀ l < m, dg β r' l = dg β r l) ∧
          ∀ j, ∀ l < m, dg β (r' + I j / β ^ m) l = dg β (r + I j / β ^ m) l := by
  classical
  obtain ⟨C0, hC0⟩ := digits_cuts hβ m
  have hC0' : ∀ s s' : ℝ, 0 ≤ s → s < 1 → 0 ≤ s' → s' < 1 → (∀ q ∈ C0, q ∉ Set.uIcc s s') →
      ∀ k < m, dg β s' k = dg β s k := fun s s' a b c d e => (hC0 s s' a b c d e).1
  refine ⟨C0 ∪ (univ : Finset (Fin H)).biUnion (fun j => C0.image fun q => q - I j / β ^ m),
    fun r δ hr0 hr1 hrj hcut r' hr' => ⟨?_, fun j => ?_⟩⟩
  · exact digits_stable hC0' hr0 hr1 (fun q hq => hcut q (Finset.mem_union_left _ hq)) hr'
  · have hI0 : 0 ≤ (I j : ℝ) / β ^ m := by positivity
    refine digits_stable hC0' (by linarith) (hrj j) (fun q hq => ?_) (by
      rw [show r' + I j / β ^ m - (r + I j / β ^ m) = r' - r by ring]; exact hr')
    have hmem : q - I j / β ^ m ∈ C0 ∪ (univ : Finset (Fin H)).biUnion
        (fun j => C0.image fun q => q - I j / β ^ m) :=
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨q, hq, rfl⟩⟩)
    have := hcut _ hmem
    rwa [show q - I j / β ^ m - r = q - (r + I j / β ^ m) by ring] at this

/-- Orthogonality of the characters of `ℤ/M`. -/
theorem sum_ePhase_res {Mm : ℕ} (hM : 0 < Mm) (m : ℤ) :
    ∑ s ∈ range Mm, ePhase ((m : ℝ) * s / Mm) = if (Mm : ℤ) ∣ m then (Mm : ℂ) else 0 := by
  have hMr : (Mm : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ := ePhase ((m : ℝ) / Mm) with hζ
  have hpow : ∀ s : ℕ, ePhase ((m : ℝ) * s / Mm) = ζ ^ s := by
    intro s
    rw [hζ, ← ePhase_nat_mul]
    congr 1
    ring
  simp only [hpow]
  split_ifs with hdvd
  · obtain ⟨c, hc⟩ := hdvd
    have : ζ = 1 := by
      rw [hζ, hc]
      push_cast
      rw [show (Mm : ℝ) * c / Mm = (c : ℝ) by field_simp]
      exact ePhase_intCast c
    simp [this]
  · have hζ1 : ζ ≠ 1 := by
      intro h
      rw [hζ, ePhase_eq_one_iff] at h
      obtain ⟨c, hc⟩ := h
      apply hdvd
      refine ⟨c, ?_⟩
      have : (m : ℝ) = Mm * c := by
        field_simp at hc
        linarith
      exact_mod_cast this
    have hζM : ζ ^ Mm = 1 := by
      rw [hζ, ← ePhase_nat_mul, show (Mm : ℝ) * ((m : ℝ) / Mm) = (m : ℝ) by field_simp]
      exact ePhase_intCast m
    rw [geom_sum_eq hζ1, hζM, sub_self, zero_div]

theorem ePhase_mul_nat_eq_trig (θ : ℝ) (n : ℕ) :
    ePhase (θ * n) = Complex.exp (2 * Real.pi * Complex.I * (θ * n)) := by
  unfold ePhase; push_cast; ring_nf

/-- The residue frequencies `(s + λ_ι)/M`, indexed by `Fin k` with `k = |Fin M × Fin M × ι|`. -/
def resFreq {ι : Type} [Fintype ι] (Mm : ℕ) (lam : ι → ℝ) :
    Fin (Fintype.card (Fin Mm × Fin Mm × ι)) → ℝ :=
  fun j => (((Fintype.equivFin (Fin Mm × Fin Mm × ι)).symm j).2.1 +
    lam ((Fintype.equivFin (Fin Mm × Fin Mm × ι)).symm j).2.2) / Mm

/-- Paper, Appendix E ("Expanding it and the residue indicators gives the fixed frequencies"):
on each class `n ≡ r (mod M)` a trigonometric polynomial in `⌊n/M⌋` with frequencies `λ_ι` and
coefficients bounded by `C`; together a trigonometric polynomial in `n` with the frequencies
`resFreq M λ` and coefficients bounded by `C`. -/
theorem residue_trig {ι : Type} [Fintype ι] {Mm : ℕ} (hM : 0 < Mm) (A : Fin Mm → ι → ℂ)
    (lam : ι → ℝ) {C : ℝ} (hC : ∀ r i, ‖A r i‖ ≤ C) :
    ∃ A' : Fin (Fintype.card (Fin Mm × Fin Mm × ι)) → ℂ, (∀ j, ‖A' j‖ ≤ C) ∧ ∀ n : ℕ,
      ∑ i, A ⟨n % Mm, Nat.mod_lt _ hM⟩ i * ePhase (((n / Mm : ℕ) : ℝ) * lam i) =
        trigPoly A' (resFreq Mm lam) n := by
  classical
  have hMr : (Mm : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMpos : (0 : ℝ) < Mm := by exact_mod_cast hM
  set e := (Fintype.equivFin (Fin Mm × Fin Mm × ι)).symm with he
  set B : Fin Mm × Fin Mm × ι → ℂ := fun p =>
    A p.1 p.2.2 / Mm * ePhase (-((p.1 : ℕ) : ℝ) * (((p.2.1 : ℕ) : ℝ) + lam p.2.2) / Mm) with hB
  refine ⟨fun j => B (e j), fun j => ?_, fun n => ?_⟩
  · rw [hB]
    simp only
    rw [norm_mul, norm_ePhase, mul_one, norm_div, Complex.norm_natCast]
    have h0 : 0 ≤ C := le_trans (norm_nonneg _) (hC ⟨0, hM⟩ (e j).2.2)
    calc ‖A (e j).1 (e j).2.2‖ / Mm ≤ C / Mm := div_le_div_of_nonneg_right (hC _ _) hMpos.le
      _ ≤ C := div_le_self h0 (by exact_mod_cast hM)
  · have e1 : trigPoly (fun j => B (e j)) (resFreq Mm lam) n =
        ∑ p : Fin Mm × Fin Mm × ι, B p * ePhase ((((p.2.1 : ℕ) : ℝ) + lam p.2.2) / Mm * n) := by
      unfold trigPoly resFreq
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ePhase_mul_nat_eq_trig]
      simp only [he, Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [e1, Fintype.sum_prod_type]
    have hterm : ∀ (r s : Fin Mm) (i : ι), B (r, s, i) *
        ePhase ((((s : ℕ) : ℝ) + lam i) / Mm * n) = A r i / Mm *
          (ePhase (((n : ℝ) - (r : ℕ)) * lam i / Mm) *
            ePhase ((((n : ℤ) - ((r : ℕ) : ℤ) : ℤ) : ℝ) * ((s : ℕ) : ℝ) / Mm)) := by
      intro r s i
      rw [hB]
      simp only
      rw [mul_assoc, ← ePhase_add, ← ePhase_add]
      congr 2
      push_cast
      ring
    have hr : ∀ r : Fin Mm, ∑ q : Fin Mm × ι, B (r, q) *
        ePhase ((((q.1 : ℕ) : ℝ) + lam q.2) / Mm * n) =
        if (r : ℕ) = n % Mm then
          ∑ i, A r i * ePhase (((n / Mm : ℕ) : ℝ) * lam i) else 0 := by
      intro r
      rw [Fintype.sum_prod_type]
      simp only [hterm]
      rw [Finset.sum_comm]
      have e2 : ∀ i, ∑ s : Fin Mm, A r i / Mm * (ePhase (((n : ℝ) - (r : ℕ)) * lam i / Mm) *
          ePhase ((((n : ℤ) - ((r : ℕ) : ℤ) : ℤ) : ℝ) * ((s : ℕ) : ℝ) / Mm)) =
          A r i / Mm * ePhase (((n : ℝ) - (r : ℕ)) * lam i / Mm) *
            (if (Mm : ℤ) ∣ ((n : ℤ) - ((r : ℕ) : ℤ)) then (Mm : ℂ) else 0) := by
        intro i
        rw [← sum_ePhase_res hM, ← Fin.sum_univ_eq_sum_range
          (fun s => ePhase ((((n : ℤ) - ((r : ℕ) : ℤ) : ℤ) : ℝ) * (s : ℝ) / Mm)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      simp only [e2]
      have hiff : (Mm : ℤ) ∣ ((n : ℤ) - ((r : ℕ) : ℤ)) ↔ (r : ℕ) = n % Mm := by
        constructor
        · intro h
          have h1 : ((n : ℤ) - ((r : ℕ) : ℤ)) % Mm = 0 := Int.emod_eq_zero_of_dvd h
          have h2 : (n : ℤ) % Mm = ((r : ℕ) : ℤ) % Mm :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.2 h1
          have h3 : ((r : ℕ) : ℤ) % Mm = ((r : ℕ) : ℤ) :=
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)
          have h4 : ((n % Mm : ℕ) : ℤ) = (n : ℤ) % Mm := by push_cast; rfl
          omega
        · intro h
          rw [h]
          have := Nat.div_add_mod n Mm
          refine ⟨((n / Mm : ℕ) : ℤ), ?_⟩
          have h5 : (n : ℤ) = Mm * ((n / Mm : ℕ) : ℤ) + ((n % Mm : ℕ) : ℤ) := by
            exact_mod_cast this.symm
          omega
      by_cases hrn : (r : ℕ) = n % Mm
      · rw [if_pos hrn]
        simp only [hiff.2 hrn, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnr : (n : ℝ) - (r : ℕ) = Mm * ((n / Mm : ℕ) : ℝ) := by
          rw [hrn]
          have := Nat.div_add_mod n Mm
          have h6 : (n : ℝ) = Mm * ((n / Mm : ℕ) : ℝ) + ((n % Mm : ℕ) : ℝ) := by
            exact_mod_cast this.symm
          linarith
        rw [hnr]
        have hMc : (Mm : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        rw [show (Mm : ℝ) * ((n / Mm : ℕ) : ℝ) * lam i / Mm = ((n / Mm : ℕ) : ℝ) * lam i by
          field_simp]
        field_simp
      · rw [if_neg hrn]
        simp only [mt hiff.1 hrn, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp only [hr]
    rw [Finset.sum_eq_single (⟨n % Mm, Nat.mod_lt _ hM⟩ : Fin Mm)]
    · simp
    · intro r _ hr'
      have : (r : ℕ) ≠ n % Mm := fun h => hr' (Fin.ext h)
      simp [this]
    · simp

/-- The digit stability of `tableFun_locally_const` from cut sets: on the box the chart remainder
lies in `[3v/4, 5v/4]`; if it is farther than `δ` from the cuts, its digits and those of its
increments are stable under perturbations of size `δ`. -/
theorem hstab_of_cuts (hβ : 1 < β) {D : ℕ} {t v ε : ℝ} (J₀ : ℕ) {T : ℕ} (lev : Fin T → ℕ)
    {H : ℕ} (I : Fin H → ℕ) (Cs : Fin T → Finset ℝ)
    (hCs : ∀ i, ∀ r δ : ℝ, δ ≤ r → r + δ < 1 → (∀ j, r + I j / β ^ (lev i - J₀) + δ < 1) →
      (∀ q ∈ Cs i, δ < |q - r|) → ∀ r' : ℝ, |r' - r| ≤ δ →
        (∀ l < lev i - J₀, dg β r' l = dg β r l) ∧
          ∀ j, ∀ l < lev i - J₀, dg β (r' + I j / β ^ (lev i - J₀)) l =
            dg β (r + I j / β ^ (lev i - J₀)) l)
    (hεv : β ^ J₀ * (ε * ∑ k : Fin (dimP β), β ^ (k : ℕ)) ≤ v / 4) (hv : v < 1 / 2) {δ : ℝ}
    (hδv : δ ≤ v / 2) (hδ8 : δ ≤ 1 / 8) (hI : ∀ i j, (I j : ℝ) / β ^ (lev i - J₀) ≤ 1 / 8)
    (Y : Fin T × Fin (dimP β) → ℝ)
    (hfar : ∀ i, boxTest D (physPoint β (-(t + v / β ^ J₀))) ε (fun k => Y (i, k)) →
      ∀ q ∈ Cs i, ¬ |chartRem β D (physPoint β (-(t + v / β ^ J₀))) J₀ t (fun k => Y (i, k)) - q|
        ≤ δ) :
    ∀ i, boxTest D (physPoint β (-(t + v / β ^ J₀))) ε (fun k => Y (i, k)) → ∀ r' : ℝ,
      |r' - chartRem β D (physPoint β (-(t + v / β ^ J₀))) J₀ t (fun k => Y (i, k))| ≤ δ →
      (∀ l < lev i - J₀, dg β r' l =
        dg β (chartRem β D (physPoint β (-(t + v / β ^ J₀))) J₀ t (fun k => Y (i, k))) l) ∧
      ∀ j, ∀ l < lev i - J₀, dg β (r' + I j / β ^ (lev i - J₀)) l =
        dg β (chartRem β D (physPoint β (-(t + v / β ^ J₀))) J₀ t (fun k => Y (i, k)) +
          I j / β ^ (lev i - J₀)) l := by
  intro i hbox r' hr'
  set r := chartRem β D (physPoint β (-(t + v / β ^ J₀))) J₀ t (fun k => Y (i, k)) with hr
  have hrv := abs_chartRem_sub_le hβ D J₀ hbox
  rw [← hr] at hrv
  rw [abs_le] at hrv
  refine hCs i r δ (by linarith) (by linarith) (fun j => by have := hI i j; linarith)
    (fun q hq => ?_) r' hr'
  have := hfar i hbox q hq
  push Not at this
  rwa [abs_sub_comm] at this

/-- Counting a property of `n < N` along the residue classes modulo `M`. -/
theorem card_filter_le_classes {Mm : ℕ} (hM : 0 < Mm) (Q : ℕ → Prop) [DecidablePred Q] (N : ℕ) :
    ((range N).filter Q).card ≤
      ∑ r : Fin Mm, ((range (N / Mm + 1)).filter fun n' => Q (Mm * n' + r)).card := by
  classical
  have hsub : (range N).filter Q ⊆ (univ : Finset (Fin Mm)).biUnion fun r =>
      ((range (N / Mm + 1)).filter fun n' => Q (Mm * n' + r)).image fun n' => Mm * n' + r := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine Finset.mem_biUnion.2 ⟨⟨n % Mm, Nat.mod_lt _ hM⟩, Finset.mem_univ _,
      Finset.mem_image.2 ⟨n / Mm, ?_, ?_⟩⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.le), ?_⟩
      simp only
      rw [Nat.div_add_mod]
      exact hn.2
    · simp only
      exact Nat.div_add_mod n Mm
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun r _ => Finset.card_image_le

/-- The box test of a row of the trial point is the unscaled box test of `trials_fail`. -/
theorem boxTest_trialPt (hβ : 1 < β) {D : ℕ} (hD : 0 < D) {T : ℕ} (lev : Fin T → ℕ)
    (a b : ℝ) (n : ℕ) (P : Fin (dimP β) → ℝ) (ε : ℝ) (i : Fin T) :
    boxTest D P ε (fun k => trialPt β D lev a b n (i, k)) ↔
      ∀ k, dZ (-((a * n + b) / β ^ lev i) * eta β k - P k) < ε := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hpow : β ^ lev i ≠ 0 := (pow_pos (by linarith) _).ne'
  have e : ∀ k, (D : ℝ) * trialPt β D lev a b n (i, k) = -((a * n + b) / β ^ lev i) * eta β k := by
    intro k
    unfold trialPt physPoint
    simp only
    field_simp
  unfold boxTest
  simp only [e]

end

end GelfondSarnak.Pisot
