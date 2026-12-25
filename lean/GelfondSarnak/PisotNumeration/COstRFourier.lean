import GelfondSarnak.PisotNumeration.COstREquid

/-!
# The exact Ostrowski resonance: Fourier inversion modulo `m`

Paper, Proposition `c:ostrowski-resonance` (proof): "Fourier inversion modulo `m` and
Theorem `c:ostrowski-character` discard every frequency for which `m ∤ d_α k_j`, with a power
error. The remaining terms are `(g₀/m)^{|S|}` times the smaller residue indicator."

* `costr_ind_fourier`: `1_{z ≡ w (m)} = m^{-1} ∑_{k < m} e(k(z − w)/m)`;
* `costr_res_sum`: the frequencies `k < m` with `m ∣ d k` are `k = i m/g₀`, `i < g₀`, and they
  sum to `(g₀/m) 1_{z ≡ w (g₀)}`;
* `costr_nonres_dist`: for the other frequencies `‖d k/m‖ ≥ 1/m`;
* `costr_prod_split`: the product over `j` of the indicators modulo `m` is the product of the
  `(g₀/m) 1_{z_j ≡ w_j (g₀)}` plus a sum over the frequency vectors with a nonresonant entry.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- The indicator `1_{z ≡ w (mod m)}` (complex-valued). -/
def costrInd (m : ℕ) (z w : ℤ) : ℂ := if z ≡ w [ZMOD m] then 1 else 0

theorem costr_eR_eq_e (t : ℝ) : eR t = e t := (cfOrb_eR_eq t).trans (cterm_ePhase_eq_e t)

/-- The sum of the `m`-th roots of unity `e(kt/m)`, `k < m`. -/
theorem costr_root_sum {m : ℕ} (hm : 1 ≤ m) (t : ℤ) :
    ∑ k ∈ range m, eR ((k : ℝ) * t / m) = if (m : ℤ) ∣ t then (m : ℂ) else 0 := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  simp_rw [costr_eR_eq_e]
  have hpow : ∀ k : ℕ, e ((k : ℝ) * t / m) = (e ((t : ℝ) / m)) ^ k := fun k => by
    rw [← e_nat_mul]; congr 1; ring
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have : e ((t : ℝ) / m) = 1 := by
      rw [hq]; push_cast; rw [mul_div_cancel_left₀ _ hmR]; exact e_intCast q
    rw [this]; simp
  · have hne : e ((t : ℝ) / m) ≠ 1 := by
      intro h
      obtain ⟨q, hq⟩ := (e_eq_one_iff _).1 h
      apply hdvd
      refine ⟨q, ?_⟩
      have : (t : ℝ) = m * q := by rw [← hq]; field_simp
      exact_mod_cast this
    have hm1 : (e ((t : ℝ) / m)) ^ m = 1 := by
      rw [← e_nat_mul, mul_div_cancel₀ _ hmR]; exact e_intCast t
    rw [geom_sum_eq hne, hm1, sub_self, zero_div]

/-- Paper: c:ostrowski-resonance (proof). Fourier inversion modulo `m`. -/
theorem costr_ind_fourier {m : ℕ} (hm : 1 ≤ m) (z w : ℤ) :
    costrInd m z w = (m : ℂ)⁻¹ * ∑ k ∈ range m, eR ((k : ℝ) * ((z - w : ℤ) : ℝ) / m) := by
  rw [costr_root_sum hm, costrInd]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hiff : z ≡ w [ZMOD m] ↔ (m : ℤ) ∣ z - w := by
    rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
  by_cases h : z ≡ w [ZMOD m]
  · rw [if_pos h, if_pos (hiff.1 h), inv_mul_cancel₀ hmC]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h')), mul_zero]

open Classical in
/-- The resonant frequencies `k < m` with `m ∣ d k`. -/
def costrRes (m d : ℕ) : Finset ℕ := (range m).filter (fun k => (m : ℤ) ∣ (d : ℤ) * k)

/-- The resonant frequencies are the multiples `i (m/g₀)`, `i < g₀`. -/
theorem costr_res_eq {m d : ℕ} (hm : 1 ≤ m) :
    costrRes m d = (range (Nat.gcd m d)).image (fun i => i * (m / Nat.gcd m d)) := by
  classical
  set g := Nat.gcd m d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgm : g ∣ m := Nat.gcd_dvd_left m d
  have hgd : g ∣ d := Nat.gcd_dvd_right m d
  have hcop : Nat.Coprime (m / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg0
  have hmg : m / g * g = m := Nat.div_mul_cancel hgm
  have hdg : d / g * g = d := Nat.div_mul_cancel hgd
  ext k
  simp only [costrRes, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hk, hdvd⟩
    have hdvdN : m ∣ d * k := by exact_mod_cast hdvd
    have h1 : m / g ∣ d / g * k := by
      have : m / g * g ∣ d / g * k * g := by
        rw [hmg, show d / g * k * g = d / g * g * k by ring, hdg]; exact hdvdN
      exact Nat.dvd_of_mul_dvd_mul_right hg0 this
    obtain ⟨i, hi⟩ := hcop.dvd_of_dvd_mul_left h1
    refine ⟨i, ?_, by rw [hi]; ring⟩
    by_contra hge
    push Not at hge
    have : m ≤ k := by
      calc m = g * (m / g) := by rw [mul_comm, hmg]
        _ ≤ i * (m / g) := Nat.mul_le_mul_right _ hge
        _ = k := by rw [hi]; ring
    omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, ?_⟩
    · have hmg0 : 0 < m / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgm) hg0
      calc i * (m / g) < g * (m / g) := Nat.mul_lt_mul_of_pos_right hi hmg0
        _ = m := by rw [mul_comm, hmg]
    · have : m ∣ d * (i * (m / g)) := ⟨d / g * i, by
        calc d * (i * (m / g)) = (d / g * g) * (i * (m / g)) := by rw [hdg]
          _ = (m / g * g) * (d / g * i) := by ring
          _ = m * (d / g * i) := by rw [hmg]⟩
      exact_mod_cast this

/-- Paper: c:ostrowski-resonance (proof). The resonant frequencies give
`(g₀/m) 1_{z ≡ w (g₀)}`. -/
theorem costr_res_sum {m d : ℕ} (hm : 1 ≤ m) (t : ℤ) :
    (m : ℂ)⁻¹ * ∑ k ∈ costrRes m d, eR ((k : ℝ) * t / m) =
      ((Nat.gcd m d : ℂ) / m) * (if (Nat.gcd m d : ℤ) ∣ t then 1 else 0) := by
  classical
  set g := Nat.gcd m d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgm : g ∣ m := Nat.gcd_dvd_left m d
  have hmg0 : 0 < m / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgm) hg0
  have hmg : ((m / g : ℕ) : ℝ) * g = m := by exact_mod_cast Nat.div_mul_cancel hgm
  rw [costr_res_eq hm, sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_right hmg0 h)]
  have hphase : ∀ i : ℕ, eR (((i * (m / g) : ℕ) : ℝ) * t / m) = eR ((i : ℝ) * t / g) := by
    intro i
    congr 1
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hmR : (m : ℝ) ≠ 0 := by rw [← hmg]; exact mul_ne_zero (by exact_mod_cast hmg0.ne') hgR
    rw [div_eq_div_iff hmR hgR, ← hmg]
    push_cast; ring
  simp_rw [hphase]
  rw [costr_root_sum hg0]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  split_ifs <;> field_simp <;> ring

/-- Paper: c:ostrowski-resonance (proof). A nonresonant frequency has `‖d k/m‖ ≥ 1/m`. -/
theorem costr_nonres_dist {m d k : ℕ} (hm : 1 ≤ m) (hk : ¬ (m : ℤ) ∣ (d : ℤ) * k) :
    1 / (m : ℝ) ≤ distZ ((d : ℝ) * ((k : ℝ) / m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  unfold distZ
  set r := round ((d : ℝ) * ((k : ℝ) / m))
  have heq : (d : ℝ) * ((k : ℝ) / m) - r = (((d : ℤ) * k - m * r : ℤ) : ℝ) / m := by
    push_cast; field_simp
  rw [heq, abs_div, abs_of_pos hmR, div_le_div_iff_of_pos_right hmR]
  have hne : (d : ℤ) * k - m * r ≠ 0 := by
    intro h
    apply hk
    exact ⟨r, by linarith⟩
  have : (1 : ℤ) ≤ |(d : ℤ) * k - m * r| := Int.one_le_abs hne
  exact_mod_cast this

/-- The product of the phases of a frequency vector. -/
theorem costr_prod_phase {ι : Type} [Fintype ι] (m : ℕ) (κ : ι → ℕ) (z w : ι → ℤ) :
    ∏ i, (m : ℂ)⁻¹ * eR ((κ i : ℝ) * ((z i - w i : ℤ) : ℝ) / m) =
      ((m : ℂ)⁻¹) ^ Fintype.card ι * eR (-(∑ i, (κ i : ℝ) * (w i : ℝ) / m)) *
        eR (∑ i, (κ i : ℝ) / m * (z i : ℝ)) := by
  rw [prod_mul_distrib, prod_const, card_univ]
  simp_rw [costr_eR_eq_e]
  rw [mul_assoc, ← e_add, ← e_sum]
  congr 2
  rw [← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast; ring

/-- Paper: c:ostrowski-resonance (proof). The product of the indicators modulo `m` splits into
the product of the resonant parts `(g₀/m) 1_{z_j ≡ w_j (g₀)}` and the frequency vectors with
at least one nonresonant entry. -/
theorem costr_prod_split {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (d : ℕ) (z w : ι → ℤ) :
    ∏ i, costrInd m (z i) (w i) =
      ∏ i, (((Nat.gcd m d : ℂ) / m) * costrInd (Nat.gcd m d) (z i) (w i)) +
        ∑ κ ∈ (Fintype.piFinset fun _ : ι => range m) \
            Fintype.piFinset (fun _ : ι => costrRes m d),
          ∏ i, (m : ℂ)⁻¹ * eR ((κ i : ℝ) * ((z i - w i : ℤ) : ℝ) / m) := by
  have hsub : Fintype.piFinset (fun _ : ι => costrRes m d) ⊆
      Fintype.piFinset fun _ : ι => range m :=
    Fintype.piFinset_subset _ _ fun _ => filter_subset _ _
  have hres : ∀ i, ((Nat.gcd m d : ℂ) / m) * costrInd (Nat.gcd m d) (z i) (w i) =
      ∑ k ∈ costrRes m d, (m : ℂ)⁻¹ * eR ((k : ℝ) * ((z i - w i : ℤ) : ℝ) / m) := by
    intro i
    rw [← mul_sum, costr_res_sum hm, costrInd]
    congr 1
    have hiff : z i ≡ w i [ZMOD (Nat.gcd m d : ℕ)] ↔ ((Nat.gcd m d : ℕ) : ℤ) ∣ z i - w i := by
      rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
    by_cases h : z i ≡ w i [ZMOD (Nat.gcd m d : ℕ)]
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  simp_rw [hres, costr_ind_fourier hm, mul_sum]
  rw [prod_univ_sum, prod_univ_sum, ← sum_sdiff hsub, add_comm]

end GelfondSarnak.PisotNumeration
