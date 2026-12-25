import GelfondSarnak.LocalLaws.OstReadout
import GelfondSarnak.LocalLaws.OstMomPhase
import GelfondSarnak.LocalLaws.ToolsLatticeTorus
import GelfondSarnak.GRH.LinearMinorTypeI

/-!
# (cllt:o-compare), arithmetic preliminaries

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions":
* `ost_intEval_mod`: `P(n) ≡ P(c) (mod d)` for `n ≡ c (mod Bd)` (integer-valued `P`, `B = s!`);
* `ost_score_arc`: (cllt:o-identity) in the form `e(jz(v)/d) = e(jG_{c}(αv/d)/d)` for
  `v ≡ c (mod d)`;
* `ost_class_sum`: the finite Fourier expansion of the residue indicator modulo `Bd`;
* `ost_geom_U`: the geometric bound `|E e(λU)| ≤ 1/(2q_L|λ|)` for `0 < |λ| ≤ 1/2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-! ## Residues of `P(n)` -/

/-- `P(n + Bdt) ≡ P(n) (mod d)`: `n ≡ c (mod Bd)` implies `P(n) ≡ P(c) (mod d)`. -/
theorem ost_intEval_mod (P : Polynomial ℚ) (hP : IntegerValued P) (d : ℕ) (n : ℕ) :
    intEval P n ≡ intEval P (n % (ostB P * d)) [ZMOD (d : ℤ)] := by
  obtain ⟨G, -, hGeval, -⟩ := ost_lead_poly P hP
  set m := ostB P * d
  set c := n % m
  have hnc : (n : ℤ) = c + m * (n / m : ℕ) := by
    have := Nat.mod_add_div n m
    exact_mod_cast this.symm
  have hdvd : ((n : ℤ) - c) ∣ G.eval (n : ℤ) - G.eval (c : ℤ) := Polynomial.sub_dvd_eval_sub _ _ _
  rw [hGeval n, hGeval c] at hdvd
  have hB : (0 : ℤ) < (P.natDegree.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : (n : ℤ) - c = (P.natDegree.factorial : ℤ) * (d * (n / m : ℕ)) := by
    rw [hnc]; simp only [m, ostB]; push_cast; ring
  rw [h1, ← mul_sub] at hdvd
  have h2 := (mul_dvd_mul_iff_left hB.ne').mp hdvd
  have h3 : (d : ℤ) ∣ intEval P n - intEval P c := dvd_trans (dvd_mul_right _ _) h2
  exact (Int.modEq_iff_dvd.mpr h3).symm

/-! ## Characters -/

theorem ost_eR_int (x : ℝ) (k : ℤ) : eR (x + k) = eR x := by
  rw [eR_eq_e, eR_eq_e, GelfondSarnak.e_add_int]

theorem ost_eR_modEq {d : ℕ} (hd : 0 < d) (j : ℕ) {u v : ℤ} (h : u ≡ v [ZMOD (d : ℤ)]) :
    eR ((j : ℝ) * u / d) = eR ((j : ℝ) * v / d) := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.mp h.symm)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have : (j : ℝ) * u / d = (j : ℝ) * v / d + ((j * t : ℤ) : ℝ) := by
    have ht' : (u : ℝ) = v + d * t := by
      have : ((u - v : ℤ) : ℝ) = ((d * t : ℤ) : ℝ) := by rw [ht]
      push_cast at this; linarith
    rw [ht']; push_cast; field_simp
  rw [this, ost_eR_int]

/-- (cllt:o-identity) as a character identity: `e(jz(v)/d) = e(jG_c(αv/d)/d)` for
`v ≡ c (mod d)`. -/
theorem ost_score_arc (hb : Bounded a A) {j₀ : ℕ} {rS sS : ℤ}
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) (j v : ℕ) {c : ℤ}
    (hvc : (v : ℤ) ≡ c [ZMOD (dAlpha a A : ℤ)]) :
    eR ((j : ℝ) * (z a v : ℝ) / dAlpha a A) =
      ostArcF a (dAlpha a A) j₀ rS sS c j (alpha a * v / dAlpha a A) := by
  have hd : 0 < dAlpha a A := cost_dAlpha_pos hb
  have hid := cost_residue_identity_thm a A hb j₀ rS sS hRC v
  have hG : Gres a (dAlpha a A) j₀ rS sS (v : ℤ) (alpha a * v / dAlpha a A) ≡
      Gres a (dAlpha a A) j₀ rS sS c (alpha a * v / dAlpha a A) [ZMOD (dAlpha a A : ℤ)] := by
    unfold Gres
    exact Int.ModEq.add_right _ (Int.ModEq.add_right _ (Int.ModEq.mul_left _ hvc))
  unfold ostArcF
  have := ost_eR_modEq hd j (hid.trans hG)
  push_cast at this ⊢
  exact this

/-! ## Residue classes -/

theorem ost_class_indicator {m : ℕ} (hm : 1 ≤ m) {c : ℕ} (hc : c < m) (n : ℕ) :
    (if n % m = c then (1 : ℂ) else 0) =
      (m : ℂ)⁻¹ * ∑ aa ∈ range m, eR (-((aa : ℝ) * c / m)) * eR ((aa : ℝ) * n / m) := by
  have h := sum_range_e_div hm ((n : ℤ) - c)
  have hiff : (m : ℤ) ∣ (n : ℤ) - c ↔ n % m = c := by
    rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt hc]
    exact eq_comm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsum : ∑ aa ∈ range m, eR (-((aa : ℝ) * c / m)) * eR ((aa : ℝ) * n / m) =
      ∑ aa ∈ range m, GelfondSarnak.e ((aa : ℝ) * ((n : ℤ) - c : ℤ) / m) := by
    refine Finset.sum_congr rfl fun aa _ => ?_
    rw [← ost_eR_add, eR_eq_e]; congr 1; push_cast; ring
  rw [hsum, h]
  by_cases hnc : n % m = c
  · simp only [hnc, hiff.mpr hnc, ite_true]; rw [inv_mul_cancel₀ hm0]
  · have h2 : ¬ (m : ℤ) ∣ (n : ℤ) - c := fun h' => hnc (hiff.mp h')
    simp only [hnc, h2, ite_false, mul_zero]

/-- The sum over a residue class modulo `m`, expanded in characters. -/
theorem ost_class_sum (S : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) {c : ℕ} (hc : c < m) (F : ℕ → ℂ) :
    ∑ n ∈ S.filter (fun n => n % m = c), F n =
      (m : ℂ)⁻¹ * ∑ aa ∈ range m, eR (-((aa : ℝ) * c / m)) *
        ∑ n ∈ S, eR ((aa : ℝ) * n / m) * F n := by
  rw [Finset.sum_filter]
  have : ∀ n ∈ S, (if n % m = c then F n else 0) =
      (m : ℂ)⁻¹ * ∑ aa ∈ range m, eR (-((aa : ℝ) * c / m)) * (eR ((aa : ℝ) * n / m) * F n) := by
    intro n _
    have h := ost_class_indicator hm hc n
    calc (if n % m = c then F n else 0) = (if n % m = c then (1 : ℂ) else 0) * F n := by
          split_ifs <;> simp
      _ = _ := by rw [h, mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl ?_
                  intro aa _; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun aa _ => ?_
  rw [Finset.mul_sum]

/-- The class mean is controlled by the twisted full means. -/
theorem ost_class_mean_le (S : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) {c : ℕ} (hc : c < m) (F : ℕ → ℂ)
    (N : ℝ) (hN : 0 < N) {η : ℝ}
    (hη : ∀ aa < m, ‖(∑ n ∈ S, eR ((aa : ℝ) * n / m) * F n)‖ / N ≤ η) :
    ‖∑ n ∈ S.filter (fun n => n % m = c), F n‖ / N ≤ η := by
  rw [ost_class_sum S hm hc F, norm_mul, norm_inv, Complex.norm_natCast]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ‖∑ aa ∈ range m, eR (-((aa : ℝ) * c / m)) * ∑ n ∈ S, eR ((aa : ℝ) * n / m) * F n‖ ≤
      ∑ aa ∈ range m, η * N := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun aa haa => ?_)
    rw [norm_mul, ost_eR_norm, one_mul]
    have := hη aa (Finset.mem_range.mp haa)
    rwa [div_le_iff₀ hN] at this
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [div_le_iff₀ hN]
  calc (m : ℝ)⁻¹ * ‖∑ aa ∈ range m, eR (-((aa : ℝ) * c / m)) *
        ∑ n ∈ S, eR ((aa : ℝ) * n / m) * F n‖ ≤ (m : ℝ)⁻¹ * (m * (η * N)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = η * N := by field_simp

/-! ## The geometric bound for `U` -/

theorem ost_circleNorm_small {x : ℝ} (hx : |x| < 1 / 2) : circleNorm x = |x| := by
  unfold circleNorm
  rw [UnitAddCircle.norm_eq]
  have : round x = 0 := by
    rw [round_eq_zero_iff]; constructor <;> linarith [abs_lt.mp hx]
  rw [this]; simp

/-- `|∑_{v < Q} e(λv)| ≤ 1/(2|λ|)` for `0 < |λ| < 1/2`. -/
theorem ost_geom_U {Q : ℕ} (hQ : 1 ≤ Q) {lam : ℝ} (h0 : lam ≠ 0) (h1 : |lam| < 1 / 2) :
    ‖∑ v ∈ range Q, eR (lam * v)‖ ≤ 1 / (2 * |lam|) := by
  have hrange : range Q = Icc 0 (Q - 1) := by
    ext v; simp only [mem_range, mem_Icc]; omega
  rw [hrange]
  have hcn := ost_circleNorm_small h1
  have := GelfondSarnak.GRH.linear_sum_Icc_le 0 (Q - 1) lam 0 (by rw [hcn]; exact abs_pos.mpr h0)
  simp only [add_zero] at this
  rw [← hcn]
  refine le_of_eq_of_le ?_ this
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eR_eq_e]

end GelfondSarnak.LocalLaws
