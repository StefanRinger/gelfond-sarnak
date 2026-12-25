import GelfondSarnak.PisotNumeration.CSmp4Affine
import GelfondSarnak.PisotNumeration.CSmp3Mass
import GelfondSarnak.PisotNumeration.CSmp3Chain

/-!
# Scale facts and atoms of the data measure

Paper, proof of Proposition `c:arithmetic-sampling`: "`D_* ≤ N^2` eventually", and the
translation bounds "`D_* ≤ N^2`, `T ≤ N`".

* `csmp4_DT_le`: `1 ≤ T = ⌈Q^{F_2}⌉ ≤ N` and `D_* = B_p L_0 N_β^{M_0} ≤ N^2` for large `N`;
* `csmp4WI`, `csmp4WII`: the Type I and Type II row weights with the parameters
  `A = A_2`, as functions of `(y, u) ∈ ℤ²`;
* atoms: membership, positive mass forces a nonzero weight, `#J_g ≤ L`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling. `1 ≤ T ≤ N` and `D_* ≤ N²` for large `N`. -/
theorem csmp4_DT_le (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * csampF2 β ≤ 1 / 2) (hε1 : ε ≤ 1 / 100) (Bp : ℕ) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      1 ≤ csampT β ε N ∧ (csampT β ε N : ℝ) ≤ N ∧
      ((Bp * (calgL0 c * calgNβ β ^ csampM0 β ε N) : ℕ) : ℝ) ≤ N ^ 2 ∧
      1 < csampQ β ε N ∧ csampQ β ε N ≤ N ^ ε := by
  have hβ1 : 1 < β := hP.2.1
  obtain ⟨N₁, hN₁1, hpow⟩ := csmp3_pow_facts hP hε 0
  have ev := (eventually_ge_atTop N₁).and <|
    (csamp_ev_mul_le (2 * (Bp * calgL0 c : ℕ)) (p := 1 + 3 * ε) (q := 2) (by linarith)).and
    (csamp_ev_mul_le 2 (p := ε * csampF2 β) (q := 1) (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨hNN₁, e1, e2⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, -, -, -, hQ1, hQN, hM0⟩ := hpow N hNN₁
  have hQ3 : csampQ β ε N ^ 3 ≤ N ^ (3 * ε) := by
    calc csampQ β ε N ^ 3 ≤ (N ^ ε) ^ 3 := pow_le_pow_left₀ (by linarith) hQN 3
      _ = N ^ (3 * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have hβM : β ^ csampM0 β ε N ≤ N ^ (1 + 3 * ε) := by
    calc β ^ csampM0 β ε N ≤ N * csampQ β ε N ^ 3 := hM0
      _ ≤ N * N ^ (3 * ε) := mul_le_mul_of_nonneg_left hQ3 hN0.le
      _ = N ^ (1 + 3 * ε) := by rw [← Real.rpow_one_add' hN0.le (by linarith)]
  have hT : (csampT β ε N : ℝ) ≤ N := by
    have := csmp3_T_le (β := β) hN0 hQ1 hQN
    rw [Real.rpow_one] at e2
    linarith
  have hT1 : 1 ≤ csampT β ε N := by
    unfold csampT
    have : (1 : ℝ) ≤ csampQ β ε N ^ csampF2 β := one_le_pow₀ hQ1.le
    exact Nat.ceil_pos.mpr (by linarith)
  refine ⟨hT1, hT, ?_, hQ1, hQN⟩
  have hNβ := csep_Nbeta_lt hP hd
  have h1 : ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N ≤ β ^ csampM0 β ε N :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hNβ.le _
  have h2 : ((Bp * (calgL0 c * calgNβ β ^ csampM0 β ε N) : ℕ) : ℝ) =
      ((Bp * calgL0 c : ℕ) : ℝ) * ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N := by
    push_cast; ring
  rw [h2]
  have h3 : ((Bp * calgL0 c : ℕ) : ℝ) * ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N ≤
      ((Bp * calgL0 c : ℕ) : ℝ) * N ^ (1 + 3 * ε) :=
    mul_le_mul_of_nonneg_left (h1.trans hβM) (Nat.cast_nonneg _)
  have h4 : N ^ (2 : ℝ) = N ^ 2 := Real.rpow_natCast N 2
  have h5 : 0 ≤ ((Bp * calgL0 c : ℕ) : ℝ) * N ^ (1 + 3 * ε) := by positivity
  rw [← h4]
  have : 2 * ((Bp * calgL0 c : ℕ) : ℝ) * N ^ (1 + 3 * ε) ≤ N ^ (2 : ℝ) := e1
  linarith

variable (β) in
/-- The Type I row weight `𝒲(y,u)` (one group, multiplier one, `lset = {s}`, `A = A_2`). -/
def csmp4WI (s : ℕ) (N : ℝ) (y u : ℤ) : ℝ :=
  csampRowWeight 1 (dimP β - 1) s {s} 1 N (csmp3A2 β s) (csampAlpha β) (fun _ => (1 : ℤ))
    (y : ℝ) u

variable (β) in
/-- The Type II row weight `𝒲(y,u)` (two groups, multipliers `mm`, `lset = [1, s]`,
`A = A_2`). -/
def csmp4WII (s : ℕ) (N : ℝ) (mm : Fin 2 → ℤ) (y u : ℤ) : ℝ :=
  csampRowWeight 2 (dimP β - 1) s (Finset.Icc 1 s) 1 N (csmp3A2 β s) (csampAlpha β) mm
    (y : ℝ) u

theorem csmp4WI_nonneg {s : ℕ} {N : ℝ} (hN : 0 < N) (y u : ℤ) : 0 ≤ csmp4WI β s N y u :=
  csampWeight_nonneg one_pos hN _ _ _ _

theorem csmp4WII_nonneg {s : ℕ} {N : ℝ} (hN : 0 < N) (mm : Fin 2 → ℤ) (y u : ℤ) :
    0 ≤ csmp4WII β s N mm y u :=
  csampWeight_nonneg one_pos hN _ _ _ _

/-- The atom of an index lies in `J_g × [1, U]`. -/
theorem csmp4_atom_mem (Jg : Finset ℤ) (U : ℕ) (ι : Fin (csmp2Atoms Jg U).card) :
    (csmp2Atom Jg U ι).1.1 ∈ Jg ∧ 1 ≤ (csmp2Atom Jg U ι).1.2 ∧
      (csmp2Atom Jg U ι).1.2 ≤ U := by
  have h := (csmp2Atom Jg U ι).2
  unfold csmp2Atoms at h
  rw [Finset.mem_product, Finset.mem_Icc] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- An atom of positive mass has nonzero weight. -/
theorem csmp4_mass_pos {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (Jg : Finset ℤ) (U : ℕ)
    (Y : ℝ) (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    (ι : Fin (csmp2Data pp Jg U Y hY w hw).count)
    (h : 0 < (csmp2Data pp Jg U Y hY w hw).mass ι) :
    w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 ≠ 0 := by
  intro h0
  change 0 < w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) at h
  rw [h0, zero_div] at h
  exact lt_irrefl _ h

theorem csmp4_Jg_card (A₀ : ℤ) (L : ℕ) (bad : Finset ℤ) : (csmp3Jg A₀ L bad).card ≤ L := by
  unfold csmp3Jg
  refine Finset.card_image_le.trans ?_
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_range]

/-- Pull a hypothesis inside an eventual statement. -/
theorem csmp4_ex_imp {p : Prop} {Q : ℝ → Prop} (h : p → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → Q N) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → p → Q N := by
  by_cases hp : p
  · obtain ⟨N₀, hN₀⟩ := h hp
    exact ⟨N₀, fun N hN _ => hN₀ N hN⟩
  · exact ⟨0, fun _ _ h' => absurd h' hp⟩

/-- The additive constant of the offset domination: `2⌊N²⌋/Y ≤ C₁ Q^{−1}` once `2N³ ≤ Y`. -/
theorem csmp4_C1_cond {N Y Q ε C₁ : ℝ} (hN1 : 1 ≤ N) (hY : 2 * N ^ (3 : ℝ) ≤ Y)
    (hQ0 : 0 < Q) (hQ : Q ≤ N ^ ε) (hε1 : ε ≤ 1) (hC1 : 1 ≤ C₁) :
    2 * (⌊N ^ 2⌋₊ : ℝ) / Y ≤ C₁ * Q ^ (-1 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hN3 : N ^ (3 : ℝ) = N ^ 2 * N := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [hN3] at hY
  have hY0 : 0 < Y := by nlinarith [pow_pos hN0 2]
  have h1 : 2 * (⌊N ^ 2⌋₊ : ℝ) / Y ≤ N⁻¹ := by
    rw [div_le_iff₀ hY0]
    have := Nat.floor_le (pow_nonneg hN0.le 2)
    have h2 : N⁻¹ * (2 * N ^ 2 * N) = 2 * N ^ 2 := by field_simp
    nlinarith [inv_pos.mpr hN0]
  have h2 : N⁻¹ ≤ Q ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    have : Q ≤ N := hQ.trans (by
      calc N ^ ε ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hε1
        _ = N := Real.rpow_one N)
    exact inv_anti₀ hQ0 this
  have h3 : Q ^ (-1 : ℝ) ≤ C₁ * Q ^ (-1 : ℝ) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hQ0.le _) hC1
  linarith

/-- `K_0 ≥ 2` (from the threshold inequality of the row law). -/
theorem csmp4_two_le_K {d A B s K : ℕ}
    (hK : 10 ^ 6 * (d - 1 + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) : 2 ≤ K := by
  have h1 : 1 ≤ d - 1 + 1 := by omega
  have h2 : 1 ≤ A + B + s + 1 := by omega
  have h3 : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h4 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  calc 2 ≤ 10 ^ 6 * 1 * 1 * 1 * 1 := by norm_num
    _ ≤ 10 ^ 6 * (d - 1 + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s := by gcongr
    _ ≤ K := hK

/-- `N² ≤ N^{K^{11}}` for `K ≥ 2`, `N ≥ 1`. -/
theorem csmp4_sq_le_pow {N : ℝ} (hN : 1 ≤ N) {K : ℕ} (hK : 2 ≤ K) :
    N ^ (2 : ℝ) ≤ N ^ ((K : ℝ) ^ 11) := by
  refine Real.rpow_le_rpow_of_exponent_le hN ?_
  have : (2 : ℝ) ≤ K := by exact_mod_cast hK
  calc (2 : ℝ) ≤ K := this
    _ = (K : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (K : ℝ) ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)

end GelfondSarnak.PisotNumeration
