import GelfondSarnak.PisotNumeration.COstSStatement
import GelfondSarnak.PisotNumeration.COstBasic
import GelfondSarnak.PisotNumeration.CSmp3Mass
import GelfondSarnak.PisotNumeration.CSmp2Datum

/-!
# Ostrowski sampling: the row vector, the weighted translation and the data measure

Paper, proof of Proposition `c:ostrowski-sampling`, with Table `c:row-parameter-table`, row
"Ostrowski": `r = 1`, the row vector `α`, the Liouville bound `‖kα‖ ≫ |k|^{-1}`
(c:ostrowski-detection, `cost_dioph`), the rows `ℬ_1 = {α y^ρ}`, `ℬ_2 = {α m_i^l y^ρ}`, the
weighted translation `c:weighted-translation` and the data measure on the atoms `(y, u)`.

Deviation: the paper uses the row vector `α' = α/s!` and the step `D_* = 1`. We use the row
vector `α` itself and the step factor `D_* = B_p`, the common denominator of `P`
(`B_p P = ∑ a_l X^l`); then the expansion of the affine test has integral coefficients in the
rows `α m_i^l y^ρ u^k` exactly as in the Pisot case (`csmp2_expand` with `E = 1`). The
translation bounds `D_* ≤ N²`, `T ≤ N` of the table hold as before.

* `costsAlpha a`: the row vector `α ∈ ℝ^1`; `costs_liouville`: `‖kα‖ ‖k‖ ≥ 1/(4(A+1))`;
* `costs_typeI_translation`, `costs_typeII_translation`: c:row-independence and
  c:weighted-translation for the Ostrowski rows;
* `COstSPoly`, `costsDatum`, `costsData`: the datum of an atom `(y, u)` and the data measure;
* sums over the data, total mass, restriction (deleting atoms) and the empty data measure.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Polynomial

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### The row vector and the Liouville bound -/

/-- The row vector `α ∈ ℝ^1` of Table c:row-parameter-table, row "Ostrowski". -/
def costsAlpha (a : ℕ → ℕ) : Fin 1 → ℝ := fun _ => alpha a

/-- Paper: c:ostrowski-sampling, "`α'` has the required Diophantine bound": the Liouville
bound `‖k α‖ ‖k‖ ≥ 1/(4(A+1))` from bounded partial quotients (c:ostrowski-detection). -/
theorem costs_liouville (hb : Bounded a A) :
    ∀ k : Fin 1 → ℤ, k ≠ 0 →
      1 / (4 * ((A : ℝ) + 1)) ≤ circleNorm (∑ c, (k c : ℝ) * costsAlpha a c) * ‖k‖ ^ 1 := by
  intro k hk
  have hk0 : k 0 ≠ 0 := by
    intro h0; apply hk; funext c; rw [Fin.fin_one_eq_zero c, h0]; rfl
  rw [Fin.sum_univ_one, pow_one, circleNorm_eq_abs_sub_round]
  have hd := cost_dioph hb (k 0) hk0 (round ((k 0 : ℝ) * costsAlpha a 0))
  have hkn : |((k 0 : ℤ) : ℝ)| ≤ ‖k‖ := by
    have := norm_le_pi_norm k 0
    rwa [Int.norm_eq_abs] at this
  have hpos : (0 : ℝ) < |((k 0 : ℤ) : ℝ)| := by
    rw [abs_pos]; exact_mod_cast hk0
  have hA : (0 : ℝ) < 4 * ((A : ℝ) + 1) := by positivity
  have h1 : 1 / (4 * ((A : ℝ) + 1)) ≤
      |(k 0 : ℝ) * alpha a - round ((k 0 : ℝ) * costsAlpha a 0)| * |((k 0 : ℤ) : ℝ)| := by
    rw [div_le_iff₀ hA]
    rw [div_le_iff₀ (by positivity)] at hd
    nlinarith
  calc 1 / (4 * ((A : ℝ) + 1)) ≤ _ := h1
    _ ≤ |(k 0 : ℝ) * costsAlpha a 0 - round ((k 0 : ℝ) * costsAlpha a 0)| * ‖k‖ :=
        mul_le_mul_of_nonneg_left hkn (abs_nonneg _)

/-! ### Row independence and the weighted translation -/

open Classical in
/-- Paper: c:row-independence and c:weighted-translation combined, Type I, Ostrowski row. -/
theorem costs_typeI_translation (hb : Bounded a A) (Ar B K s : ℕ) (hA : 20 ≤ Ar)
    (hs : 1 ≤ s) (hK : 10 ^ 6 * (1 + 1) * (Ar + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K)
    {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ),
      N ^ ((K : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∀ U T D : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → 1 ≤ T → 1 ≤ D → (D : ℝ) ≤ N ^ 2 → (T : ℝ) ≤ N →
        N ^ (K : ℝ) * (N ^ 2 + D * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (K : ℝ))) ∧
        (∀ n < L, A₀ + n ∉ bad →
          CSampRowIndep 1 1 s {s} (costsAlpha a) (fun _ => (1 : ℤ)) N K ((A₀ + n : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T D
                  (fun u => csampRowWeight 1 1 s {s} 1 N Ar (costsAlpha a)
                    (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) F (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
            cupRealMean U (fun u => csampRowWeight 1 1 s {s} 1 N Ar (costsAlpha a)
              (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, -, htr⟩ := csmp2_translation_of_count 1 Ar B K s hA hs hK hCt
  have hK' : 10 ^ 6 * (1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K := by
    refine le_trans ?_ hK
    calc 10 ^ 6 * (1 + 1) * (s + 1) ^ 3 * 4 ^ s =
        10 ^ 6 * (1 + 1) * 1 * (s + 1) ^ 3 * 4 ^ s := by ring
      _ ≤ 10 ^ 6 * (1 + 1) * (Ar + B + s + 1) * (s + 1) ^ 3 * 4 ^ s := by
          gcongr; omega
  obtain ⟨N₂, hind⟩ := csamp_row_independence_typeI 1 s K hs hK' (costsAlpha a)
    (by positivity : (0 : ℝ) < 1 / (4 * ((A : ℝ) + 1))) (costs_liouville hb)
  refine ⟨C, max N₁ N₂, hC, fun N hN Y A₀ L hLN hLY U T D hU hT hD hDN hTN hbud => ?_⟩
  have hcount := hind N (le_of_max_le_right hN) L hLN A₀
  exact htr N (le_of_max_le_left hN) 1 (by norm_num) {s} (costsAlpha a) (fun _ => (1 : ℤ)) Y A₀ L
    hLY hcount U T D hU hT hD hDN hTN hbud

open Classical in
/-- Paper: c:row-independence and c:weighted-translation combined, Type II, Ostrowski row: for
`M ≥ N^{K^{11}}` all but `M² N^{−10K}` of the pairs `(n₁, n₂) ∈ [0, M)²` (multipliers
`m_i = B_m + n_i`) are good, and at a good pair every interval `[A₀, A₀ + L)` with
`N^{K^{11}} ≤ L ≤ Y` has an exceptional set of at most `Y N^{−10K}` integers off which the rows
`ℬ_2` are independent and the weighted translation holds. -/
theorem costs_typeII_translation (hb : Bounded a A) (Ar B K s : ℕ) (hA : 20 ≤ Ar)
    (hs : 1 ≤ s) (hK : 10 ^ 6 * (1 + 1) * (Ar + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K)
    {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ ((K : ℝ) ^ 11) ≤ M → ∀ Bm : ℤ,
      ∃ good : Finset (ℕ × ℕ), good ⊆ Finset.range M ×ˢ Finset.range M ∧
        (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(10 * (K : ℝ))) ∧
      ∀ n ∈ good, ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ), N ^ ((K : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∀ U T D : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → 1 ≤ T → 1 ≤ D → (D : ℝ) ≤ N ^ 2 → (T : ℝ) ≤ N →
        N ^ (K : ℝ) * (N ^ 2 + D * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (K : ℝ))) ∧
        (∀ n' < L, A₀ + n' ∉ bad →
          CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha a) (csmp2Mult Bm n) N K
            ((A₀ + n' : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T D
                  (fun u => csampRowWeight 2 1 s (Finset.Icc 1 s) 1 N Ar (costsAlpha a)
                    (csmp2Mult Bm n) ((A₀ + n' : ℤ) : ℝ) u) F (A₀ + n')‖ ≤ C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
            cupRealMean U (fun u => csampRowWeight 2 1 s (Finset.Icc 1 s) 1 N Ar
              (costsAlpha a) (csmp2Mult Bm n) ((A₀ + n' : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, -, htr⟩ := csmp2_translation_of_count 1 Ar B K s hA hs hK hCt
  have hK' : 10 ^ 6 * (1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K := by
    refine le_trans ?_ hK
    calc 10 ^ 6 * (1 + 1) * (s + 1) ^ 3 * 4 ^ s =
        10 ^ 6 * (1 + 1) * 1 * (s + 1) ^ 3 * 4 ^ s := by ring
      _ ≤ 10 ^ 6 * (1 + 1) * (Ar + B + s + 1) * (s + 1) ^ 3 * 4 ^ s := by
          gcongr; omega
  obtain ⟨N₂, hind⟩ := csmp2_row_independence_typeII 1 s K hs hK' (costsAlpha a)
    (by positivity : (0 : ℝ) < 1 / (4 * ((A : ℝ) + 1))) (costs_liouville hb)
  refine ⟨C, max N₁ N₂, hC, fun N hN M hM Bm => ?_⟩
  set sq := Finset.range M ×ˢ Finset.range M
  refine ⟨sq.filter (fun n => ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      (((Finset.range L).filter (fun n' : ℕ =>
        ¬ CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha a)
          (csmp2Mult Bm n) N K ((A₀ + n' : ℤ) : ℝ))).card : ℝ) ≤
        L * N ^ (-(10 * (K : ℝ)))), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← Finset.filter_not]
    exact hind N (le_of_max_le_right hN) M hM Bm
  · intro n hn Y A₀ L hLN hLY U T D hU hT hD hDN hTN hbud
    have hcount := (Finset.mem_filter.mp hn).2 L hLN A₀
    exact htr N (le_of_max_le_left hN) 2 le_rfl (Finset.Icc 1 s) (costsAlpha a)
      (csmp2Mult Bm n) Y A₀ L hLY hcount U T D hU hT hD hDN hTN hbud

/-! ### The datum of an atom -/

/-- The parameters of the polynomial sampling which do not depend on the sample point:
`B_p P = ∑_{l ≤ s} a_l X^l` (`a_s ≠ 0`, coefficients `cf`), the copies `jj`, the shifts `bsh`
and the multipliers `mm` (nonzero). -/
structure COstSPoly (sh : COstLShape) where
  cf : ℕ → ℤ
  Bp : ℕ
  Bp_pos : Bp ≠ 0
  lead_ne : cf sh.s ≠ 0
  jj : Fin sh.nS → ℕ
  bsh : ℕ → ℕ
  mm : Fin sh.ng → ℤ
  mm_ne : ∀ i, mm i ≠ 0

/-- Paper: c:ostrowski-sampling. The datum of c:ostrowski-local at the sample point `y` and
the step parameter `u ≥ 1`: `R_ij(z) = P(m_i(y+z) + j) + b_j`, `C_i = A_0 m_i^s`,
`u_0 = B_p u`, `v_i = s a_s m_i^s y^{s−1} u α`. -/
def costsDatum (a : ℕ → ℕ) {sh : COstLShape} (pp : COstSPoly sh) (y : ℤ) (u : ℕ) (hu : 1 ≤ u) :
    COstLDatum sh where
  P i j := csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y
  lead i := (pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s
  degree_eq i j := (csmp2PolyX_natDegree sh.s_pos pp.Bp_pos pp.lead_ne (pp.mm_ne i) _ _ y).1
  lead_eq i j := (csmp2PolyX_natDegree sh.s_pos pp.Bp_pos pp.lead_ne (pp.mm_ne i) _ _ y).2
  step := pp.Bp * u
  step_pos := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero pp.Bp_pos (by omega))
  vel i := (sh.s : ℝ) * pp.cf sh.s * (pp.mm i : ℝ) ^ sh.s * (y : ℝ) ^ (sh.s - 1) * u * alpha a

/-- Paper: c:ostrowski-sampling. The data measure on the atoms `(y, u) ∈ J_g × [1, U]`, with
masses `w(y,u)/(YU)`. -/
def costsData (a : ℕ → ℕ) {sh : COstLShape} (pp : COstSPoly sh) (Jg : Finset ℤ) (U : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) : COstLData sh where
  count := (csmp2Atoms Jg U).card
  mass ι := w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U)
  mass_nonneg ι := div_nonneg (hw _ _) (by positivity)
  datum ι := costsDatum a pp (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2
    (csmp2Atoms_u (csmp2Atom Jg U ι))

section data

variable {sh : COstLShape} (pp : COstSPoly sh) (Jg : Finset ℤ) (U : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
  (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)

/-- `∑_ι mass_ι G(ι) = Y^{−1} ∑_{y ∈ J_g} 𝔼_{u∈[U]} w(y,u) G(y,u)`. -/
theorem costsData_sum (G : ℤ × ℕ → ℝ) :
    ∑ ι, (costsData a pp Jg U Y hY w hw).mass ι * G (csmp2Atom Jg U ι).1 =
      Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => w y u * G (y, u.toNat)) := by
  have h := csmp2_sum_atoms Jg U (fun p => w p.1 p.2 / (Y * U) * G p)
  simp only at h
  change ∑ ι, w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) *
    G (csmp2Atom Jg U ι).1 = _
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold cupRealMean
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Int.toNat_natCast]
  rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_inv]
  ring

/-- Complex sums over the data indices are sums over the atoms. -/
theorem costs_data_sum (H : ℤ × ℕ → ℂ) :
    ∑ ι, ((costsData a pp Jg U Y hY w hw).mass ι : ℂ) * H (csmp2Atom Jg U ι).1 =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, cupMean U (fun u => (w y u : ℂ) * H (y, u.toNat)) := by
  have h := csmp2_sum_atoms Jg U (fun p => ((w p.1 p.2 / (Y * U) : ℝ) : ℂ) * H p)
  simp only at h
  change ∑ ι, ((w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) : ℝ) : ℂ) *
    H (csmp2Atom Jg U ι).1 = _
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold cupMean
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Int.toNat_natCast]
  push_cast
  ring

/-- The total mass of the data measure. -/
theorem costs_data_mass :
    ∑ ι, (costsData a pp Jg U Y hY w hw).mass ι = Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (w y) := by
  have h := costsData_sum (a := a) pp Jg U Y hY w hw (fun _ => 1)
  simp only [mul_one] at h
  rw [h]

/-- Paper: c:ostrowski-sampling, total mass at most two. -/
theorem costs_mass_le_two (A₀ : ℤ) (L : ℕ) (bad : Finset ℤ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u)
    (h2 : Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
      cupRealMean U (w (A₀ + n)) ≤ 2) :
    ∑ ι, (costsData a pp (csmp3Jg A₀ L bad) U Y hY w hw).mass ι ≤ 2 := by
  rw [costs_data_mass, csmp3Jg_sum]
  exact h2

/-- The atom of an index lies in `J_g × [1, U]`. -/
theorem costs_atom_mem (ι : Fin (csmp2Atoms Jg U).card) :
    (csmp2Atom Jg U ι).1.1 ∈ Jg ∧ 1 ≤ (csmp2Atom Jg U ι).1.2 ∧ (csmp2Atom Jg U ι).1.2 ≤ U := by
  have h := (csmp2Atom Jg U ι).2
  unfold csmp2Atoms at h
  rw [Finset.mem_product, Finset.mem_Icc] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- An atom of positive mass has a nonzero weight. -/
theorem costs_mass_pos (ι : Fin (costsData a pp Jg U Y hY w hw).count)
    (hι : 0 < (costsData a pp Jg U Y hY w hw).mass ι) :
    w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 ≠ 0 := by
  intro h0
  change 0 < w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) at hι
  rw [h0, zero_div] at hι
  exact lt_irrefl 0 hι

end data

/-! ### Restricted and empty data -/

/-- The data measure with the masses of the atoms outside `keep` set to zero. -/
def costsRestrict {sh : COstLShape} (data : COstLData sh) (keep : Fin data.count → Prop)
    [DecidablePred keep] : COstLData sh where
  count := data.count
  mass ι := if keep ι then data.mass ι else 0
  mass_nonneg ι := by split_ifs; exacts [data.mass_nonneg ι, le_rfl]
  datum := data.datum

theorem costs_restrict_mass_le {sh : COstLShape} (data : COstLData sh)
    (keep : Fin data.count → Prop) [DecidablePred keep] (ι : Fin data.count) :
    (costsRestrict data keep).mass ι ≤ data.mass ι := by
  change (if keep ι then data.mass ι else 0) ≤ data.mass ι
  split_ifs; exacts [le_rfl, data.mass_nonneg ι]

theorem costs_restrict_pos {sh : COstLShape} (data : COstLData sh)
    (keep : Fin data.count → Prop) [DecidablePred keep] (ι : Fin data.count)
    (h : 0 < (costsRestrict data keep).mass ι) : 0 < data.mass ι :=
  lt_of_lt_of_le h (costs_restrict_mass_le data keep ι)

/-- Deleting atoms keeps the four tests of c:ostrowski-local. -/
theorem costs_olh_restrict {sh : COstLShape} {ε N : ℝ} {data : COstLData sh}
    (h : OstrowskiLocalHypotheses a sh ε N data) (keep : Fin data.count → Prop)
    [DecidablePred keep] : OstrowskiLocalHypotheses a sh ε N (costsRestrict data keep) where
  mass_le := (Finset.sum_le_sum fun ι _ => costs_restrict_mass_le data keep ι).trans h.mass_le
  root ι hι := h.root ι (costs_restrict_pos data keep ι hι)
  affine ι hι := h.affine ι (costs_restrict_pos data keep ι hι)
  dir := by
    obtain ⟨bad, hbad, hgood⟩ := h.dir
    exact ⟨bad, (Finset.sum_le_sum fun ι _ => costs_restrict_mass_le data keep ι).trans hbad,
      fun ι hι hnb => hgood ι (costs_restrict_pos data keep ι hι) hnb⟩
  offset j hj b ℓ h0 h1 := by
    refine le_trans ?_ (h.offset j hj b ℓ h0 h1)
    unfold costlOffsetMass
    refine Finset.sum_le_sum fun ι _ => mul_le_mul_of_nonneg_right
      (costs_restrict_mass_le data keep ι) ?_
    unfold cupRealMean
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
    beta_reduce
    split_ifs <;> norm_num

/-- The empty data measure. -/
def costsEmpty (sh : COstLShape) : COstLData sh where
  count := 0
  mass := Fin.elim0
  mass_nonneg := fun ι => ι.elim0
  datum := Fin.elim0

/-- The empty data measure satisfies the four tests (nonnegative constants). -/
theorem costs_olh_empty (sh : COstLShape) (ε N : ℝ) (hmB : 0 ≤ sh.massBound)
    (hsl : 0 ≤ sh.slopeBound) (hC₁ : 0 ≤ sh.C₁) (hQ : 0 < costlQ ε N) :
    OstrowskiLocalHypotheses a sh ε N (costsEmpty sh) where
  mass_le := by simp only [costsEmpty, Finset.univ_eq_empty, Finset.sum_empty]; exact hmB
  root ι := ι.elim0
  affine ι := ι.elim0
  dir := ⟨∅, by
    simp only [Finset.sum_empty]
    exact mul_nonneg hsl (Real.rpow_nonneg hQ.le _), fun ι => ι.elim0⟩
  offset j _ b ℓ h0 _ := by
    unfold costlOffsetMass
    simp only [costsEmpty, Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg hC₁ (add_nonneg h0 (Real.rpow_nonneg hQ.le _))

end GelfondSarnak.PisotNumeration.COst
