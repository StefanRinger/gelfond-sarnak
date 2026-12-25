import GelfondSarnak.PisotNumeration.CNegLocTree
import GelfondSarnak.PisotNumeration.CLocBand

/-!
# Case (B): the upper labels satisfy the hypotheses of `c:upper-tree`

Paper, c:pisot-local (proof), case (B): "On each upper list, `q_b = A^{b'−b} q_{b'}` for
`b' ≥ b`, also on real inputs. This order gives integral forward maps, with the band norm
required in Lemma c:upper-tree; it uses no inverse on torus points." In case (B) the negative
labels `b = −(r−1)W`, `H_- ≤ r ≤ m`, have `q_b(z) = z A^{−b} q₀`, so on the negative family the
forward maps go from the label of smallest `−b` to the others (`q_b = A^{b'−b} q_{b'}` for
`0 > b' ≥ b`).

* `cneg_band_of_key`: a generic band lemma: forward integral maps `A^n` along an order key
  with `n ≤ log_β N · |ht b' − ht b|`;
* `cneg_upper_band`: the band hypothesis for the two families of case (B) (`cnegFam`);
* `cneg_upper_card`: the number of labels is at most `4 L_b / ε + 40`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A band hypothesis from integral forward maps `A^n` along an order key: if any two labels
`b, b'` of one group and one family with `key b ≤ key b'` satisfy `q_b = A^n q_{b'}` with
`n ≤ log_β N · |ht b' − ht b|`, the label of largest key in a band is a base point. -/
theorem cneg_band_of_key {ι : Type} [Fintype ι] {ng nfam : ℕ} (grp : ι → Fin ng)
    (fam : ι → Fin nfam) (ht : ι → ℝ) (v : ι → Fin (dimP β) → ℝ) (N Q CA Lb : ℝ)
    (hβ1 : 1 < β) (hN0 : 0 < N) (hlogN : 0 < Real.logb β N) (hCA : 0 ≤ CA)
    (hent : ∀ (j : ℕ) (i k : Fin (dimP β)), |((calgA β ^ j) i k : ℝ)| ≤ CA * β ^ j)
    (hht : ∀ b, 0 ≤ ht b ∧ ht b ≤ Lb) (key : ι → ℤ)
    (hstep : ∀ b b', grp b = grp b' → fam b = fam b' → key b ≤ key b' →
      ∃ n : ℕ, (n : ℝ) ≤ Real.logb β N * |ht b' - ht b| ∧
        v b = ((calgA β ^ n).map (fun z : ℤ => (z : ℝ))) *ᵥ v b') :
    CUpBandHypothesis grp fam ht v N Q 0 CA Lb := by
  classical
  have hβ : 0 < β := by linarith
  refine ⟨hht, ?_⟩
  intro γ hγ i φ a
  simp only
  intro ⟨b₁, hb₁⟩
  set S := (Finset.univ : Finset ι).filter
    fun b => grp b = i ∧ fam b = φ ∧ a ≤ ht b ∧ ht b ≤ a + γ / 20 with hS
  have hSne : S.Nonempty := ⟨b₁, by simp [hS, hb₁]⟩
  obtain ⟨b₀, hb₀S, hmax⟩ := Finset.exists_max_image S key hSne
  have hb₀ := (Finset.mem_filter.1 hb₀S).2
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  have hbS : b ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
  obtain ⟨n, hn, hv⟩ := hstep b b₀ (hb.1.trans hb₀.1.symm) (hb.2.1.trans hb₀.2.1.symm)
    (hmax b hbS)
  refine ⟨calgA β ^ n, fun m k => ?_, hv⟩
  refine (hent n m k).trans ?_
  rw [Real.rpow_zero, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hCA
  have hd : |ht b₀ - ht b| ≤ γ / 20 := by
    rw [abs_le]; constructor <;> linarith [hb₀.2.2.1, hb₀.2.2.2, hb.2.2.1, hb.2.2.2]
  have hnle : (n : ℝ) ≤ γ / 20 * Real.logb β N := by
    calc (n : ℝ) ≤ Real.logb β N * |ht b₀ - ht b| := hn
      _ ≤ Real.logb β N * (γ / 20) := mul_le_mul_of_nonneg_left hd hlogN.le
      _ = _ := by ring
  calc β ^ n = β ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ β ^ (γ / 20 * Real.logb β N) := Real.rpow_le_rpow_of_exponent_le hβ1.le hnle
    _ = N ^ (γ / 20) := by
        rw [mul_comm, Real.rpow_mul hβ.le, Real.rpow_logb hβ hβ1.ne' hN0]

/-! ### The labels of case (B) -/

/-- The family of a label: `0` for the positive labels, `1` for the negative labels. -/
def cnegFam {ng n n' : ℕ} : Fin ng × (Fin n ⊕ Fin n') → Fin 2
  | (_, Sum.inl _) => 0
  | (_, Sum.inr _) => 1

/-- The order key of a label: `k` on the positive family, `−k` on the negative family. -/
def cnegKey {ng n n' : ℕ} : Fin ng × (Fin n ⊕ Fin n') → ℤ
  | (_, Sum.inl k) => (k : ℕ)
  | (_, Sum.inr k) => -((k : ℕ) : ℤ)

/-- The normalized logarithmic height of a label: `b / log_β N` for the positive label `b`,
`(−b)/log_β N` for the negative label `b = −(H_- + k − 1)W`. -/
def cnegUpperHt (ε N : ℝ) {ng n n' : ℕ} : Fin ng × (Fin n ⊕ Fin n') → ℝ
  | (_, Sum.inl k) => (clocUpperB (β := β) ε N k : ℝ) / Real.logb β N
  | (_, Sum.inr k) => (((cnegHm β ε N + k - 1) * csampW β ε N : ℕ) : ℝ) / Real.logb β N

/-- `q_{-(j+n)}(1) = A^n q_{-j}(1)`. -/
theorem cneg_upV_shift (j n : ℕ) :
    cnegUpV β (j + n) = ((calgA β ^ n).map (fun z : ℤ => (z : ℝ))) *ᵥ cnegUpV β j := by
  unfold cnegUpV
  rw [add_comm, pow_add, show ((calgA β ^ n * calgA β ^ j).map (fun z : ℤ => (z : ℝ))) =
      (calgA β ^ n).map (fun z : ℤ => (z : ℝ)) * (calgA β ^ j).map (fun z : ℤ => (z : ℝ)) from
    (Int.castRingHom ℝ).mapMatrix.map_mul _ _, ← mulVec_mulVec]

/-- The height bounds of the labels of case (B). -/
theorem cneg_upper_ht (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (sh : CSampLocalShape β)
    (N : ℝ) (hL0 : 0 ≤ sh.Lstar)
    (hsc : 1 ≤ N ∧ 1 ≤ csampW β ε N ∧ (csampW β ε N : ℝ) ≤ ε * Real.logb β N ∧
      Real.logb (csampQ β ε N) N ≤ 2 / ε) (hlogN : 0 < Real.logb β N)
    (b : CNegUpperLabel sh ε N) :
    0 ≤ cnegUpperHt (β := β) ε N b ∧ cnegUpperHt (β := β) ε N b ≤ sh.Lstar + 2 := by
  obtain ⟨i, k | k⟩ := b
  · exact cloc_upper_ht hP hε hε1 sh.Lstar N hL0 hsc hlogN (i, k)
  · obtain ⟨_, hW1, hWr, _⟩ := hsc
    have hW0 : (0 : ℝ) < csampW β ε N := by exact_mod_cast hW1
    have hlogQ := csep_logb_Q hP (ε := ε) (N := N) hW1
    refine ⟨div_nonneg (Nat.cast_nonneg _) hlogN.le, ?_⟩
    simp only [cnegUpperHt]
    rw [div_le_iff₀ hlogN]
    have hk := k.2
    have hkm : cnegHm β ε N + (k : ℕ) - 1 ≤ csampUpperCount β sh.Lstar ε N := by
      unfold cnegUpperCount at hk; omega
    have hm : ((cnegHm β ε N + (k : ℕ) - 1 : ℕ) : ℝ) ≤ csampUpperCount β sh.Lstar ε N := by
      exact_mod_cast hkm
    have hmc : (csampUpperCount β sh.Lstar ε N : ℝ) < sh.Lstar * Real.logb (csampQ β ε N) N + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hL0 (by rw [hlogQ]; positivity))
    rw [hlogQ] at hmc
    have e : sh.Lstar * (Real.logb β N / csampW β ε N) * csampW β ε N =
        sh.Lstar * Real.logb β N := by field_simp
    push_cast
    calc ((cnegHm β ε N + (k : ℕ) - 1 : ℕ) : ℝ) * csampW β ε N
        ≤ (sh.Lstar * (Real.logb β N / csampW β ε N) + 1) * csampW β ε N :=
          mul_le_mul_of_nonneg_right (by linarith) hW0.le
      _ = sh.Lstar * Real.logb β N + csampW β ε N := by rw [add_mul, e]; ring
      _ ≤ sh.Lstar * Real.logb β N + 2 * Real.logb β N := by nlinarith
      _ = (sh.Lstar + 2) * Real.logb β N := by ring

/-- Paper: c:pisot-local (proof), case (B), the band hypothesis of `c:upper-tree` for the
two families of upper labels. -/
theorem cneg_upper_band (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (sh : CSampLocalShape β) (N : ℝ) (hL0 : 0 ≤ sh.Lstar) {CA : ℝ} (hCA : 0 < CA)
    (hent : ∀ (j : ℕ) (i k : Fin (dimP β)), |((calgA β ^ j) i k : ℝ)| ≤ CA * β ^ j)
    (hsc : 1 ≤ N ∧ 1 ≤ csampW β ε N ∧ (csampW β ε N : ℝ) ≤ ε * Real.logb β N ∧
      Real.logb (csampQ β ε N) N ≤ 2 / ε) (hlogN : 0 < Real.logb β N) :
    ∀ Lb : ℝ, sh.Lstar + 2 ≤ Lb →
    CUpBandHypothesis (ι := CNegUpperLabel sh ε N) Prod.fst cnegFam (cnegUpperHt (β := β) ε N)
      (cnegUpperV (β := β) ε N) N (csampQ β ε N) 0 CA Lb := by
  intro Lb hLb
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  refine cneg_band_of_key (β := β) _ _ _ _ N _ CA Lb hβ1 (by linarith [hsc.1]) hlogN hCA.le hent
    (fun b => ⟨(cneg_upper_ht hP hε hε1 sh N hL0 hsc hlogN b).1,
      (cneg_upper_ht hP hε hε1 sh N hL0 hsc hlogN b).2.trans hLb⟩) cnegKey ?_
  rintro ⟨i, k | k⟩ ⟨i', k' | k'⟩ _ hfam hkey
  · -- positive family
    simp only [cnegKey, Nat.cast_le] at hkey
    set n := ((k' : ℕ) - k) * csampW β ε N with hn
    have hB : clocUpperB (β := β) ε N k' = clocUpperB (β := β) ε N k + n := by
      unfold clocUpperB; rw [hn, ← add_mul]; congr 1; omega
    refine ⟨n, le_of_eq ?_, ?_⟩
    · simp only [cnegUpperHt]
      rw [hB, abs_of_nonneg (by
        rw [← sub_div]; push_cast; exact div_nonneg (by simp) hlogN.le)]
      push_cast
      field_simp
      ring
    · show csampPt β ((1 : Fld β) : ℝ) (clocUpperB (β := β) ε N k) 1 =
        _ *ᵥ csampPt β ((1 : Fld β) : ℝ) (clocUpperB (β := β) ε N k') 1
      rw [hB]; exact cloc_csampPt_shift hβ.ne' _ _ n
  · simp [cnegFam] at hfam
  · simp [cnegFam] at hfam
  · -- negative family
    simp only [cnegKey, neg_le_neg_iff, Nat.cast_le] at hkey
    set n := ((k : ℕ) - k') * csampW β ε N with hn
    have hH1 : 1 ≤ cnegHm β ε N := by unfold cnegHm; omega
    have hJ : (cnegHm β ε N + (k : ℕ) - 1) * csampW β ε N =
        (cnegHm β ε N + (k' : ℕ) - 1) * csampW β ε N + n := by
      rw [hn, ← add_mul]; congr 1; omega
    refine ⟨n, le_of_eq ?_, ?_⟩
    · simp only [cnegUpperHt]
      rw [hJ, abs_of_nonpos (by
        rw [← sub_div]; push_cast
        exact div_nonpos_of_nonpos_of_nonneg (by simp) hlogN.le)]
      push_cast
      field_simp
      ring
    · show cnegUpV β ((cnegHm β ε N + (k : ℕ) - 1) * csampW β ε N) =
        _ *ᵥ cnegUpV β ((cnegHm β ε N + (k' : ℕ) - 1) * csampW β ε N)
      rw [hJ]; exact cneg_upV_shift _ _

omit [Fact (IsIntegral ℤ β)] in
/-- The number of labels of case (B) is at most `8 L_*/ε + 6 ≤ 4 L_b/ε + 40`. -/
theorem cneg_upper_card {ε N : ℝ} (hε : 0 < ε) (sh : CSampLocalShape β) (hL0 : 0 ≤ sh.Lstar)
    (hlog0 : 0 ≤ Real.logb (csampQ β ε N) N) (hlog : Real.logb (csampQ β ε N) N ≤ 2 / ε)
    (Lb : ℝ) (hLb : 2 * sh.Lstar ≤ Lb) :
    (Fintype.card (CNegUpperLabel sh ε N) : ℝ) ≤ 4 * Lb / ε + 40 := by
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hng : (sh.ng : ℝ) ≤ 2 := by rcases sh.ng_mem with h | h <;> rw [h] <;> norm_num
  have hm : (csampUpperCount β sh.Lstar ε N : ℝ) < sh.Lstar * Real.logb (csampQ β ε N) N + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hL0 hlog0)
  have h1 : ((clocUpperCount sh ε N : ℕ) : ℝ) ≤ csampUpperCount β sh.Lstar ε N := by
    unfold clocUpperCount; exact_mod_cast Nat.sub_le _ _
  have h1' : ((cnegUpperCount sh ε N : ℕ) : ℝ) ≤ csampUpperCount β sh.Lstar ε N + 1 := by
    unfold cnegUpperCount; exact_mod_cast Nat.sub_le _ _
  have h2 : sh.Lstar * Real.logb (csampQ β ε N) N ≤ sh.Lstar * (2 / ε) :=
    mul_le_mul_of_nonneg_left hlog hL0
  have e : 4 * Lb / ε = 2 * (Lb * (2 / ε)) := by ring
  have h3 : 2 * (sh.Lstar * (2 / ε)) ≤ Lb * (2 / ε) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLb (by positivity)
  push_cast
  have hx : 0 ≤ ((clocUpperCount sh ε N : ℕ) : ℝ) + (cnegUpperCount sh ε N : ℕ) := by positivity
  have hLb0 : 0 ≤ sh.Lstar * (2 / ε) := by positivity
  nlinarith

end GelfondSarnak.PisotNumeration
