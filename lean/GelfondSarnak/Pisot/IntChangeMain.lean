import GelfondSarnak.Pisot.IntChangeAvg
import GelfondSarnak.Pisot.SuccessCount
import GelfondSarnak.Pisot.OrbitApprox
import GelfondSarnak.Pisot.CommonUpper
import GelfondSarnak.Pisot.ResetBox

/-!
# Proposition `d:pisot-integer-change` from Lemma `d:pisot-trial` (Appendix E)

`pisotIntegerChange_of`: the weak finiteness property and the integer form of Lemma
`d:pisot-trial` (`PisotTrial`) give `PisotIntegerChange`.

The proof follows Appendix E: fix `s` groups of `T` separated centers `a_j + C₀` (independent of
`N`); at the inputs `n` outside an exceptional set of proportion `O(η)` (no reset below the
centers, no common upper word, a remainder near `0` or a cap, a group without a successful trial)
every center carries a band pair in its class, and the changed inputs
`n'_ω = n + Σ_j Tr(β^{a_j} δ_j(ω_j))` (`ω` the cycle powers) have the chain words of the cycled
classes (`avg_pair_change_le`); `n ↦ n'_ω` is injective on the good inputs (the bands of `n'_ω`
determine the classes and the base pairs, `eq_of_cyc_eq`), and averaging over `ω`
(`norm_sum_le_avg_changes`) gives the bound `(1 − ε₁')^s` per good input.

Constants: the number of word pairs of length `2C₀` is finite (`wordsOfLen`), so one cycle length
`P` (a common multiple of the class sizes) and uniform trace and shift bounds serve all inputs.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata Finset Filter

noncomputable section

variable {β : ℝ}

/-- All words of length `n`. -/
def wordsOfLen (β : ℝ) (n : ℕ) : Finset (List (Dig β)) :=
  (univ : Finset (Fin n → Dig β)).image List.ofFn

theorem mem_wordsOfLen {n : ℕ} {l : List (Dig β)} (h : l.length = n) : l ∈ wordsOfLen β n := by
  refine Finset.mem_image.2 ⟨fun i => l[(i : ℕ)]'(by omega), Finset.mem_univ _, ?_⟩
  exact List.ext_getElem (by simp [h]) fun k h1 h2 => by simp

theorem length_bandAt (x : ℝ) (a C₀ : ℕ) : (bandAt β x a C₀).length = 2 * C₀ := by
  simp [bandAt, toLetters, digitsLF]

theorem bandWord_eq (y : ℝ) (a C₀ : ℕ) : bandWord β y (a + C₀) C₀ = bandAt β y a C₀ := by
  simp [bandWord, bandAt]

theorem eq_of_cyc_eq {α : Type} [DecidableEq α] (cls : α → Finset α) (h1 : ∀ w, w ∈ cls w)
    (h2 : ∀ w w', w' ∈ cls w → cls w' = cls w) {w₁ w₂ : α} {c : ℕ}
    (h : cyc (cls w₁) w₁ c = cyc (cls w₂) w₂ c) : w₁ = w₂ := by
  have e1 : uncyc (cls (cyc (cls w₁) w₁ c)) (cyc (cls w₁) w₁ c) c = w₁ := by
    rw [h2 _ _ (cyc_mem (h1 w₁) c)]; exact uncyc_cyc (h1 w₁) c
  have e2 : uncyc (cls (cyc (cls w₂) w₂ c)) (cyc (cls w₂) w₂ c) c = w₂ := by
    rw [h2 _ _ (cyc_mem (h1 w₂) c)]; exact uncyc_cyc (h1 w₂) c
  rw [← e1, ← e2, h]

/-- Bounded integer shifts of `n ≥ mD`. -/
theorem toNat_shift {m : ℕ} (n D : ℕ) (f : Fin m → ℤ) (hf : ∀ j, (f j).natAbs ≤ D)
    (hn : m * D ≤ n) :
    ((((n : ℤ) + ∑ j, f j).toNat : ℕ) : ℤ) = n + ∑ j, f j ∧
      ((n : ℤ) + ∑ j, f j).toNat ≤ n + m * D := by
  have h1 : ∀ j, -(D : ℤ) ≤ f j ∧ f j ≤ D := fun j =>
    abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast hf j)
  have hs1 : ∑ j, f j ≤ ∑ _j : Fin m, (D : ℤ) := Finset.sum_le_sum fun j _ => (h1 j).2
  have hs2 : ∑ _j : Fin m, (-(D : ℤ)) ≤ ∑ j, f j := Finset.sum_le_sum fun j _ => (h1 j).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg] at hs1 hs2
  have hn' : ((m * D : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have h0 : 0 ≤ (n : ℤ) + ∑ j, f j := by linarith
  refine ⟨Int.toNat_of_nonneg h0, ?_⟩
  have h2 : ((((n : ℤ) + ∑ j, f j).toNat : ℕ) : ℤ) ≤ ((n + m * D : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg h0]; push_cast; linarith
  exact_mod_cast h2

theorem trace_err_le {m : ℕ} {ρ₀ C : ℝ} (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ < 1) (hC : 0 ≤ C)
    (e : Fin m → ℝ) (k : Fin m → ℕ) (A1 : ℕ) (hk : ∀ j, A1 ≤ k j)
    (he : ∀ j, |e j| ≤ C * ρ₀ ^ k j) (c : ℝ) (hc : 0 ≤ c) :
    |c * ∑ j, e j| ≤ c * m * C * ρ₀ ^ A1 := by
  rw [abs_mul, abs_of_nonneg hc]
  have h1 : |∑ j, e j| ≤ ∑ _j : Fin m, C * ρ₀ ^ A1 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (he j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (hk j)) hC))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc c * |∑ j, e j| ≤ c * (m * (C * ρ₀ ^ A1)) := mul_le_mul_of_nonneg_left h1 hc
    _ = c * m * C * ρ₀ ^ A1 := by ring

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

theorem dlt_integral (Fr : PisotFrame (lowFirst M) β) {p q C₀ : ℕ} {ε₁ : ℝ}
    {cls : WPair β → Finset (WPair β)} (hpart : IsBandPartition M p q C₀ cls) (W : WPair β)
    (c : ℕ) : IsIntegral ℤ (dlt Fr p q C₀ ε₁ cls W c) := by
  unfold dlt
  rcases hsh : shp Fr p q C₀ ε₁ cls W with _ | sh
  · exact isIntegral_zero
  · exact ((shp_ok Fr hsh).2.2 _ (cyc_mem (hpart.1 W) c)).2.2.2.2.2.1

/-- A reset below the centers from a successful upper trial. -/
theorem reset_of_trial [Fact (IsIntegral ℤ β)] (hβ : 1 < β) (Fr : PisotFrame (lowFirst M) β) {K J₀ : ℕ} {t v ε : ℝ}
    (hrb : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v ∧
      ∀ j (hj : j < (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).length),
        dg β (rh β x (h - J₀)) j = (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).get ⟨j, hj⟩)
    {Λ g T u : ℕ} {εu : ℝ} (hεu : εu ≤ ε)
    (h : ∃ i : Fin T, ∀ j, dZ (-((u : ℝ) / β ^ (Λ + J₀ + K + Fr.z.length + (i : ℕ) * g)) *
      eta β j - physPoint β (-(t + v / β ^ J₀)) j) < εu) :
    ∃ R, Λ ≤ R ∧ R + Fr.z.length ≤ Λ + T * g + Fr.z.length ∧ zAt Fr u R := by
  obtain ⟨i, hi⟩ := h
  have hz := z_at_of_box hβ Fr hrb (u := u) (h := Λ + J₀ + K + Fr.z.length + (i : ℕ) * g)
    (by omega) (by omega) (fun k => (hi k).trans_le hεu)
  refine ⟨Λ + (i : ℕ) * g, by omega, ?_, ?_⟩
  · have : (i : ℕ) * g ≤ T * g := Nat.mul_le_mul_right _ i.isLt.le
    omega
  · rwa [show Λ + J₀ + K + Fr.z.length + (i : ℕ) * g - J₀ - K - Fr.z.length = Λ + (i : ℕ) * g
      by omega] at hz

/-- A remainder far from `0` and the caps from the lower-boundary count. -/
theorem rem_of_low [Fact (IsIntegral ℤ β)] (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) {εr εr₁ : ℝ} (h : εr ≤ εr₁)
    (hn : ¬ ∃ d ∈ (insert 0 (caps_finite hP).toFinset : Finset ℝ), |rh β x 0 - d| < εr₁) :
    εr ≤ rh β x 0 ∧ ∀ c ∈ caps β, εr ≤ |rh β x 0 - c| := by
  push Not at hn
  have h0 := hn 0 (Finset.mem_insert_self _ _)
  rw [sub_zero, abs_of_nonneg (rh_mem hP.2.1 hx 0).1] at h0
  refine ⟨h.trans h0, fun c hc => h.trans (hn c (Finset.mem_insert_of_mem ?_))⟩
  exact (caps_finite hP).mem_toFinset.2 hc

set_option maxHeartbeats 16000000 in
open Classical in
/-- Paper, Appendix E, Proposition `d:pisot-integer-change` (proof), from the weak finiteness
property of Barge and the integer form of Lemma `d:pisot-trial`. -/
theorem pisotIntegerChange_of (hW : WeakFiniteness) (hT : PisotTrial) : PisotIntegerChange := by
  intro β hP hint S _ _ M Fr
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨p₀, hp₀⟩ := hT β hP hint S M Fr
  refine ⟨p₀, fun p q hp hpp hq1 hqp hcop L H₁ H₂ I₁ I₂ tab₁ tab₂ hBt₁ hBt₂ ε hε => ?_⟩
  obtain ⟨Bd₁, hB₁⟩ := hBt₁
  obtain ⟨Bd₂, hB₂⟩ := hBt₂
  have hBd₁ : 0 ≤ Bd₁ := (norm_nonneg _).trans (hB₁ (fun _ => []) id)
  have hBd₂ : 0 ≤ Bd₂ := (norm_nonneg _).trans (hB₂ (fun _ => []) id)
  obtain ⟨C₀, Bb, ε₁, εb, cls, boxes, hε₁, hεb, hpart, htrial⟩ := hp₀ p q hp hpp hq1 hqp hcop
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp.le
  -- the word pairs and the cycle length
  obtain ⟨Wset, hWset⟩ : ∃ Ws : Finset (WPair β),
      Ws = wordsOfLen β (2 * C₀) ×ˢ wordsOfLen β (2 * C₀) := ⟨_, rfl⟩
  have hWmem : ∀ x y : ℝ, ∀ k, (bandAt β x k C₀, bandAt β y k C₀) ∈ Wset := fun x y k => by
    rw [hWset]
    exact Finset.mem_product.2
      ⟨mem_wordsOfLen (length_bandAt _ _ _), mem_wordsOfLen (length_bandAt _ _ _)⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = ∏ W ∈ Wset, (cls W).card := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hPdef]; exact Finset.prod_pos fun W _ => Finset.card_pos.2 ⟨W, hpart.1 W⟩
  have hdvdW : ∀ W ∈ Wset, (cls W).card ∣ P := fun W hW => by
    rw [hPdef]; exact Finset.dvd_prod_of_mem _ hW
  have : Nonempty (Fin P) := ⟨⟨0, hP0⟩⟩
  -- the constant of the average and the number of successes
  have hε₁'2 : min ε₁ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hε₁'0 : 0 < min ε₁ (1 / 2) := lt_min hε₁ (by norm_num)
  obtain ⟨Kav, hKav⟩ : ∃ K : ℝ, K = Bd₁ * Bd₂ * Fintype.card (Fr.V0 × Fr.V0) *
      ∑ y : Fr.V0 × Fr.V0, ‖Fr.startVec y.1 y.2‖ := ⟨_, rfl⟩
  have hKav0 : 0 ≤ Kav := by
    rw [hKav]
    have := Finset.sum_nonneg (fun (y : Fr.V0 × Fr.V0) (_ : y ∈ univ) =>
      norm_nonneg (Fr.startVec y.1 y.2))
    positivity
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (4 * (Kav + 1)) by positivity)
    (show 1 - min ε₁ (1 / 2) < 1 by linarith)
  have hKs : ∀ k, s ≤ k → Kav * (1 - min ε₁ (1 / 2)) ^ k ≤ ε / 4 := by
    intro k hk
    have h1 : (1 - min ε₁ (1 / 2)) ^ k ≤ (1 - min ε₁ (1 / 2)) ^ s :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hk
    have h2 : Kav * (1 - min ε₁ (1 / 2)) ^ s ≤ Kav * (ε / (4 * (Kav + 1))) :=
      mul_le_mul_of_nonneg_left hs.le hKav0
    have h3 : Kav * (ε / (4 * (Kav + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc Kav * (1 - min ε₁ (1 / 2)) ^ k ≤ Kav * (1 - min ε₁ (1 / 2)) ^ s :=
          mul_le_mul_of_nonneg_left h1 hKav0
      _ ≤ ε / 4 := h2.trans h3
  -- the error budget
  obtain ⟨Kb, hKb⟩ : ∃ K : ℝ, K = (H₁ : ℝ) + H₂ + s + 8 := ⟨_, rfl⟩
  have hKb0 : 0 < Kb := by rw [hKb]; positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (4 * (2 * Bd₁ * Bd₂ + 1) * Kb) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  -- common upper words
  obtain ⟨w₁, hw₁⟩ := commonUpperWord_holds β hP hint p hp1 H₁ I₁ η hη
  obtain ⟨w₂, hw₂⟩ := commonUpperWord_holds β hP hint q hq1 H₂ I₂ η hη
  obtain ⟨NU₁, hNU₁⟩ := Filter.eventually_atTop.1 (hw₁ (max w₁ w₂) (le_max_left _ _))
  obtain ⟨NU₂, hNU₂⟩ := Filter.eventually_atTop.1 (hw₂ (max w₁ w₂) (le_max_right _ _))
  set Lc := lowCut β (max w₁ w₂) with hLc
  -- resets below the centers
  obtain ⟨K, J₀, t, v, εz, hJ₀, hεz, hv, hvc, htZ, hrb⟩ := resetBox hW hP Fr.legal
  set zl := Fr.z.length with hzl
  set Pz := physPoint β (-(t + v / β ^ J₀)) with hPz
  obtain ⟨T₁, g₁, H01, C1, hc1⟩ := trials_count_le hβ (a := (p : ℝ)) hpR Pz
    (lt_min hεz (by norm_num)) (min_le_right _ _) hη
  obtain ⟨T₂, g₂, H02, C2, hc2⟩ := trials_count_le hβ (a := (q : ℝ)) hqR Pz
    (lt_min hεz (by norm_num)) (min_le_right _ _) hη
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max L Lc + H01 + H02 := ⟨_, rfl⟩
  have hLΛ : L ≤ Λ := by rw [hΛ]; have := le_max_left L Lc; omega
  have hLcΛ : Lc ≤ Λ := by rw [hΛ]; have := le_max_right L Lc; omega
  have hH01 : H01 ≤ Λ := by rw [hΛ]; omega
  have hH02 : H02 ≤ Λ := by rw [hΛ]; omega
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = Λ + T₁ * g₁ + T₂ * g₂ + zl := ⟨_, rfl⟩
  have hlev : ∀ (T g : ℕ) (i j : Fin T), i < j →
      Λ + J₀ + K + zl + (i : ℕ) * g + g ≤ Λ + J₀ + K + zl + (j : ℕ) * g := by
    intro T g i j hij
    have : (i : ℕ) + 1 ≤ j := hij
    nlinarith
  have hlevle : ∀ (T g : ℕ) (i : Fin T), Λ + J₀ + K + zl + (i : ℕ) * g ≤ Λ + J₀ + K + zl + T * g :=
    fun T g i => by have : (i : ℕ) * g ≤ T * g := Nat.mul_le_mul_right _ i.isLt.le; omega
  -- remainders away from `0` and the caps
  obtain ⟨εr₁, hεr₁, Nr₁, hr₁⟩ := lowBoundary hW hP hint (a := p) hp.pos
    (insert 0 (caps_finite hP).toFinset) hη
  obtain ⟨εr₂, hεr₂, Nr₂, hr₂⟩ := lowBoundary hW hP hint (a := q) hq1
    (insert 0 (caps_finite hP).toFinset) hη
  have hεr0 : 0 < min εr₁ εr₂ := lt_min hεr₁ hεr₂
  -- the trials of the classes
  obtain ⟨T, gT, HT, CT, hsucc⟩ := many_successes hβ (a := 1) one_pos (ε := min εb (1 / 2))
    (lt_min hεb (by norm_num)) (min_le_right _ _) hη
  obtain ⟨m, hm⟩ : ∃ m, m = s * T := ⟨_, rfl⟩
  -- the trace errors
  obtain ⟨ρ₀, hρ0, hρ1, hCtr⟩ := trPow_sub_le hP
  choose Cf hCf0 hCf using hCtr
  obtain ⟨Dset, hDset⟩ : ∃ D : Finset (Fld β), D = Wset.biUnion fun W =>
      (univ : Finset (Fin P)).image fun c : Fin P => dlt Fr p q C₀ ε₁ cls W (c : ℕ) := ⟨_, rfl⟩
  have hDmem : ∀ W ∈ Wset, ∀ c : Fin P, dlt Fr p q C₀ ε₁ cls W c ∈ Dset := fun W hW c => by
    rw [hDset]
    exact Finset.mem_biUnion.2 ⟨W, hW, Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨Ctr, hCtrdef⟩ : ∃ C, C = ∑ δ ∈ Dset, Cf δ := ⟨_, rfl⟩
  have hCtr0 : 0 ≤ Ctr := by rw [hCtrdef]; exact Finset.sum_nonneg fun δ _ => hCf0 δ
  have hCfle : ∀ δ ∈ Dset, Cf δ ≤ Ctr := fun δ hδ => by
    rw [hCtrdef]; exact Finset.single_le_sum (fun δ _ => hCf0 δ) hδ
  obtain ⟨A1, hA1⟩ := exists_pow_lt_of_lt_one
    (show 0 < min εr₁ εr₂ / (p * (m + 1) * (Ctr + 1)) by positivity) hρ1
  -- the centers
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun j => A0 + A1 + HT + j * (2 * C₀ + gT) := ⟨_, rfl⟩
  have ha' : ∀ j, a j = A0 + A1 + HT + j * (2 * C₀ + gT) := fun j => by rw [ha]
  have hmono' : ∀ j, a j + (2 * C₀ + gT) ≤ a (j + 1) := fun j => by
    rw [ha', ha', add_mul, one_mul]; omega
  have hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1) := fun j => by have := hmono' j; omega
  have ha_le : ∀ j₁ j₂, j₁ ≤ j₂ → a j₁ ≤ a j₂ := fun j₁ j₂ h => by
    rw [ha', ha']; have := Nat.mul_le_mul_right (2 * C₀ + gT) h; omega
  have ha0 : A0 + A1 + HT ≤ a 0 := by rw [ha']; omega
  have haA : ∀ j, A0 + A1 + HT ≤ a j := fun j => ha0.trans (ha_le 0 j (Nat.zero_le _))
  -- the shift bound
  obtain ⟨Dmax, hDmax⟩ : ∃ D : ℕ,
      D = ∑ δ ∈ Dset, ∑ k ∈ range (a m + 1), (trInt β k δ).natAbs := ⟨_, rfl⟩
  have hDle : ∀ δ ∈ Dset, ∀ j ≤ m, (trInt β (a j) δ).natAbs ≤ Dmax := by
    intro δ hδ j hj
    rw [hDmax]
    have h1 : (trInt β (a j) δ).natAbs ≤ ∑ k ∈ range (a m + 1), (trInt β k δ).natAbs :=
      Finset.single_le_sum (f := fun k => (trInt β k δ).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (ha_le j m hj)))
    exact h1.trans (Finset.single_le_sum (f := fun δ => ∑ k ∈ range (a m + 1),
      (trInt β k δ).natAbs) (fun _ _ => Nat.zero_le _) hδ)
  -- the constants of the exceptional sets
  obtain ⟨Hs, hHs⟩ : ∃ H, H = a m + C₀ + Bb := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ C : ℝ, C = ((m * Dmax : ℕ) : ℝ) + ((m * Dmax + ⌈β ^ a m⌉₊ + 1 : ℕ) : ℝ) +
      |C1| * β ^ (Λ + J₀ + K + zl + T₁ * g₁) + |C2| * β ^ (Λ + J₀ + K + zl + T₂ * g₂) +
      s * (|CT| * β ^ Hs) := ⟨_, rfl⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (max NU₁ NU₂) (max (max Nr₁ Nr₂) (⌈Cc / η⌉₊ + 1)), fun N hN b₁ b₂ θ => ?_⟩
  have hNU₁' : NU₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNU₂' : NU₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNr₁ : Nr₁ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN
  have hNr₂ : Nr₂ ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN
  have hNc : ⌈Cc / η⌉₊ + 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hCcN : Cc ≤ η * N := by
    have h1 := Nat.le_ceil (Cc / η)
    have h2 : ((⌈Cc / η⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (show ⌈Cc / η⌉₊ ≤ N by omega)
    rw [div_le_iff₀ hη] at h1
    nlinarith
  -- the summand
  set F : ℕ → ℂ := fun n =>
    (finalTable M tab₁ I₁ L (p * n + b₁) - orbitTable Fr tab₁ I₁ L (p * n + b₁)) *
      (starRingEnd ℂ) (finalTable M tab₂ I₂ L (q * n + b₂)) *
      Complex.exp (2 * Real.pi * Complex.I * (θ * n)) with hFdef
  -- the band pairs at the centers and the changed inputs
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → WPair β, W = fun n j =>
      (bandAt β ((p * n + b₁ : ℕ) : ℝ) (a j) C₀, bandAt β ((q * n + b₂ : ℕ) : ℝ) (a j) C₀) :=
    ⟨_, rfl⟩
  have hW' : ∀ n j, W n j =
      (bandAt β ((p * n + b₁ : ℕ) : ℝ) (a j) C₀, bandAt β ((q * n + b₂ : ℕ) : ℝ) (a j) C₀) :=
    fun n j => by rw [hW]
  have hWin : ∀ n j, W n j ∈ Wset := fun n j => by rw [hW']; exact hWmem _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin m → Fin P) → ℕ → ℕ, φ = fun (ω : Fin m → Fin P) (n : ℕ) =>
      ((n : ℤ) + ∑ j : Fin m, trInt β (a j) (dlt Fr p q C₀ ε₁ cls (W n j) (ω j))).toNat :=
    ⟨_, rfl⟩
  -- the boxes of the class trials
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = b₂ - q * (b₁ / p) := ⟨_, rfl⟩
  choose Pb hPb htr using fun k (hk : C₀ ≤ k) => htrial z k hk
  obtain ⟨levS, hlevS⟩ : ∃ lv : Fin s → Fin T → ℕ,
      lv = fun (g : Fin s) (i : Fin T) => a ((i : ℕ) + T * g) + C₀ + Bb := ⟨_, rfl⟩
  obtain ⟨cS, hcS⟩ : ∃ c : Fin s → Fin T × Fin (dimP β) → ℝ, c =
      fun (g : Fin s) (ij : Fin T × Fin (dimP β)) =>
      -(Pb (a ((ij.1 : ℕ) + T * g) + C₀) (Nat.le_add_left _ _)) ij.2 := ⟨_, rfl⟩
  have hjm : ∀ (g : Fin s) (i : Fin T), (i : ℕ) + T * g < m := fun g i => by
    rw [hm]
    have h1 := g.isLt
    have h2 := i.isLt
    have : T * ((g : ℕ) + 1) ≤ T * s := Nat.mul_le_mul_left T h1
    nlinarith
  have hsepS : ∀ g, ∀ i j : Fin T, i < j → levS g i + gT ≤ levS g j := by
    intro g i j hij
    rw [hlevS]
    have h1 := hmono' ((i : ℕ) + T * g)
    have h2 := ha_le ((i : ℕ) + T * g + 1) ((j : ℕ) + T * g)
      (by have : (i : ℕ) < j := hij; omega)
    simp only
    omega
  have hH0S : ∀ g i, HT ≤ levS g i := fun g i => by
    rw [hlevS]; have := haA ((i : ℕ) + T * g); simp only; omega
  have hleS : ∀ g i, levS g i ≤ Hs := fun g i => by
    rw [hlevS, hHs]; have := ha_le _ m (hjm g i).le; simp only; omega
  have hsc := hsucc s levS hsepS hH0S Hs hleS N ((b₁ : ℝ) / p) cS
  -- the reset trials
  have hrc1 := hc1 (fun i : Fin T₁ => Λ + J₀ + K + zl + (i : ℕ) * g₁)
    (fun i j hij => hlev T₁ g₁ i j hij) (fun i => by omega)
    (Λ + J₀ + K + zl + T₁ * g₁) (fun i => hlevle T₁ g₁ i) N b₁
  have hrc2 := hc2 (fun i : Fin T₂ => Λ + J₀ + K + zl + (i : ℕ) * g₂)
    (fun i j hij => hlev T₂ g₂ i j hij) (fun i => by omega)
    (Λ + J₀ + K + zl + T₂ * g₂) (fun i => hlevle T₂ g₂ i) N b₂
  -- the exceptional inputs
  obtain ⟨Bbad, hBbad⟩ : ∃ B : Finset ℕ, B =
      range (m * Dmax + ⌈β ^ a m⌉₊ + 1) ∪
      (range N).filter (fun n => N ≤ n + m * Dmax) ∪
      (range N).filter (fun n => ¬ UpperAgree β I₁ Lc (p * n + b₁)) ∪
      (range N).filter (fun n => ¬ UpperAgree β I₂ Lc (q * n + b₂)) ∪
      (range N).filter (fun n : ℕ => ∀ i : Fin T₁, ∃ j, min εz (1 / 2) ≤
        dZ (-(((p : ℝ) * n + b₁) / β ^ (Λ + J₀ + K + zl + (i : ℕ) * g₁)) * eta β j - Pz j)) ∪
      (range N).filter (fun n : ℕ => ∀ i : Fin T₂, ∃ j, min εz (1 / 2) ≤
        dZ (-(((q : ℝ) * n + b₂) / β ^ (Λ + J₀ + K + zl + (i : ℕ) * g₂)) * eta β j - Pz j)) ∪
      (insert b₁ (univ.image fun k : Fin H₁ => b₁ + I₁ k)).biUnion (fun b =>
        (range N).filter fun n : ℕ => ∃ d ∈ (insert 0 (caps_finite hP).toFinset : Finset ℝ),
          |rh β ((p * n + b : ℕ) : ℝ) 0 - d| < εr₁) ∪
      (insert b₂ (univ.image fun k : Fin H₂ => b₂ + I₂ k)).biUnion (fun b =>
        (range N).filter fun n : ℕ => ∃ d ∈ (insert 0 (caps_finite hP).toFinset : Finset ℝ),
          |rh β ((q * n + b : ℕ) : ℝ) 0 - d| < εr₂) ∪
      (range N).filter (fun n : ℕ => ∃ g : Fin s, ∀ i : Fin T, ∃ j, min εb (1 / 2) ≤
        dZ (-((1 * n + (b₁ : ℝ) / p) / β ^ levS g i) * eta β j + cS g (i, j))) := ⟨_, rfl⟩
  -- the good inputs
  have hgood : ∀ n ∈ range N \ Bbad,
      ‖((P : ℂ) ^ m)⁻¹ * ∑ ω : Fin m → Fin P, F (φ ω n)‖ ≤ ε / 4 ∧ (∀ ω, φ ω n < N) ∧
      (∀ ω (j : Fin m), (bandAt β ((p * φ ω n + b₁ : ℕ) : ℝ) (a j) C₀,
        bandAt β ((q * φ ω n + b₂ : ℕ) : ℝ) (a j) C₀) = cyc (cls (W n j)) (W n j) (ω j)) ∧
      (∀ ω, ((φ ω n : ℕ) : ℤ) =
        n + ∑ j : Fin m, trInt β (a j) (dlt Fr p q C₀ ε₁ cls (W n j) (ω j))) := by
    intro n hn
    rw [Finset.mem_sdiff, hBbad] at hn
    obtain ⟨hnN, hnB⟩ := hn
    rw [Finset.mem_range] at hnN
    simp only [Finset.mem_union, not_or] at hnB
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hnB
    have hnD : m * Dmax ≤ n ∧ ⌈β ^ a m⌉₊ < n := by
      rw [Finset.mem_range] at h1; omega
    have hnβ : β ^ a m ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnD.2.le)
    have hnN' : n + m * Dmax < N := by
      by_contra hc
      exact h2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, by omega⟩)
    have hag₁ : UpperAgree β I₁ Lc (p * n + b₁) := by
      by_contra hc; exact h3 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, hc⟩)
    have hag₂ : UpperAgree β I₂ Lc (q * n + b₂) := by
      by_contra hc; exact h4 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, hc⟩)
    have hu₁n : (n : ℝ) ≤ ((p * n + b₁ : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ p * n + b₁ by nlinarith)
    have hu₂n : (n : ℝ) ≤ ((q * n + b₂ : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ q * n + b₂ by nlinarith)
    have htp₁ : a m < topPlace β ((p * n + b₁ : ℕ) : ℝ) := lt_topPlace_of_pow_le hβ (hnβ.trans hu₁n)
    have htp₂ : a m < topPlace β ((q * n + b₂ : ℕ) : ℝ) := lt_topPlace_of_pow_le hβ (hnβ.trans hu₂n)
    have ham : a 0 ≤ a m := ha_le 0 m (Nat.zero_le _)
    have hA0a : A0 ≤ a 0 := by omega
    -- the resets
    obtain ⟨R₁, hΛR₁, hR₁z, hzR₁⟩ := reset_of_trial hβ Fr hrb (Λ := Λ) (g := g₁) (T := T₁)
      (u := p * n + b₁) (min_le_left _ _) (by
        have : ¬ ∀ i : Fin T₁, ∃ j, min εz (1 / 2) ≤
            dZ (-(((p : ℝ) * n + b₁) / β ^ (Λ + J₀ + K + zl + (i : ℕ) * g₁)) * eta β j - Pz j) :=
          fun h => h5 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, h⟩)
        push Not at this
        obtain ⟨i, hi⟩ := this
        exact ⟨i, fun j => by push_cast; exact hi j⟩)
    obtain ⟨R₂, hΛR₂, hR₂z, hzR₂⟩ := reset_of_trial hβ Fr hrb (Λ := Λ) (g := g₂) (T := T₂)
      (u := q * n + b₂) (min_le_left _ _) (by
        have : ¬ ∀ i : Fin T₂, ∃ j, min εz (1 / 2) ≤
            dZ (-(((q : ℝ) * n + b₂) / β ^ (Λ + J₀ + K + zl + (i : ℕ) * g₂)) * eta β j - Pz j) :=
          fun h => h6 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, h⟩)
        push Not at this
        obtain ⟨i, hi⟩ := this
        exact ⟨i, fun j => by push_cast; exact hi j⟩)
    have hRa₁ : R₁ + zl ≤ a 0 := by rw [hA0] at hA0a; omega
    have hRa₂ : R₂ + zl ≤ a 0 := by rw [hA0] at hA0a; omega
    have hLR₁ : L ≤ R₁ := hLΛ.trans hΛR₁
    have hLR₂ : L ≤ R₂ := hLΛ.trans hΛR₂
    have hLca : Lc ≤ a 0 := by rw [hA0] at hA0a; omega
    have hRT₁ : R₁ + zl ≤ max L (topPlace β ((p * n + b₁ : ℕ) : ℝ)) + 1 := by
      have := le_max_right L (topPlace β ((p * n + b₁ : ℕ) : ℝ)); omega
    have hRT₂ : R₂ + zl ≤ max L (topPlace β ((q * n + b₂ : ℕ) : ℝ)) + 1 := by
      have := le_max_right L (topPlace β ((q * n + b₂ : ℕ) : ℝ)); omega
    have htop₁ : ∀ j < m, a j + 2 * C₀ < topPlace β ((p * n + b₁ : ℕ) : ℝ) := fun j hj => by
      have := hmono j; have := ha_le (j + 1) m hj; omega
    have htop₂ : ∀ j < m, a j + 2 * C₀ < topPlace β ((q * n + b₂ : ℕ) : ℝ) := fun j hj => by
      have := hmono j; have := ha_le (j + 1) m hj; omega
    have hLct₁ : Lc < topPlace β ((p * n + b₁ : ℕ) : ℝ) := by omega
    have hLct₂ : Lc < topPlace β ((q * n + b₂ : ℕ) : ℝ) := by omega
    -- the remainders
    have hrem₁ : ∀ x : ℕ, (x = p * n + b₁ ∨ ∃ k, x = p * n + b₁ + I₁ k) →
        min εr₁ εr₂ ≤ rh β (x : ℝ) 0 ∧ ∀ c ∈ caps β, min εr₁ εr₂ ≤ |rh β (x : ℝ) 0 - c| := by
      rintro x (rfl | ⟨k, rfl⟩)
      · exact rem_of_low hP (Nat.cast_nonneg _) (min_le_left _ _) fun h => h7
          (Finset.mem_biUnion.2 ⟨b₁, Finset.mem_insert_self _ _,
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, h⟩⟩)
      · rw [show p * n + b₁ + I₁ k = p * n + (b₁ + I₁ k) by ring]
        exact rem_of_low hP (Nat.cast_nonneg _) (min_le_left _ _) fun h => h7
          (Finset.mem_biUnion.2 ⟨b₁ + I₁ k, Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩),
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, h⟩⟩)
    have hrem₂ : ∀ x : ℕ, (x = q * n + b₂ ∨ ∃ k, x = q * n + b₂ + I₂ k) →
        min εr₁ εr₂ ≤ rh β (x : ℝ) 0 ∧ ∀ c ∈ caps β, min εr₁ εr₂ ≤ |rh β (x : ℝ) 0 - c| := by
      rintro x (rfl | ⟨k, rfl⟩)
      · exact rem_of_low hP (Nat.cast_nonneg _) (min_le_right _ _) fun h => h8
          (Finset.mem_biUnion.2 ⟨b₂, Finset.mem_insert_self _ _,
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, h⟩⟩)
      · rw [show q * n + b₂ + I₂ k = q * n + (b₂ + I₂ k) by ring]
        exact rem_of_low hP (Nat.cast_nonneg _) (min_le_right _ _) fun h => h8
          (Finset.mem_biUnion.2 ⟨b₂ + I₂ k, Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩),
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, h⟩⟩)
    -- the changed integers
    have hshift : ∀ ω : Fin m → Fin P, ((φ ω n : ℕ) : ℤ) =
        n + ∑ j : Fin m, trInt β (a j) (dlt Fr p q C₀ ε₁ cls (W n j) (ω j)) ∧
        φ ω n ≤ n + m * Dmax := by
      intro ω
      rw [hφ]
      exact toNat_shift n Dmax _ (fun j => hDle _ (hDmem _ (hWin n j) (ω j)) j j.isLt.le) hnD.1
    have hn' : ∀ ω : Fin m → Fin P, ((φ ω n : ℕ) : ℝ) =
        n + ∑ j : Fin m, trPow β (a j) (dlt Fr p q C₀ ε₁ cls (W n j) (ω j)) := by
      intro ω
      have h1 := (hshift ω).1
      have h2 : ((φ ω n : ℕ) : ℝ) = (((φ ω n : ℕ) : ℤ) : ℝ) := by norm_cast
      rw [h2, h1]
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun j _ => trInt_eq (dlt_integral Fr hpart _ _) _
    have ht : ∀ c : ℝ, 0 ≤ c → c ≤ p → ∀ ω : Fin m → Fin P, |c * ∑ j : Fin m,
        (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (W n j) (ω j)) -
          β ^ a j * ((dlt Fr p q C₀ ε₁ cls (W n j) (ω j) : Fld β) : ℝ))| < min εr₁ εr₂ := by
      intro c hc0 hcp ω
      refine (trace_err_le hρ0 hρ1 hCtr0 _ (fun j => a j) A1
        (fun j => by have := haA j; omega) (fun j => ?_) c hc0).trans_lt ?_
      · exact (hCf _ (a j)).trans (mul_le_mul_of_nonneg_right
          (hCfle _ (hDmem _ (hWin n j) (ω j))) (pow_nonneg hρ0 _))
      · have hpow := pow_nonneg hρ0 A1
        have h1 : ρ₀ ^ A1 * (p * (m + 1) * (Ctr + 1)) < min εr₁ εr₂ := by
          rw [lt_div_iff₀ (by positivity)] at hA1; linarith
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h3 : c * m * Ctr ≤ p * (m + 1) * (Ctr + 1) := by
          have h4 : c * m * Ctr ≤ p * m * Ctr := by
            have := mul_le_mul_of_nonneg_right hcp hm0
            exact mul_le_mul_of_nonneg_right this hCtr0
          nlinarith
        have h5 : c * m * Ctr * ρ₀ ^ A1 ≤ ρ₀ ^ A1 * (p * (m + 1) * (Ctr + 1)) := by nlinarith
        linarith
    -- the successes
    have hcon : ∀ g : Fin s, ∃ i : Fin T, Contracts Fr p q C₀ ε₁ cls (W n ((i : ℕ) + T * g)) := by
      intro g
      have : ¬ ∀ i : Fin T, ∃ j, min εb (1 / 2) ≤
          dZ (-((1 * n + (b₁ : ℝ) / p) / β ^ levS g i) * eta β j + cS g (i, j)) :=
        fun h => h9 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, ⟨g, h⟩⟩)
      push Not at this
      obtain ⟨i, hi⟩ := this
      refine ⟨i, ?_⟩
      have hx0 : (0 : ℝ) ≤ n + b₁ / p := by positivity
      have e1 : ((p * n + b₁ : ℕ) : ℝ) = p * (n + b₁ / p) := by
        push_cast; field_simp
      have e2 : ((q * n + b₂ : ℕ) : ℝ) = q * (n + b₁ / p) + z := by
        rw [hz]; push_cast; field_simp; ring
      have hqx : 0 ≤ (q : ℝ) * (n + b₁ / p) + z := by rw [← e2]; exact Nat.cast_nonneg _
      have hbox : ∀ j, dZ (physPoint β (-((n + b₁ / p) / β ^ (a ((i : ℕ) + T * g) + C₀ + Bb))) j -
          Pb (a ((i : ℕ) + T * g) + C₀) (Nat.le_add_left _ _) j) < εb := by
        intro j
        have e : physPoint β (-((n + b₁ / p) / β ^ (a ((i : ℕ) + T * g) + C₀ + Bb))) j -
            Pb (a ((i : ℕ) + T * g) + C₀) (Nat.le_add_left _ _) j =
            -((1 * n + (b₁ : ℝ) / p) / β ^ levS g i) * eta β j + cS g (i, j) := by
          rw [hlevS, hcS]
          simp only [physPoint, one_mul]
          ring
        rw [e]
        exact (hi j).trans_le (min_le_left _ _)
      have hc := htr (a ((i : ℕ) + T * g) + C₀) (Nat.le_add_left _ _) (n + b₁ / p) hx0 hqx hbox
      rw [hW', ← bandWord_eq, ← bandWord_eq, e1, e2]
      exact hc
    have hcard : s ≤ ((range m).filter fun j => Contracts Fr p q C₀ ε₁ cls (W n j)).card := by
      choose ig hig using hcon
      have hinj : Function.Injective (fun g : Fin s => (ig g : ℕ) + T * g) := by
        intro g₁ g₂ h
        simp only at h
        have h1 := (ig g₁).isLt
        have h2 := (ig g₂).isLt
        refine Fin.ext ?_
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have : T * ((g₁ : ℕ) + 1) ≤ T * g₂ := Nat.mul_le_mul_left T hlt
          nlinarith
        · have : T * ((g₂ : ℕ) + 1) ≤ T * g₁ := Nat.mul_le_mul_left T hlt
          nlinarith
      have hsub : (univ : Finset (Fin s)).image (fun g => (ig g : ℕ) + T * g) ⊆
          (range m).filter fun j => Contracts Fr p q C₀ ε₁ cls (W n j) := by
        intro j hj
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hjm g (ig g)), hig g⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
    -- the average at `n`
    have havg := avg_pair_change_le hP Fr hpart tab₁ tab₂ hB₁ hB₂ I₁ I₂ (L := L) (Lc := Lc)
      (m := m) (R₁ := R₁) (R₂ := R₂) (a := a) (Wf := W n) hP0 (fun j _ => hdvdW _ (hWin n j))
      (n := n) (θ := θ) (εr := min εr₁ εr₂) (fun j _ => by rw [hW']) (fun j _ => by rw [hW'])
      hmono hLca hLR₁ hLR₂ hRa₁ hRa₂ hRT₁ hRT₂ htop₁ htop₂ hLct₁ hLct₂ hzR₁ hzR₂ hag₁ hag₂
      hrem₁ hrem₂ (fun ω => φ ω n) hn' (ht p hpR.le le_rfl) (ht q hqR.le hqp')
    have hbands := pair_change_bands hP Fr hpart I₁ I₂ (L := L) (Lc := Lc)
      (m := m) (R₁ := R₁) (R₂ := R₂) (a := a) (Wf := W n) (P := P)
      (n := n) (εr := min εr₁ εr₂) (fun j _ => by rw [hW']) (fun j _ => by rw [hW'])
      hmono hLca hLR₁ hLR₂ hRa₁ hRa₂ hRT₁ hRT₂ htop₁ htop₂ hLct₁ hLct₂ hzR₁ hzR₂ hag₁ hag₂
      hrem₁ hrem₂ (fun ω => φ ω n) hn' (ht p hpR.le le_rfl) (ht q hqR.le hqp')
    refine ⟨?_, fun ω => by have := (hshift ω).2; omega, fun ω j => hbands ω j,
      fun ω => (hshift ω).1⟩
    refine havg.trans ?_
    rw [← hKav]
    exact hKs _ hcard
  -- injectivity of the changes
  have hinj : ∀ ω, Set.InjOn (φ ω) ↑(range N \ Bbad) := by
    intro ω n₁ hn₁ n₂ hn₂ heq
    obtain ⟨-, -, hb₁, hs₁⟩ := hgood n₁ (Finset.mem_coe.1 hn₁)
    obtain ⟨-, -, hb₂, hs₂⟩ := hgood n₂ (Finset.mem_coe.1 hn₂)
    have hWeq : ∀ j : Fin m, W n₁ j = W n₂ j := by
      intro j
      refine eq_of_cyc_eq cls hpart.1 (fun w w' h => hpart.2.1 w w' h) (c := ω j) ?_
      rw [← hb₁ ω j, ← hb₂ ω j, heq]
    have e1 := hs₁ ω
    have e2 := hs₂ ω
    rw [heq] at e1
    have hsum : ∑ j : Fin m, trInt β (a j) (dlt Fr p q C₀ ε₁ cls (W n₁ j) (ω j)) =
        ∑ j : Fin m, trInt β (a j) (dlt Fr p q C₀ ε₁ cls (W n₂ j) (ω j)) :=
      Finset.sum_congr rfl fun j _ => by rw [hWeq j]
    rw [hsum] at e1
    have : (n₁ : ℤ) = n₂ := by linarith
    exact_mod_cast this
  have hmap : ∀ ω, ∀ n ∈ range N \ Bbad, φ ω n < N := fun ω n hn => (hgood n hn).2.1 ω
  -- the bound of the summand
  have hfF : ∀ n, ‖F n‖ ≤ 2 * Bd₁ * Bd₂ := by
    intro n
    show ‖(finalTable M tab₁ I₁ L (p * n + b₁) - orbitTable Fr tab₁ I₁ L (p * n + b₁)) *
      (starRingEnd ℂ) (finalTable M tab₂ I₂ L (q * n + b₂)) *
      Complex.exp (2 * Real.pi * Complex.I * (θ * n))‖ ≤ 2 * Bd₁ * Bd₂
    rw [norm_mul, norm_mul, Complex.norm_conj, exp_eq_ePhase, norm_ePhase, mul_one]
    have h1 : ‖finalTable M tab₁ I₁ L (p * n + b₁) - orbitTable Fr tab₁ I₁ L (p * n + b₁)‖ ≤
        2 * Bd₁ := (norm_sub_le _ _).trans (by
          linarith [norm_finalTable_le M tab₁ hB₁ I₁ L (p * n + b₁),
            norm_orbitTable_le Fr tab₁ hB₁ I₁ L (p * n + b₁)])
    exact mul_le_mul h1 (norm_finalTable_le M tab₂ hB₂ I₂ L _) (norm_nonneg _) (by linarith)
  -- the count of the exceptional inputs
  have hu : ∀ A B : Finset ℕ, ((A ∪ B).card : ℝ) ≤ A.card + B.card := fun A B => by
    exact_mod_cast Finset.card_union_le A B
  have c1 : ((range (m * Dmax + ⌈β ^ a m⌉₊ + 1)).card : ℝ) =
      ((m * Dmax + ⌈β ^ a m⌉₊ + 1 : ℕ) : ℝ) := by rw [Finset.card_range]
  have c2 : (((range N).filter fun n => N ≤ n + m * Dmax).card : ℝ) ≤ ((m * Dmax : ℕ) : ℝ) := by
    have hsub : (range N).filter (fun n => N ≤ n + m * Dmax) ⊆ Finset.Ico (N - m * Dmax) N := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_Ico]
      omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    exact_mod_cast this.trans (by omega)
  have c3 := hNU₁ N hNU₁' b₁
  have c4 := hNU₂ N hNU₂' b₂
  have c5 : (((range N).filter (fun n : ℕ => ∀ i : Fin T₁, ∃ j, min εz (1 / 2) ≤
        dZ (-(((p : ℝ) * n + b₁) / β ^ (Λ + J₀ + K + zl + (i : ℕ) * g₁)) * eta β j - Pz j))).card :
      ℝ) ≤ η * N + |C1| * β ^ (Λ + J₀ + K + zl + T₁ * g₁) :=
    hrc1.trans (by gcongr; exact le_abs_self _)
  have c6 : (((range N).filter (fun n : ℕ => ∀ i : Fin T₂, ∃ j, min εz (1 / 2) ≤
        dZ (-(((q : ℝ) * n + b₂) / β ^ (Λ + J₀ + K + zl + (i : ℕ) * g₂)) * eta β j - Pz j))).card :
      ℝ) ≤ η * N + |C2| * β ^ (Λ + J₀ + K + zl + T₂ * g₂) :=
    hrc2.trans (by gcongr; exact le_abs_self _)
  have hshifts : ∀ (H : ℕ) (b : ℕ) (I : Fin H → ℕ),
      ((insert b (univ.image fun k : Fin H => b + I k)).card : ℝ) ≤ H + 1 := by
    intro H b I
    have h1 := Finset.card_insert_le b (univ.image fun k : Fin H => b + I k)
    have h2 := Finset.card_image_le (s := (univ : Finset (Fin H))) (f := fun k => b + I k)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact_mod_cast h1.trans (by omega)
  have c7 : (((insert b₁ (univ.image fun k : Fin H₁ => b₁ + I₁ k)).biUnion (fun b =>
        (range N).filter fun n : ℕ => ∃ d ∈ (insert 0 (caps_finite hP).toFinset : Finset ℝ),
          |rh β ((p * n + b : ℕ) : ℝ) 0 - d| < εr₁)).card : ℝ) ≤ (H₁ + 1) * (η * N) := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun b _ => hr₁ N hNr₁ b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hshifts H₁ b₁ I₁) (by positivity)
  have c8 : (((insert b₂ (univ.image fun k : Fin H₂ => b₂ + I₂ k)).biUnion (fun b =>
        (range N).filter fun n : ℕ => ∃ d ∈ (insert 0 (caps_finite hP).toFinset : Finset ℝ),
          |rh β ((q * n + b : ℕ) : ℝ) 0 - d| < εr₂)).card : ℝ) ≤ (H₂ + 1) * (η * N) := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun b _ => hr₂ N hNr₂ b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hshifts H₂ b₂ I₂) (by positivity)
  have c9 : (((range N).filter (fun n : ℕ => ∃ g : Fin s, ∀ i : Fin T, ∃ j, min εb (1 / 2) ≤
        dZ (-((1 * n + (b₁ : ℝ) / p) / β ^ levS g i) * eta β j + cS g (i, j)))).card : ℝ) ≤
      s * (η * N + |CT| * β ^ Hs) :=
    hsc.trans (by gcongr; exact le_abs_self _)
  have hBc : (Bbad.card : ℝ) ≤ Kb * η * N := by
    have key : ∀ (A B : Finset ℕ) (x y : ℝ), (A.card : ℝ) ≤ x → (B.card : ℝ) ≤ y →
        ((A ∪ B).card : ℝ) ≤ x + y := fun A B x y hA hB => (hu A B).trans (add_le_add hA hB)
    rw [hBbad]
    refine (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (le_of_eq c1) c2) c3) c4) c5) c6) c7) c8) c9).trans ?_
    have hηN : 0 ≤ η * N := by positivity
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rw [hKb]
    rw [hCc] at hCcN
    nlinarith [mul_nonneg hs0 hηN]
  -- the average over the changes
  refine (norm_sum_le_avg_changes F hfF N (range N \ Bbad) Finset.sdiff_subset φ hinj
    hmap).trans ?_
  rw [show ((Fintype.card (Fin m → Fin P) : ℕ) : ℂ) = (P : ℂ) ^ m by simp]
  have h1 : ∑ n ∈ range N \ Bbad, ‖((P : ℂ) ^ m)⁻¹ * ∑ ω, F (φ ω n)‖ ≤
      ∑ _n ∈ range N \ Bbad, ε / 4 := Finset.sum_le_sum fun n hn => (hgood n hn).1
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hGN : ((range N \ Bbad).card : ℝ) ≤ N := by
    have := Finset.card_le_card (Finset.sdiff_subset (s := range N) (t := Bbad))
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hNG : (N : ℝ) - (range N \ Bbad).card ≤ Bbad.card := by
    have := Finset.card_le_card_sdiff_add_card (s := range N) (t := Bbad)
    rw [Finset.card_range] at this
    have : (N : ℝ) ≤ (range N \ Bbad).card + Bbad.card := by exact_mod_cast this
    linarith
  have hKη : Kb * η = ε / (4 * (2 * Bd₁ * Bd₂ + 1)) := by rw [hηdef]; field_simp
  have hMη : 2 * Bd₁ * Bd₂ * (Kb * η) ≤ ε / 4 := by
    rw [hKη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hBd₁ hBd₂]
  have hB12 : 0 ≤ 2 * Bd₁ * Bd₂ := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (add_le_add h1 le_rfl).trans ?_
  calc ((range N \ Bbad).card : ℝ) * (ε / 4) + 2 * Bd₁ * Bd₂ * (N - (range N \ Bbad).card) ≤
        N * (ε / 4) + 2 * Bd₁ * Bd₂ * (Kb * η * N) :=
        add_le_add (mul_le_mul_of_nonneg_right hGN (by positivity))
          (mul_le_mul_of_nonneg_left (hNG.trans hBc) hB12)
    _ ≤ N * (ε / 4) + ε / 4 * N := by nlinarith [mul_le_mul_of_nonneg_right hMη hN0]
    _ ≤ ε * N := by nlinarith [mul_nonneg hε.le hN0]

end

end GelfondSarnak.Pisot
