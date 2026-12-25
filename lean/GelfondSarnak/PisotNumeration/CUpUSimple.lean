import GelfondSarnak.PisotNumeration.CUpUSimpleDatum

/-!
# C:upper-tree in the branch with one leaf

Paper: c:upper-tree, the separate branch `s = 1` (and the degenerate case `d = 0`). The body
of `UpperTreeStatement` after the fixed parameters is `CUpUBody`; this file proves it whenever
`s = 1` or `d = 0`, with `ε₀ = min(1/1000, υ/(400 d + 40))`, `c = 1`,
`A_max = ⌊4 L_*/ε + 40⌋ |S| + d₀ + 1` and an explicit `C`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators
open Classical Filter

/-- The body of `UpperTreeStatement` after the fixed parameters and their conditions. -/
def CUpUBody (s d₀ ng nS nfam d dstar : ℕ) (C₀ CA cgrid υ F₀ Lstar Kq : ℝ) : Prop :=
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c N₀ : ℝ) (Amax : ℕ), 0 < c ∧
        ∀ (N Q : ℝ), N₀ ≤ N → N ^ ε ≤ Kq * Q → Q ≤ Kq * N ^ ε →
        ∀ (ι : Type) [Fintype ι] [Nonempty ι] (grp : ι → Fin ng) (fam : ι → Fin nfam)
          (ht : ι → ℝ) (v : ι → Fin d → ℝ) (R : ι → ℕ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
          (P : Fin ng → Fin nS → Polynomial ℝ) (Cl : Fin ng → ℝ) (dst R₀ T : ℕ)
          (tw : MvPolynomial (Fin 2) ℝ) (α : Fin dstar → ℝ) (g₀ : Fin ng),
          CUpBandHypothesis grp fam ht v N Q C₀ CA Lstar →
          (Fintype.card ι : ℝ) ≤ 4 * Lstar / ε + 40 →
          (∀ b, cgrid * Q ≤ R b ∧ (R b : ℝ) ≤ 2 * Q ^ 10) →
          (∀ b j, CUpGridFunction d (R b) (f b j) ∧ ∀ y, ‖f b j y‖ ≤ 1) →
          (∀ i j, (P i j).natDegree ≤ s ∧ (P i j).coeff s = Cl i) →
          0 < dst → tw.totalDegree ≤ d₀ →
          1 ≤ R₀ → (R₀ : ℝ) ≤ N ^ (76 / 100 : ℝ) →
          (∀ b, CUpRootTest s R₀ N υ (fun m => Cl (grp b) * v b m) (fun m => Cl g₀ * α m)) →
          1 ≤ T → (T : ℝ) ≤ Q ^ F₀ →
          ∃ (A B : ℕ), A ≤ Amax ∧
            UpperTreeConclusion s A B N Q C c T dst R₀ tw P grp v f (fun m => Cl g₀ * α m)

theorem upperTreeStatement_iff_body : UpperTreeStatement ↔
    ∀ (s d₀ ng nS nfam d dstar : ℕ) (C₀ CA cgrid υ F₀ Lstar Kq : ℝ),
      1 ≤ s → dstar ≤ d → 0 ≤ C₀ → 0 ≤ CA → 0 < cgrid → 0 < υ → υ ≤ 1 / 10 → 0 < F₀ →
      0 < Lstar → 1 ≤ Kq → CUpUBody s d₀ ng nS nfam d dstar C₀ CA cgrid υ F₀ Lstar Kq :=
  Iff.rfl

/-- Paper: c:upper-tree in the branch with one leaf: the body of the statement when `s = 1`
or `d = 0`. -/
theorem cupU_simple_body (s d₀ ng nS nfam d dstar : ℕ) (C₀ CA cgrid υ F₀ Lstar Kq : ℝ)
    (hsd : s = 1 ∨ d = 0) (hs : 1 ≤ s) (hdstar : dstar ≤ d) (hcg : 0 < cgrid) (hυ : 0 < υ)
    (hυ1 : υ ≤ 1 / 10) (hKq : 1 ≤ Kq) :
    CUpUBody s d₀ ng nS nfam d dstar C₀ CA cgrid υ F₀ Lstar Kq := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨min (1 / 1000) (υ / (400 * d + 40)), lt_min (by norm_num) (by positivity), ?_⟩
  intro ε hε hεε₀
  have hε1 : ε < 1 / 1000 := lt_of_lt_of_le hεε₀ (min_le_left _ _)
  have hευ : ε < υ / (400 * d + 40) := lt_of_lt_of_le hεε₀ (min_le_right _ _)
  have hευ' : (400 * d + 40) * ε < υ := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hευ
  have hdε : 0 ≤ (d : ℝ) * ε := mul_nonneg hd0 hε.le
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ, ∀ Q, Q₁ ≤ Q → 1 ≤ d → CUpUDrawAt d dstar Q := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact ⟨0, fun _ _ h => absurd h (by omega)⟩
    · obtain ⟨Q₁, h⟩ := cupU_drawAt_eventually (dstar := dstar) hd
      exact ⟨Q₁, fun Q hQ _ => h Q hQ⟩
  set Mι : ℕ := ⌊4 * Lstar / ε + 40⌋₊ with hMι
  set Amax : ℕ := Mι * nS + d₀ + 1 with hAmax
  set E : ℝ := nS * Mι * 2 ^ Amax * 2 * d * 80 * ((s : ℝ) + 1) * (1 / cgrid + 4) +
    12 * 2 ^ Amax * Kq with hE
  set C : ℝ := (2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax) * E + 1 with hC
  set Q₀ : ℝ := max (max 2 (4 / cgrid)) Q₁ with hQ₀
  have hev : ∀ᶠ N : ℝ in atTop, 2 ≤ N ∧ Kq * Q₀ ≤ N ^ ε ∧ Kq ^ (200 * d) ≤ N ^ (υ / 2) ∧
      Kq ^ 6 ≤ N ^ (υ / 2) ∧ Kq ^ (25 * d + 21) ≤ N ^ (1 / 4 : ℝ) ∧
      Kq ^ 60 ≤ N ^ (6 / 100 : ℝ) ∧ 128 ≤ N ^ (12 / 100 : ℝ) ∧
      2 * ((Amax : ℝ) + 2) ≤ N ^ (24 / 100 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), cupU_eventually_le_rpow hε (Kq * Q₀),
      cupU_eventually_le_rpow (half_pos hυ) (Kq ^ (200 * d)),
      cupU_eventually_le_rpow (half_pos hυ) (Kq ^ 6),
      cupU_eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 4) (Kq ^ (25 * d + 21)),
      cupU_eventually_le_rpow (by norm_num : (0 : ℝ) < 6 / 100) (Kq ^ 60),
      cupU_eventually_le_rpow (by norm_num : (0 : ℝ) < 12 / 100) 128,
      cupU_eventually_le_rpow (by norm_num : (0 : ℝ) < 24 / 100) (2 * ((Amax : ℝ) + 2))]
      with N h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨C, 1, N₀, Amax, one_pos, ?_⟩
  intro N Q hN hQlo hQhi ι _ _ grp fam ht v R f P Cl dst R₀ T tw α g₀ _hband hcard hR hf hP
    _hdst htw hR₀ hR₀N hroot hT1 _hTQ
  obtain ⟨h2N, hKQ₀, hK200, hK6, hK25, hK60, h128, hAm⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := by linarith
  have hKqpos : 0 < Kq := by linarith
  have hQ₀Q : Q₀ ≤ Q := le_of_mul_le_mul_left (hKQ₀.trans hQlo) hKqpos
  have hQ2 : 2 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ₀Q
  have hQg : 4 / cgrid ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ₀Q
  have hQ₁Q : Q₁ ≤ Q := le_trans (le_max_right _ _) hQ₀Q
  have hQ0 : 0 ≤ Q := by linarith
  have hq200 : Q ^ (200 * d) ≤ N ^ υ :=
    cupU_pow_le (200 * d) hN1 hQ0 hQhi hK200 (by push_cast; linarith only [hευ', hε, hdε])
  have hq6 : Q ^ 6 ≤ N ^ υ :=
    cupU_pow_le 6 hN1 hQ0 hQhi hK6 (by push_cast; linarith only [hευ', hε, hdε])
  have hq25 : Q ^ (25 * d + 21) ≤ N ^ (1 / 2 : ℝ) :=
    cupU_pow_le (25 * d + 21) hN1 hQ0 hQhi hK25 (by push_cast; linarith only [hευ', hε, hdε, hυ1])
  have hcard' : Fintype.card ι ≤ Mι := Nat.le_floor hcard
  have hE0 : 0 ≤ E := by positivity
  have hCE : (2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax) * E ≤ C := by rw [hC]; linarith
  have hC1 : 1 ≤ C := by
    rw [hC]
    have : 0 ≤ (2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax) * E := by positivity
    linarith
  exact cupU_simple_datum s d₀ N Q C ε Kq cgrid υ Mι Amax ⟨T, dst, tw, P, grp, v, f⟩ R Cl R₀
    (fun m => Cl g₀ * α m) hsd hs hdstar h2N hQ2 hcg hQg hKq hε hε1 hQhi hK60 h128 hAm
    hq200 hq6 hq25 (fun hd => hQ₁ Q hQ₁Q hd) rfl hcard' hC1 hCE (show 0 < T by omega) htw hP
    (fun b j y => (hf b j).2 y) (fun b j => (hf b j).1) hR hR₀ hR₀N hroot

end GelfondSarnak.PisotNumeration
