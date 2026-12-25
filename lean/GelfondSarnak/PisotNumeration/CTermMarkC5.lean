import GelfondSarnak.PisotNumeration.CTermMarkC4

/-!
# An upper reset fixes the terminal image

Paper, Lemma `c:marker-failure` (3), proof: "An upper reset makes the terminal image depend
only on the remaining high word."  If the reset word `ρ = 0^{g₀}z` occurs at `p` above the end
`j₀` of the first lower reset, then `V₀·(ω₁ρω₂) = V₀·ω₂` (frame minimality, as in
`orbitTable_two_resets`), so the terminal image only depends on the digits at places `≥ p`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ}

/-- Every window of greedy digits of a nonnegative input is legal (low first). -/
theorem cterm_legalLF_window (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) :
    LegalLF β (toLetters β (digitsLF β x m n)) := by
  set K := max (m + n) (topPlace β x) with hKdef
  have hK : x < β ^ (K + 1) :=
    (lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (by omega))
  have hfull : LegalLF β (toLetters β (digitsLF β x 0 (K + 1))) := by
    unfold LegalLF
    rw [map_val_toLetters_digitsLF hβ hx]
    have e := reverse_digitsFromTo (β := β) x (K := K) (L := 0) (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    rw [← e, List.reverse_reverse]
    exact legal_digitsFromTo hβ hx (Nat.zero_le _) hK
  rw [show K + 1 = m + (n + (K + 1 - m - n)) by omega, digitsLF_add, digitsLF_add, zero_add,
    toLetters_append, toLetters_append, ← List.append_assoc] at hfull
  exact hfull.infix hβ

variable [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

theorem cterm_toLetters_rho (Fr : PisotFrame (lowFirst M) β) :
    toLetters β (cTermRho Fr) = toLetters β (List.replicate (g0 β) 0) ++ Fr.z := by
  unfold cTermRho
  rw [toLetters_append, toLetters_map_val]

/-- Paper: c:marker-failure (3), proof. Two resets: `V₀·(ω₁ρω₂) = V₀·ω₂`. -/
theorem cterm_image_reset (hβ : 1 < β) (Fr : PisotFrame (lowFirst M) β) {y : ℝ} (hy : 0 ≤ y)
    {j p W : ℕ} (hj : cTermResetAt β (cTermRho Fr) y j) (hp : cTermResetAt β (cTermRho Fr) y p)
    (hjp : j + (cTermRho Fr).length ≤ p) (hpW : p + (cTermRho Fr).length ≤ W) :
    (lowFirst M).image Fr.V0 (toLetters β (digitsLF β y (j + (cTermRho Fr).length)
        (W - (j + (cTermRho Fr).length)))) =
      (lowFirst M).image Fr.V0 (toLetters β (digitsLF β y (p + (cTermRho Fr).length)
        (W - (p + (cTermRho Fr).length)))) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (cTermRho Fr).length := ⟨_, rfl⟩
  rw [← hℓ] at hjp hpW ⊢
  unfold cTermResetAt at hj hp
  rw [← hℓ] at hj hp
  set mid := toLetters β (digitsLF β y (j + ℓ) (p - (j + ℓ))) with hmid
  set ω₂ := toLetters β (digitsLF β y (p + ℓ) (W - (p + ℓ))) with hω₂
  set zs := toLetters β (List.replicate (g0 β) 0) with hzs
  have hsplit : toLetters β (digitsLF β y (j + ℓ) (W - (j + ℓ))) = mid ++ zs ++ Fr.z ++ ω₂ := by
    rw [show W - (j + ℓ) = (p - (j + ℓ)) + (ℓ + (W - (p + ℓ))) by omega, digitsLF_add,
      digitsLF_add, show j + ℓ + (p - (j + ℓ)) = p by omega, hp, toLetters_append,
      toLetters_append, cterm_toLetters_rho]
    simp only [List.append_assoc]
    rfl
  -- legality of `z · mid · 0^{g₀} · z`
  have hleg := cterm_legalLF_window hβ hy j (ℓ + ((p - (j + ℓ)) + ℓ))
  rw [digitsLF_add, digitsLF_add, hj, show j + ℓ + (p - (j + ℓ)) = p by omega, hp,
    toLetters_append, toLetters_append, cterm_toLetters_rho] at hleg
  have hleg' : LegalLF β (zs ++ (Fr.z ++ (mid ++ zs) ++ Fr.z) ++ []) := by
    simpa only [List.append_assoc, List.append_nil] using hleg
  have hinf := LegalLF.infix hβ hleg'
  have himg : (lowFirst M).image Fr.V0 (mid ++ zs ++ Fr.z) = Fr.V0 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨x, -, rfl⟩ := (lowFirst M).mem_image_iff.1 ht
      rw [(lowFirst M).run_append]
      exact Fr.run_z_mem _
    · have e : (lowFirst M).image Fr.V0 (mid ++ zs ++ Fr.z) =
          (lowFirst M).image Finset.univ (Fr.z ++ (mid ++ zs) ++ Fr.z) := by
        rw [(lowFirst M).image_append Fr.V0 (mid ++ zs),
          (lowFirst M).image_append univ (Fr.z ++ (mid ++ zs)),
          (lowFirst M).image_append univ Fr.z]
        rfl
      rw [e]
      exact Fr.minimal.2 _ hinf
  rw [hsplit, (lowFirst M).image_append, himg]

theorem cterm_resetEnd_spec (Fr : PisotFrame (lowFirst M) β) {s w : ℕ} {y : ℝ}
    (h : ∃ j ∈ cTermResetBand β (cTermRho Fr).length s w, cTermResetAt β (cTermRho Fr) y j) :
    ∃ j, cTermResetAt β (cTermRho Fr) y j ∧ j + (cTermRho Fr).length ≤ cTermL β s w + w / 5 ∧
      cTermResetEnd β (cTermRho Fr) s w y = j + (cTermRho Fr).length := by
  classical
  have hne : ((cTermResetBand β (cTermRho Fr).length s w).filter
      (cTermResetAt β (cTermRho Fr) y)).Nonempty := by
    obtain ⟨j, hj, hr⟩ := h
    exact ⟨j, mem_filter.2 ⟨hj, hr⟩⟩
  have hmem := (mem_filter.1 (min'_mem _ hne))
  refine ⟨_, hmem.2, ?_, ?_⟩
  · have := hmem.1
    unfold cTermResetBand at this
    exact (mem_filter.1 this).2
  · unfold cTermResetEnd
    rw [dif_pos hne]

/-- Paper: c:marker-failure (3), proof. If both inputs have a lower reset, the first has an
upper reset at `p ≥ q ≥ L + w/5`, and their digits agree at the places `q ≤ i < W₁`, then their
terminal images agree. -/
theorem cterm_image_eq (hβ : 1 < β) (Fr : PisotFrame (lowFirst M) β) {s w W q p : ℕ} {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hj : ∃ j ∈ cTermResetBand β (cTermRho Fr).length s w, cTermResetAt β (cTermRho Fr) y j)
    (hj' : ∃ j ∈ cTermResetBand β (cTermRho Fr).length s w, cTermResetAt β (cTermRho Fr) y' j)
    (hLq : cTermL β s w + w / 5 ≤ q) (hqp : q ≤ p) (hpW : p + (cTermRho Fr).length ≤ W)
    (hp : cTermResetAt β (cTermRho Fr) y p)
    (hag : ∀ i, q ≤ i → i < W → digitAt β y i = digitAt β y' i) :
    cTermImage Fr s w W y = cTermImage Fr s w W y' := by
  have hagw : ∀ m n, q ≤ m → m + n ≤ W → digitsLF β y m n = digitsLF β y' m n := by
    intro m n hm hmn
    unfold digitsLF
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact hag _ (by omega) (by omega)
  have hp' : cTermResetAt β (cTermRho Fr) y' p := by
    unfold cTermResetAt at hp ⊢
    rw [← hagw p _ hqp hpW]; exact hp
  obtain ⟨j, hjr, hjle, hje⟩ := cterm_resetEnd_spec Fr hj
  obtain ⟨j', hjr', hjle', hje'⟩ := cterm_resetEnd_spec Fr hj'
  unfold cTermImage
  rw [hje, hje', cterm_image_reset hβ Fr hy hjr hp (by omega) hpW,
    cterm_image_reset hβ Fr hy' hjr' hp' (by omega) hpW, hagw _ _ (by omega) (by omega)]

/-- The digits at places `< W` of `y < β^W` are the greedy digits of `y/β^W`. -/
theorem cterm_digitAt_W (hβ : 1 < β) {y : ℝ} (hy : 0 ≤ y) {W : ℕ} (hW : y < β ^ W) {i : ℕ}
    (hi : i < W) : digitAt β y i = dg β (y / β ^ W) (W - 1 - i) := by
  have hK : y < β ^ (W - 1 + 1) := by rwa [show W - 1 + 1 = W by omega]
  have := digitAt_eq hβ hy (K := W - 1) (i := i) (by omega) hK
  rw [← this, show W - 1 + 1 = W by omega]
  rfl

theorem cterm_W_agree (hβ : 1 < β) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') {W q : ℕ}
    (hW : y < β ^ W) (hW' : y' < β ^ W)
    (h : ctermW β (y / β ^ W) (W - q) = ctermW β (y' / β ^ W) (W - q)) :
    ∀ i, q ≤ i → i < W → digitAt β y i = digitAt β y' i := by
  intro i hqi hiW
  rw [cterm_digitAt_W hβ hy hW hiW, cterm_digitAt_W hβ hy' hW' hiW]
  have hj : W - 1 - i < W - q := by omega
  have := congrArg (fun l : List ℕ => l[W - 1 - i]?) h
  simpa [ctermW, List.getElem?_map, List.getElem?_range hj] using this

end GelfondSarnak.PisotNumeration
