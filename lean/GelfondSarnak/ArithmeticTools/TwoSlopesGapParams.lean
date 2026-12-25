import GelfondSarnak.ArithmeticTools.TwoSlopesGapAssembly

/-!
# The parameters and the threshold `p₀` of the two-slope block gap

Paper, proof of Lemma `b:two-slopes`, paragraph "Comparison families": "Put
`M = q|G|(|𝒰|²+1)`, bounding the number of families below. Choose `0 < ε < 1/(1000(M+1)(J+J'+1))`.
Take `L` large enough that the probability of missing its reset word in `L` digits for any one
machine is at most `ε`. Choose `R > L` with `q^{L-R} < ε/10`. In the two-slope case require
`c > 10 q^L/ε`; along with `D_*` this fixes a threshold on the prime factors of `c`,
independently of `ℓ`." and "All lower bounds on `b` have been on a finite list after all other
parameters were fixed."

Here `1/N` with `N = 16 (J + J' + 1)(M + 1)` plays the role of the paper's `ε` (the proximity
scale of the colour progressions is `1/(8 N q^L)`), and the threshold is
`p₀ = residueGap + 4 N q^L` (`residueGap` is the paper's `D_*`). The main result is
`exists_tsGapData`: the strict block gap data exist for all admissible slopes.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata
open GelfondSarnak.Automata.ResetFrame

/-! ### Two elementary bounds for the margins -/

theorem tsDiv_ratio_le (Z N : ℕ) (hN : 0 < N) :
    ((Z / (2 * N) : ℕ) : ℝ) / (Z : ℝ) ≤ 1 / (2 * (N : ℝ)) := by
  rcases Nat.eq_zero_or_pos Z with rfl | hZ
  · simp only [Nat.zero_div, Nat.cast_zero, div_zero]
    positivity
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have h1 : ((Z / (2 * N) : ℕ) : ℝ) ≤ (Z : ℝ) / ((2 * N : ℕ) : ℝ) := Nat.cast_div_le
  rw [div_le_iff₀ hZR]
  calc ((Z / (2 * N) : ℕ) : ℝ) ≤ (Z : ℝ) / ((2 * N : ℕ) : ℝ) := h1
    _ = 1 / (2 * (N : ℝ)) * Z := by push_cast; ring

theorem tsDiv_lower (Z N : ℕ) (hN : 0 < N) :
    (Z : ℝ) / (2 * (N : ℝ)) - 1 ≤ ((Z / (2 * N) : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := Z) (show 0 < 2 * N by omega)
  have hR : (Z : ℝ) < ((Z / (2 * N) : ℕ) : ℝ) * (2 * N) + 2 * N := by exact_mod_cast h
  have hNR : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  rw [sub_le_iff_le_add, div_le_iff₀ hNR]
  linarith

theorem tsPow_ge {q : ℕ} (hq : 2 ≤ q) (K e : ℕ) (he : K ≤ e) : K ≤ q ^ e := by
  have h := Nat.lt_pow_self (n := e) (show 1 < q by omega)
  omega


/-! ### The numerical budgets -/

theorem tsBudget_half (N : ℕ) (hN : 0 < N) (A B : ℝ) (hB : 0 < B) (h : 4 * (N : ℝ) * A ≤ B) :
    2 * A / B ≤ 1 / (2 * (N : ℝ)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ hB (by positivity)]
  have e : 2 * A * (2 * (N : ℝ)) = 4 * N * A := by ring
  linarith

theorem tsBudget_aux (s cO cap : ℕ) :
    (cO : ℝ) + 1 ≤ ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1) := by
  have h1 : (cO : ℝ) + 1 ≤ (s : ℝ) + cO + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have h2 : (1 : ℝ) ≤ (cap : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) cap]
  have h3 : (0 : ℝ) ≤ (s : ℝ) + cO + 1 := by positivity
  nlinarith

theorem tsBudget_k (s cO cap : ℕ) :
    (cO : ℝ) * (5 / (2 * (16 * ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1)))) < 1 := by
  have h := tsBudget_aux s cO cap
  have hpos : (0 : ℝ) < 2 * (16 * ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1)) := by positivity
  rw [mul_div_assoc', div_lt_one hpos]
  have h0 : (0 : ℝ) ≤ cO := Nat.cast_nonneg cO
  linarith

theorem tsBudget_v (s cO cap card : ℕ) (hcard : card ≤ s + cO) :
    (card : ℝ) * (2 / (16 * ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1))) < 1 := by
  have h := tsBudget_aux s 0 cap
  have hcR : (card : ℝ) ≤ (s : ℝ) + cO := by exact_mod_cast hcard
  have hX : ((s : ℝ) + 0 + 1) * ((cap : ℝ) + 1) ≤ ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) cO]
  have hY : (s : ℝ) + cO + 1 ≤ ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ (cap : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) cap]
    have h3 : (0 : ℝ) ≤ (s : ℝ) + cO + 1 := by positivity
    nlinarith
  have hpos : (0 : ℝ) < 16 * ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1) := by positivity
  rw [mul_div_assoc', div_lt_one hpos]
  linarith

theorem tsBudget_bad (s cO cap : ℕ) (hs : 1 ≤ s) :
    (cap : ℝ) * (1 / (16 * ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1)) +
      1 / (2 * (16 * ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1)))) ≤ 1 / (8 * (s : ℝ)) := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hX : (0 : ℝ) < (s : ℝ) + cO + 1 := by positivity
  have hY : (0 : ℝ) < (cap : ℝ) + 1 := by positivity
  have e : (cap : ℝ) * (1 / (16 * ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1)) +
      1 / (2 * (16 * ((s : ℝ) + cO + 1) * ((cap : ℝ) + 1)))) =
      (3 / 32) * ((cap : ℝ) / ((cap : ℝ) + 1)) * (1 / ((s : ℝ) + cO + 1)) := by
    field_simp
    ring
  rw [e]
  have h1 : (cap : ℝ) / ((cap : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hY]; linarith
  have h2 : 1 / ((s : ℝ) + cO + 1) ≤ 1 / (s : ℝ) := by
    apply one_div_le_one_div_of_le (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) cO]
  have h3 : 0 ≤ (cap : ℝ) / ((cap : ℝ) + 1) := by positivity
  have h4 : 0 ≤ 1 / ((s : ℝ) + cO + 1) := by positivity
  calc (3 / 32) * ((cap : ℝ) / ((cap : ℝ) + 1)) * (1 / ((s : ℝ) + cO + 1))
      ≤ (3 / 32) * 1 * (1 / (s : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 h4 (by norm_num)
    _ ≤ 1 / (8 * (s : ℝ)) := by
        rw [mul_one, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

variable {q s : ℕ} {S O' : Type*} [Fintype S] [DecidableEq S] [Fintype O'] (j₀ : Fin s)
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : ({j : Fin s // j ≠ j₀} ⊕ O') → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : {j : Fin s // j ≠ j₀} ⊕ O') → Automaton q (Sf o)}
  (Ff : (o : {j : Fin s // j ≠ j₀} ⊕ O') → ResetFrame (Mf o))

/-- Paper, proof of `b:two-slopes`: there is a threshold `p₀`, depending only on `q`, `a`, the
automata and the numbers of labels, such that for all slopes `c > d ≥ 1` prime to `q` with
`(c, d) = 1` and all prime factors of `c` above `p₀` the strict block gap data exist. -/
theorem exists_tsGapData (hq : 2 ≤ q) {a : ℕ} (ha : 1 ≤ a) :
    ∃ p₀ : ℕ, ∀ c d : ℕ, ∀ hdc : d ≤ c, d < c → 1 ≤ d → Nat.Coprime c q → Nat.Coprime d q →
      Nat.Coprime c d → (∀ l : ℕ, l.Prime → l ∣ c → p₀ < l) →
      Nonempty (TSGapData j₀ F Ff (tsTwoProfile j₀ O' c d hdc) hq a) := by
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hs : 0 < s := Fin.pos j₀
  obtain ⟨cap, hcap⟩ : ∃ cap, cap = F.controlFamilyCap := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 16 * (s + Fintype.card O' + 1) * (cap + 1) := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hNdef]; positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  obtain ⟨L, -, hL⟩ := exists_common_reset_length (O := {j : Fin s // j ≠ j₀} ⊕ O') hq1
    (fun o => (Ff o).word.length) (fun o => List.length_pos_iff.mpr (Ff o).word_nonempty)
    (1 / (N : ℝ)) (by positivity)
  have hLreset : ∀ o, resetProbability q (Ff o).word.length L < 1 / (N : ℝ) := hL L le_rfl
  have hp0 : ∀ o, 0 ≤ resetProbability q (Ff o).word.length L :=
    fun o => resetProbability_nonneg hq1 _ _
  obtain ⟨R, hRdef⟩ : ∃ R, R = L + N := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (8 * (N : ℝ) * (q : ℝ) ^ L) := ⟨_, rfl⟩
  have hqL : (0 : ℝ) < (q : ℝ) ^ L := pow_pos hqR L
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ L := one_le_pow₀ (by exact_mod_cast hq1)
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    have h3 : (1 : ℝ) ≤ (N : ℝ) * (q : ℝ) ^ L := one_le_mul_of_one_le_of_one_le h2 h1
    linarith
  obtain ⟨geometry⟩ := F.exists_controlGeometry hq a ε
  refine ⟨F.residueGap + 4 * N * q ^ L, ?_⟩
  intro c d hdc hdlt hd1 hcq' hdq hcd hfac
  -- the size of `c` and the residue gap
  have hc1 : c ≠ 1 := by omega
  obtain ⟨l, hl, hlc⟩ := Nat.exists_prime_and_dvd hc1
  have hlc' : l ≤ c := Nat.le_of_dvd (by omega) hlc
  have hcbig : F.residueGap + 4 * N * q ^ L < c := lt_of_lt_of_le (hfac l hl hlc) hlc'
  have hc : 1 ≤ c := by omega
  have hgap : Nat.Coprime F.residueGap c := by
    apply Nat.coprime_of_dvd
    intro m hm hmg hmc
    have h1 := hfac m hm hmc
    have h2 : m ≤ F.residueGap := Nat.le_of_dvd F.residueGap_pos hmg
    omega
  have hcq : Nat.Coprime q c := hcq'.symm
  have hdcop : Nat.Coprime d c := hcd.symm
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hcbigR : 4 * (N : ℝ) * (q : ℝ) ^ L < c := by
    have h : 4 * N * q ^ L < c := by omega
    exact_mod_cast h
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = slopeCarryBound a c := ⟨_, rfl⟩
  -- the block length
  obtain ⟨Trob, hTrob⟩ := tsRobustThreshold F hq geometry ((a + 3) * ((c : ℝ) + 1))
  obtain ⟨Lmax, hLmax⟩ : ∃ Lmax : ℕ, ∀ g : F.transitionGroup,
      (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop g)).length +
        (F.carryControlWord hq 0 (geometry.loop g)).length ≤ Lmax :=
    ⟨Finset.univ.sup (fun g => (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop g)).length +
        (F.carryControlWord hq 0 (geometry.loop g)).length),
      fun g => Finset.le_sup (f := fun g => (F.imageControlLeft ⟨0, by omega⟩
        (geometry.loop g)).length + (F.carryControlWord hq 0 (geometry.loop g)).length)
        (Finset.mem_univ g)⟩
  obtain ⟨Kreq, hKreq⟩ : ∃ Kreq, Kreq = 4 * N * (c + 21 * (a + 1) * C₀ + 1) := ⟨_, rfl⟩
  have hKmul : 4 * N * (21 * (a + 1) * C₀) ≤ Kreq := by
    rw [hKreq]; exact Nat.mul_le_mul_left _ (by omega)
  have hKc' : 4 * N * (c + C₀ + 1) ≤ Kreq := by
    rw [hKreq]
    have : C₀ ≤ 21 * (a + 1) * C₀ := Nat.le_mul_of_pos_left _ (by positivity)
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨b, hbdef⟩ : ∃ b, b = Trob + L + Kreq + Lmax + F.residueLength c + 1 + R := ⟨_, rfl⟩
  obtain ⟨ellI, hellI⟩ : ∃ ellI : F.transitionGroup → ℕ, ∀ g, ellI g =
      b - ((F.imageControlLeft ⟨0, by omega⟩ (geometry.loop g)).length + F.residueLength c) - 1 -
        R := ⟨_, fun _ => rfl⟩
  obtain ⟨ellC, hellC⟩ : ∃ ellC : F.transitionGroup → ℕ, ∀ g, ellC g =
      b - ((F.carryControlWord hq 0 (geometry.loop g)).length + F.residueLength c) - 1 - R :=
    ⟨_, fun _ => rfl⟩
  have hIge : ∀ g, Trob + L + Kreq ≤ ellI g := fun g => by
    have := hLmax g; rw [hellI g]; omega
  have hCge : ∀ g, L + Kreq ≤ ellC g := fun g => by
    have := hLmax g; rw [hellC g]; omega
  have hIb : ∀ g, ellI g + ((F.imageControlLeft ⟨0, by omega⟩ (geometry.loop g)).length +
      F.residueLength c) + 1 + R = b := fun g => by
    have := hLmax g; rw [hellI g]; omega
  have hCb : ∀ g, ellC g + ((F.carryControlWord hq 0 (geometry.loop g)).length +
      F.residueLength c) + 1 + R = b := fun g => by
    have := hLmax g; rw [hellC g]; omega
  -- the cuts below the families are large
  have hZ₀ : ∀ e, L + Kreq ≤ e → Kreq ≤ q ^ (e - L) := fun e he => tsPow_ge hq _ _ (by omega)
  have hN16 : 16 ≤ N := by
    rw [hNdef]
    have h1 : 1 ≤ (s + Fintype.card O' + 1) * (cap + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 16 = 16 * 1 := by ring
      _ ≤ 16 * ((s + Fintype.card O' + 1) * (cap + 1)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have hKC : 25 * (a + 1) * C₀ ≤ Kreq := by
    have h1 : 25 * ((a + 1) * C₀) ≤ (4 * N * 21) * ((a + 1) * C₀) :=
      Nat.mul_le_mul_right _ (by omega)
    calc 25 * (a + 1) * C₀ = 25 * ((a + 1) * C₀) := by ring
      _ ≤ (4 * N * 21) * ((a + 1) * C₀) := h1
      _ = 4 * N * (21 * (a + 1) * C₀) := by ring
      _ ≤ Kreq := hKmul
  have hKc : 4 * N * c ≤ Kreq := by
    rw [hKreq]
    exact Nat.mul_le_mul_left _ (by omega)
  -- the margins
  obtain ⟨mgnI, hmgnI⟩ : ∃ mgnI : F.transitionGroup → ℕ, ∀ g,
      mgnI g = q ^ (ellI g - L) / (2 * N) := ⟨_, fun _ => rfl⟩
  obtain ⟨mgnC, hmgnC⟩ : ∃ mgnC : F.transitionGroup → ℕ, ∀ g,
      mgnC g = q ^ (ellC g - L) / (2 * N) := ⟨_, fun _ => rfl⟩
  -- one label's middle failure in a family
  have hterm : ∀ e (mgn : ℕ), L + Kreq ≤ e → mgn = q ^ (e - L) / (2 * N) →
      ∀ o, resetProbability q (Ff o).word.length L +
        ((mgn : ℝ) + 2 * c) / (q ^ (e - L) : ℕ) + 2 * (q ^ L : ℕ) / c ≤ 5 / (2 * (N : ℝ)) := by
    intro e mgn he hmgn o
    have hZ := hZ₀ e he
    have hZpos : 0 < q ^ (e - L) := pow_pos hq0 _
    have hZR : (0 : ℝ) < (q ^ (e - L) : ℕ) := by exact_mod_cast hZpos
    have h1 := (hLreset o).le
    have h2 : (mgn : ℝ) / (q ^ (e - L) : ℕ) ≤ 1 / (2 * (N : ℝ)) := by
      rw [hmgn]; exact tsDiv_ratio_le _ N hNpos
    have h3 : 2 * (c : ℝ) / (q ^ (e - L) : ℕ) ≤ 1 / (2 * (N : ℝ)) := by
      have hK : (4 * (N : ℝ) * c) ≤ (q ^ (e - L) : ℕ) := by
        exact_mod_cast hKc.trans hZ
      exact tsBudget_half N hNpos _ _ hZR hK
    have h4 : 2 * ((q ^ L : ℕ) : ℝ) / c ≤ 1 / (2 * (N : ℝ)) := by
      apply tsBudget_half N hNpos _ _ hcR
      push_cast
      linarith
    have e1 : ((mgn : ℝ) + 2 * c) / (q ^ (e - L) : ℕ) =
        (mgn : ℝ) / (q ^ (e - L) : ℕ) + 2 * (c : ℝ) / (q ^ (e - L) : ℕ) := by ring
    rw [e1]
    have e2 : (5 : ℝ) / (2 * N) = 1 / N + 1 / (2 * N) + 1 / (2 * N) + 1 / (2 * N) := by
      field_simp; ring
    rw [e2]
    linarith
  have hk_sum : ∀ e (mgn : ℕ), L + Kreq ≤ e → mgn = q ^ (e - L) / (2 * N) →
      ∑ o : O', (resetProbability q (Ff (Sum.inr o)).word.length L +
        ((mgn : ℝ) + 2 * c) / (q ^ (e - L) : ℕ) + 2 * (q ^ L : ℕ) / c) < 1 := by
    intro e mgn he hmgn
    calc _ ≤ ∑ _o : O', 5 / (2 * (N : ℝ)) :=
          Finset.sum_le_sum fun o _ => hterm e mgn he hmgn (Sum.inr o)
      _ = (Fintype.card O' : ℝ) * (5 / (2 * (N : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < 1 := by
          have hN' : (N : ℝ) = 16 * ((s : ℝ) + Fintype.card O' + 1) * ((cap : ℝ) + 1) := by
            rw [hNdef]; push_cast; ring
          rw [hN']
          exact tsBudget_k s (Fintype.card O') cap
  -- the parameters
  let P : TSGapParams j₀ F Ff hq a c := {
    ε := ε
    ε_pos := hε
    ε_le := hε1
    geometry := geometry
    L := L
    R := R
    b := b
    LR := by rw [hRdef]; omega
    Rb := by rw [hbdef]; omega
    ellI := ellI
    ellC := ellC
    mgnI := mgnI
    mgnC := mgnC
    ellI_total := hIb
    ellC_total := hCb
    L_ellI := fun g => by have := hIge g; omega
    L_ellC := fun g => by have := hCge g; omega
    robust := fun g => hTrob (ellI g) (by have := hIge g; omega)
    carry_room := fun g => by
      rw [← hC₀]
      have h1 := hZ₀ (ellC g) (hCge g)
      have h2 : q ^ (ellC g - L) ≤ q ^ ellC g := Nat.pow_le_pow_right hq0 (Nat.sub_le _ _)
      omega
    mgnI_ge := fun g => by
      have hZ := hZ₀ (ellI g) (by have := hIge g; omega)
      have hlow := tsDiv_lower (q ^ (ellI g - L)) N hNpos
      have hsplit : (q : ℝ) ^ ellI g = (q : ℝ) ^ L * ((q ^ (ellI g - L) : ℕ) : ℝ) := by
        push_cast
        rw [← pow_add]
        congr 1
        have := hIge g
        omega
      have hKR : (4 * (N : ℝ) * (c + C₀ + 1)) ≤ ((q ^ (ellI g - L) : ℕ) : ℝ) := by
        exact_mod_cast hKc'.trans hZ
      have hε' : (q : ℝ) ^ ellI g * (2 * ε) = ((q ^ (ellI g - L) : ℕ) : ℝ) / (4 * N) := by
        rw [hsplit, hεdef]
        field_simp
        ring
      show (q : ℝ) ^ ellI g * (2 * ε) + c + slopeCarryBound a c ≤ (mgnI g : ℝ)
      rw [← hC₀, hmgnI g, hε']
      have : ((q ^ (ellI g - L) : ℕ) : ℝ) / (2 * (N : ℝ)) =
          ((q ^ (ellI g - L) : ℕ) : ℝ) / (4 * N) + ((q ^ (ellI g - L) : ℕ) : ℝ) / (4 * N) := by
        field_simp; ring
      have h4 : (c : ℝ) + C₀ + 1 ≤ ((q ^ (ellI g - L) : ℕ) : ℝ) / (4 * N) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    mgnC_ge := fun g => by
      have hZ := hZ₀ (ellC g) (hCge g)
      rw [← hC₀, hmgnC g, Nat.le_div_iff_mul_le (by omega)]
      have h1 : (c + 20 * a * C₀ + C₀) * (2 * N) ≤ Kreq := by
        rw [hKreq]
        have h2 : c + 20 * a * C₀ + C₀ ≤ 2 * (c + 21 * (a + 1) * C₀ + 1) := by
          have : 20 * a * C₀ + C₀ ≤ 42 * (a + 1) * C₀ := by
            have h3 : 20 * a * C₀ + C₀ = (20 * a + 1) * C₀ := by ring
            rw [h3]
            exact Nat.mul_le_mul_right _ (by omega)
          have h4 : 2 * (c + 21 * (a + 1) * C₀ + 1) = 2 * c + 42 * (a + 1) * C₀ + 2 := by ring
          omega
        calc (c + 20 * a * C₀ + C₀) * (2 * N)
            ≤ 2 * (c + 21 * (a + 1) * C₀ + 1) * (2 * N) := Nat.mul_le_mul_right _ h2
          _ = 4 * N * (c + 21 * (a + 1) * C₀ + 1) := by ring
      omega
    mgnI_le := fun g => by rw [hmgnI g]; exact Nat.div_le_self _ _
    mgnC_le := fun g => by rw [hmgnC g]; exact Nat.div_le_self _ _
    kI_budget := fun g => hk_sum (ellI g) (mgnI g) (by have := hIge g; omega) (hmgnI g)
    kC_budget := fun g => hk_sum (ellC g) (mgnC g) (hCge g) (hmgnC g)
    v_budget := by
      have hqN : (N : ℝ) ≤ ((q ^ (R - L) : ℕ) : ℝ) := by
        have h : N ≤ q ^ (R - L) := tsPow_ge hq N (R - L) (by rw [hRdef]; omega)
        exact_mod_cast h
      have hterm' : ∀ o, resetProbability q (Ff o).word.length L +
          (1 : ℝ) / (q ^ (R - L) : ℕ) ≤ 2 / (N : ℝ) := by
        intro o
        have h1 := (hLreset o).le
        have h2 : (1 : ℝ) / (q ^ (R - L) : ℕ) ≤ 1 / N :=
          one_div_le_one_div_of_le hNR hqN
        have e : (2 : ℝ) / N = 1 / N + 1 / N := by ring
        rw [e]
        linarith
      calc _ ≤ ∑ _o : {j : Fin s // j ≠ j₀} ⊕ O', 2 / (N : ℝ) :=
            Finset.sum_le_sum fun o _ => hterm' o
        _ = (Fintype.card ({j : Fin s // j ≠ j₀} ⊕ O') : ℝ) * (2 / (N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < 1 := by
            have hcardO : Fintype.card ({j : Fin s // j ≠ j₀} ⊕ O') ≤ s + Fintype.card O' := by
              rw [Fintype.card_sum]
              have : Fintype.card {j : Fin s // j ≠ j₀} ≤ s := by
                simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin s => j ≠ j₀)
              omega
            have hN' : (N : ℝ) = 16 * ((s : ℝ) + Fintype.card O' + 1) * ((cap : ℝ) + 1) := by
              rw [hNdef]; push_cast; ring
            rw [hN']
            exact tsBudget_v s (Fintype.card O') cap _ hcardO }
  refine ⟨{
    blockLength := P.b
    blockLength_pos := by show 0 < b; rw [hbdef]; omega
    bad := P.bad
    bad_fraction := ?_
    gap := tsBlockGap_of_params j₀ F Ff hq ha hc hdc hcq hgap hdcop hcq' hdq P }⟩
  -- the budget of the bad sets
  intro j hj
  have hbadj : P.bad j = originalResetBadSet P.test hq0 (Ff (Sum.inl ⟨j, hj⟩)).resetDigits := by
    unfold TSGapParams.bad
    split_ifs with h
    · exact absurd h hj
    · rfl
  rw [hbadj]
  have hfrac := originalResetBadSet_fraction P.test (pow_pos hq0 P.b) hq0
    (Ff (Sum.inl ⟨j, hj⟩)).resetDigits
  have hmargin : ∀ τ, ((P.test τ).margin : ℝ) / ((P.test τ).cut : ℝ) ≤ 1 / (2 * (N : ℝ)) := by
    rintro ⟨_ | _, _, g⟩
    · show ((mgnC g : ℕ) : ℝ) / ((q ^ (ellC g - L) : ℕ) : ℝ) ≤ _
      rw [hmgnC g]; exact tsDiv_ratio_le _ N hNpos
    · show ((mgnI g : ℕ) : ℝ) / ((q ^ (ellI g - L) : ℕ) : ℝ) ≤ _
      rw [hmgnI g]; exact tsDiv_ratio_le _ N hNpos
  have hcardτ : Fintype.card (F.ControlFamily ε) ≤ cap := by
    rw [hcap]; exact F.card_controlFamily_le_cap ε
  refine hfrac.trans ?_
  calc ∑ τ, (resetProbability q (Ff (Sum.inl ⟨j, hj⟩)).word.length P.L +
          ((P.test τ).margin : ℝ) / ((P.test τ).cut : ℝ))
      ≤ ∑ _τ : F.ControlFamily ε, (1 / (N : ℝ) + 1 / (2 * (N : ℝ))) :=
        Finset.sum_le_sum fun τ _ => add_le_add (hLreset _).le (hmargin τ)
    _ = (Fintype.card (F.ControlFamily ε) : ℝ) * (1 / (N : ℝ) + 1 / (2 * (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (cap : ℝ) * (1 / (N : ℝ) + 1 / (2 * (N : ℝ))) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcardτ)
        positivity
    _ ≤ 1 / (8 * (s : ℝ)) := by
        have hN' : (N : ℝ) = 16 * ((s : ℝ) + Fintype.card O' + 1) * ((cap : ℝ) + 1) := by
          rw [hNdef]; push_cast; ring
        rw [hN']
        exact tsBudget_bad s (Fintype.card O') cap hs

end GelfondSarnak.ArithmeticTools
