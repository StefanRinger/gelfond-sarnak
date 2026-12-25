import GelfondSarnak.Pisot.IntChangeChain

/-!
# The average over cycle powers at one input (Appendix E, proof of `d:pisot-integer-change`)

"For any fixed vector of cycle powers ... Average independently over uniform cycle powers. The
summand at `n'` is a matrix coefficient of a product of independent class averages, with fixed
intermediate permutations. Since `|Φ| ≤ ‖Ψ‖_∞` and `‖Ψ₀‖ = O(1)`, the average is
`O((1 − ε₁)^{c₀m/2})` on `c₀m/2` successes."

* `table_pair_rep'`: `table_pair_rep` with the start states given by their values.
* `norm_avg_coeff_le`: averaging matrix coefficients `c ∑_x Φ(x) G_ω(x)`.
* `norm_avg_class_le`: the contraction of the cycle average at a contracting class.
* `avg_pair_change_le`: for the changed integers `n'_ω` of one input `n`, the average over all
  cycle powers of the summand is at most `B₁B₂|V₀|²‖Ψ‖(1 − ε₁')^{#successes}`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata Finset

noncomputable section

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

theorem table_pair_rep' (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) {H₁ H₂ : ℕ}
    (tab₁ : TermTable β S H₁) (tab₂ : TermTable β S H₂) (I₁ : Fin H₁ → ℕ) (I₂ : Fin H₂ → ℕ)
    (L : ℕ) {u₁ u₂ R₁ R₂ : ℕ} (hz₁ : zAt Fr u₁ R₁) (hz₂ : zAt Fr u₂ R₂) (hLR₁ : L ≤ R₁)
    (hLR₂ : L ≤ R₂) (hRT₁ : R₁ + Fr.z.length ≤ max L (topPlace β (u₁ : ℝ)) + 1)
    (hRT₂ : R₂ + Fr.z.length ≤ max L (topPlace β (u₂ : ℝ)) + 1) (y₁ y₂ : Fr.V0)
    (hy₁ : (y₁ : S → S) = (lowFirst M).run (toLetters β (digitsLF β (u₁ : ℝ) L (R₁ - L)) ++ Fr.z) id)
    (hy₂ : (y₂ : S → S) = (lowFirst M).run (toLetters β (digitsLF β (u₂ : ℝ) L (R₂ - L)) ++ Fr.z) id) :
    (finalTable M tab₁ I₁ L u₁ - orbitTable Fr tab₁ I₁ L u₁) *
        (starRingEnd ℂ) (finalTable M tab₂ I₂ L u₂) =
      ∑ x : Fr.V0 × Fr.V0,
        (tab₁ (fun j => lowerWord β (u₁ + I₁ j) L)
            (Fr.frameMap ((lowFirst M).image Fr.V0 (toLetters β (digitsLF β (u₁ : ℝ)
              (R₁ + Fr.z.length) (termHeight β S u₁ L + 1 - (R₁ + Fr.z.length))))) x.1) *
          (starRingEnd ℂ) (tab₂ (fun j => lowerWord β (u₂ + I₂ j) L)
            (Fr.frameMap ((lowFirst M).image Fr.V0 (toLetters β (digitsLF β (u₂ : ℝ)
              (R₂ + Fr.z.length) (termHeight β S u₂ L + 1 - (R₂ + Fr.z.length))))) x.2))) *
        permOp (Fr.toPerm (Fr.gAct Fr.V0 (toLetters β (digitsLF β (u₁ : ℝ) (R₁ + Fr.z.length)
              (termHeight β S u₁ L + 1 - (R₁ + Fr.z.length))))))
            (Fr.toPerm (Fr.gAct Fr.V0 (toLetters β (digitsLF β (u₂ : ℝ) (R₂ + Fr.z.length)
              (termHeight β S u₂ L + 1 - (R₂ + Fr.z.length))))))
          (Fr.startVec y₁ y₂) x := by
  rw [table_pair_rep hP Fr tab₁ tab₂ I₁ I₂ L hz₁ hz₂ hLR₁ hLR₂ hRT₁ hRT₂]
  have e₁ : (⟨(lowFirst M).run (toLetters β (digitsLF β (u₁ : ℝ) L (R₁ - L)) ++ Fr.z) id,
      by rw [Automaton.run_append]; exact Fr.run_z_mem _⟩ : Fr.V0) = y₁ := Subtype.ext hy₁.symm
  have e₂ : (⟨(lowFirst M).run (toLetters β (digitsLF β (u₂ : ℝ) L (R₂ - L)) ++ Fr.z) id,
      by rw [Automaton.run_append]; exact Fr.run_z_mem _⟩ : Fr.V0) = y₂ := Subtype.ext hy₂.symm
  rw [e₁, e₂]

theorem norm_avg_coeff_le {X Ω : Type} [Fintype X] [Fintype Ω] (F : Ω → ℂ) (c : ℂ)
    (hc : ‖c‖ ≤ 1) (Φ : X → ℂ) {B : ℝ} (hB : 0 ≤ B) (hΦ : ∀ x, ‖Φ x‖ ≤ B)
    (G : Ω → EuclideanSpace ℂ X) (hF : ∀ ω, F ω = c * ∑ x, Φ x * G ω x) (r : ℂ) :
    ‖r * ∑ ω, F ω‖ ≤ B * Fintype.card X * ‖r • ∑ ω, G ω‖ := by
  have e : r * ∑ ω, F ω = c * ∑ x, Φ x * (r • ∑ ω, G ω) x := by
    have h1 : ∀ x, (r • ∑ ω, G ω) x = r * ∑ ω, G ω x := fun x => by simp [PiLp.smul_apply]
    simp only [hF, h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => by ring
  have h2 : ‖∑ x, Φ x * (r • ∑ ω, G ω) x‖ ≤ ∑ _x : X, B * ‖r • ∑ ω, G ω‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hΦ x) (PiLp.norm_apply_le _ x) (norm_nonneg _) hB
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [e, norm_mul]
  calc ‖c‖ * ‖∑ x, Φ x * (r • ∑ ω, G ω) x‖ ≤ 1 * (↑(Fintype.card X) * (B * ‖r • ∑ ω, G ω‖)) :=
        mul_le_mul hc h2 (norm_nonneg _) zero_le_one
    _ = B * Fintype.card X * ‖r • ∑ ω, G ω‖ := by ring

theorem exp_eq_ePhase (θ : ℝ) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (θ * k)) = ePhase (θ * k) := by
  unfold ePhase
  push_cast
  ring_nf

/-- Paper, Appendix E, Lemma `d:pisot-trial`, (d:trial-unitaries), averaged along a cycle: at a
contracting class the average over the cycle powers contracts by `1 − ε₁` on `𝓗 ⊗ ℂ^{V₀}`. -/
theorem norm_avg_class_le (Fr : PisotFrame (lowFirst M) β) {p q C₀ : ℕ} {ε₁ : ℝ}
    {cls : WPair β → Finset (WPair β)} (hpart : IsBandPartition M p q C₀ cls) {P : ℕ}
    (hP0 : 0 < P) {W : WPair β} (hdvd : (cls W).card ∣ P) {U₁ U₂ : Finset (S → S)}
    (hU₁ : MinImage (lowFirst M) β U₁) (hU₂ : MinImage (lowFirst M) β U₂) (θ : ℝ) (k : ℕ)
    {sh : Shp β} (hsh : shp Fr p q C₀ ε₁ cls W = some sh) (hc : ShpContr Fr ε₁ cls W sh)
    {v : EuclideanSpace ℂ (Fr.V0 × Fr.V0)} (hv : v ∈ perpSub (V₂ := Fr.V0) Fr.frameK) :
    ‖((P : ℂ))⁻¹ • ∑ c : Fin P, ePhase (θ * trPow β k (dlt Fr p q C₀ ε₁ cls W c)) •
        permOp (Fr.toPerm (Fr.gAct U₁ (mid sh.1 sh.2.1 (cyc (cls W) W c).1)))
          (Fr.toPerm (Fr.gAct U₂ (mid sh.2.2.1 sh.2.2.2.1 (cyc (cls W) W c).2))) v‖ ≤
      (1 - ε₁) * ‖v‖ := by
  have hd : ∀ c : ℕ, dlt Fr p q C₀ ε₁ cls W c = sh.2.2.2.2 (cyc (cls W) W c) := by
    intro c; unfold dlt; rw [hsh]
  rw [Finset.sum_congr rfl fun (c : Fin P) _ => by rw [hd c]]
  have := avg_cyc (hpart.1 W) hP0 hdvd (fun w' => ePhase (θ * trPow β k (sh.2.2.2.2 w')) •
    permOp (Fr.toPerm (Fr.gAct U₁ (mid sh.1 sh.2.1 w'.1)))
      (Fr.toPerm (Fr.gAct U₂ (mid sh.2.2.1 sh.2.2.2.1 w'.2))) v)
  rw [this]
  exact hc θ k U₁ U₂ hU₁ hU₂ v hv

/-- The summand at a changed input pair whose upper words are chain words. -/
theorem rep_of_chains (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) {H₁ H₂ : ℕ}
    (tab₁ : TermTable β S H₁) (tab₂ : TermTable β S H₂) (I₁ : Fin H₁ → ℕ) (I₂ : Fin H₂ → ℕ)
    (L : ℕ) {u₁ u₂ R₁ R₂ : ℕ} (hz₁ : zAt Fr u₁ R₁) (hz₂ : zAt Fr u₂ R₂) (hLR₁ : L ≤ R₁)
    (hLR₂ : L ≤ R₂) (hRT₁ : R₁ + Fr.z.length ≤ max L (topPlace β (u₁ : ℝ)) + 1)
    (hRT₂ : R₂ + Fr.z.length ≤ max L (topPlace β (u₂ : ℝ)) + 1) (y₁ y₂ : Fr.V0)
    (hy₁ : (y₁ : S → S) =
      (lowFirst M).run (toLetters β (digitsLF β (u₁ : ℝ) L (R₁ - L)) ++ Fr.z) id)
    (hy₂ : (y₂ : S → S) =
      (lowFirst M).run (toLetters β (digitsLF β (u₂ : ℝ) L (R₂ - L)) ++ Fr.z) id)
    {lw₁ : Fin H₁ → List (Dig β)} {lw₂ : Fin H₂ → List (Dig β)}
    (hlw₁ : ∀ k, lowerWord β (u₁ + I₁ k) L = lw₁ k) (hlw₂ : ∀ k, lowerWord β (u₂ + I₂ k) L = lw₂ k)
    {P m : ℕ} (ω : Fin m → Fin P) {piece₁ mid0₁ piece₂ mid0₂ : ℕ → List (Dig β)}
    {mid₁ mid₂ : ℕ → Fin P → List (Dig β)}
    (h₁ : PisotFrame.ChainOK (N := lowFirst M) (β := β) piece₁ mid0₁ mid₁)
    (h₂ : PisotFrame.ChainOK (N := lowFirst M) (β := β) piece₂ mid0₂ mid₂)
    (hc₁ : toLetters β (digitsLF β (u₁ : ℝ) (R₁ + Fr.z.length)
      (termHeight β S u₁ L + 1 - (R₁ + Fr.z.length))) = chainWord piece₁ mid₁ m ω)
    (hc₂ : toLetters β (digitsLF β (u₂ : ℝ) (R₂ + Fr.z.length)
      (termHeight β S u₂ L + 1 - (R₂ + Fr.z.length))) = chainWord piece₂ mid₂ m ω) :
    (finalTable M tab₁ I₁ L u₁ - orbitTable Fr tab₁ I₁ L u₁) *
        (starRingEnd ℂ) (finalTable M tab₂ I₂ L u₂) =
      ∑ x : Fr.V0 × Fr.V0, (tab₁ lw₁ (Fr.frameMap (Fr.entImg piece₁ mid0₁ m) x.1) *
          (starRingEnd ℂ) (tab₂ lw₂ (Fr.frameMap (Fr.entImg piece₂ mid0₂ m) x.2))) *
        chainOp (fun j => permOp (Fr.pieceP piece₁ mid0₁ j) (Fr.pieceP piece₂ mid0₂ j))
          (fun j c => permOp (Fr.midP piece₁ mid0₁ mid₁ j c) (Fr.midP piece₂ mid0₂ mid₂ j c)) m ω
          (Fr.startVec y₁ y₂) x := by
  rw [table_pair_rep' hP Fr tab₁ tab₂ I₁ I₂ L hz₁ hz₂ hLR₁ hLR₂ hRT₁ hRT₂ y₁ y₂ hy₁ hy₂, hc₁, hc₂,
    PisotFrame.image_chainWord (F := Fr) h₁, PisotFrame.image_chainWord (F := Fr) h₂,
    PisotFrame.permOp_chainWord h₁ h₂]
  have e₁ : (fun j => lowerWord β (u₁ + I₁ j) L) = lw₁ := funext hlw₁
  have e₂ : (fun j => lowerWord β (u₂ + I₂ j) L) = lw₂ := funext hlw₂
  rw [e₁, e₂]

/-- The average over all cycle powers of matrix coefficients of chain products. -/
theorem avg_chain_le (Fr : PisotFrame (lowFirst M) β) {H₁ H₂ : ℕ} (tab₁ : TermTable β S H₁)
    (tab₂ : TermTable β S H₂) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ lw lw' T T', ‖tab₁ lw T * (starRingEnd ℂ) (tab₂ lw' T')‖ ≤ B)
    (lw₁ : Fin H₁ → List (Dig β)) (lw₂ : Fin H₂ → List (Dig β)) {P m : ℕ} (hP0 : 0 < P)
    {piece₁ mid0₁ piece₂ mid0₂ : ℕ → List (Dig β)} {mid₁ mid₂ : ℕ → Fin P → List (Dig β)}
    (h₁ : PisotFrame.ChainOK (N := lowFirst M) (β := β) piece₁ mid0₁ mid₁)
    (h₂ : PisotFrame.ChainOK (N := lowFirst M) (β := β) piece₂ mid0₂ mid₂)
    (φ : ℕ → Fin P → ℝ) (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j)
    (hκ : ∀ j, ∀ v ∈ perpSub (V₂ := Fr.V0) Fr.frameK,
      ‖((P : ℂ))⁻¹ • ∑ c, ePhase (φ j c) •
        permOp (Fr.midP piece₁ mid0₁ mid₁ j c) (Fr.midP piece₂ mid0₂ mid₂ j c) v‖ ≤ κ j * ‖v‖)
    (y₁ y₂ : Fr.V0) (c : ℂ) (hc : ‖c‖ ≤ 1) (F : (Fin m → Fin P) → ℂ)
    (hF : ∀ ω, F ω = c * ∑ x : Fr.V0 × Fr.V0,
      (tab₁ lw₁ (Fr.frameMap (Fr.entImg piece₁ mid0₁ m) x.1) *
          (starRingEnd ℂ) (tab₂ lw₂ (Fr.frameMap (Fr.entImg piece₂ mid0₂ m) x.2))) *
        chainOp (fun j => permOp (Fr.pieceP piece₁ mid0₁ j) (Fr.pieceP piece₂ mid0₂ j))
          (fun j c => ePhase (φ j c) •
            permOp (Fr.midP piece₁ mid0₁ mid₁ j c) (Fr.midP piece₂ mid0₂ mid₂ j c)) m ω
          (Fr.startVec y₁ y₂) x) :
    ‖((P : ℂ) ^ m)⁻¹ * ∑ ω, F ω‖ ≤
      B * Fintype.card (Fr.V0 × Fr.V0) * ((∏ j ∈ range m, κ j) * ‖Fr.startVec y₁ y₂‖) := by
  refine (norm_avg_coeff_le F c hc _ hB0 (fun x => hB _ _ _ _) _ hF _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hA : ∀ j, ∀ v ∈ perpSub (V₂ := Fr.V0) Fr.frameK,
      permOp (Fr.pieceP piece₁ mid0₁ j) (Fr.pieceP piece₂ mid0₂ j) v ∈
          perpSub (V₂ := Fr.V0) Fr.frameK ∧
        ‖permOp (Fr.pieceP piece₁ mid0₁ j) (Fr.pieceP piece₂ mid0₂ j) v‖ ≤ ‖v‖ :=
    fun j v hv => ⟨permOp_mem (fun k hk => Fr.conj_mem_frameK
      (PisotFrame.pieceP_mem h₁ j) hk) _ hv, (norm_permOp _ _ _).le⟩
  have hT : ∀ j (c : Fin P), ∀ v ∈ perpSub (V₂ := Fr.V0) Fr.frameK,
      (ePhase (φ j c) • permOp (Fr.midP piece₁ mid0₁ mid₁ j c) (Fr.midP piece₂ mid0₂ mid₂ j c)) v ∈
        perpSub (V₂ := Fr.V0) Fr.frameK := by
    intro j c v hv
    rw [ContinuousLinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (permOp_mem (fun k hk => Fr.conj_mem_frameK
      (PisotFrame.midP_mem h₁ j c) hk) _ hv)
  have hκ' : ∀ j, ∀ v ∈ perpSub (V₂ := Fr.V0) Fr.frameK,
      ‖((P : ℂ))⁻¹ • ∑ c, (ePhase (φ j c) •
        permOp (Fr.midP piece₁ mid0₁ mid₁ j c) (Fr.midP piece₂ mid0₂ mid₂ j c)) v‖ ≤
        κ j * ‖v‖ := by
    intro j v hv
    simpa only [ContinuousLinearMap.smul_apply] using hκ j v hv
  exact (norm_avg_chainOp_le _ _ hP0 _ hA hT κ hκ0 hκ' m _ (Fr.startVec_mem y₁ y₂)).2

theorem midP_midC_some (Fr : PisotFrame (lowFirst M) β) {p q C₀ : ℕ} {ε₁ : ℝ}
    {cls : WPair β → Finset (WPair β)} {spl : Shp β → ℕ × ℕ} {sel : WPair β → List (Dig β)}
    {Wf : ℕ → WPair β} {m P : ℕ} (piece mid0' : ℕ → List (Dig β)) {j : ℕ} (hj : j < m)
    {sh : Shp β} (hsh : shp Fr p q C₀ ε₁ cls (Wf j) = some sh) (c : Fin P) :
    Fr.midP piece mid0' (midC Fr p q C₀ ε₁ cls spl sel Wf m) j c =
      Fr.toPerm (Fr.gAct (Fr.entImg piece mid0' j)
        (mid (spl sh).1 (spl sh).2 (sel (cyc (cls (Wf j)) (Wf j) c)))) := by
  unfold PisotFrame.midP midC
  rw [midOf_some Fr p q C₀ ε₁ cls spl Wf m _ hj hsh]

open Classical in
/-- The class averages along the chain: contraction by `1 − ε₁'` at contracting centers. -/
theorem class_avg_bound (Fr : PisotFrame (lowFirst M) β) {p q C₀ : ℕ} {ε₁ : ℝ}
    {cls : WPair β → Finset (WPair β)} (hpart : IsBandPartition M p q C₀ cls) {P m : ℕ}
    (hP0 : 0 < P) {Wf : ℕ → WPair β} (hdvd : ∀ j < m, (cls (Wf j)).card ∣ P)
    {piece₁ mid0₁ piece₂ mid0₂ : ℕ → List (Dig β)}
    (h₁ : PisotFrame.ChainOK (N := lowFirst M) (β := β) piece₁ mid0₁
      (midC (P := P) Fr p q C₀ ε₁ cls (fun sh => (sh.1, sh.2.1)) Prod.fst Wf m))
    (h₂ : PisotFrame.ChainOK (N := lowFirst M) (β := β) piece₂ mid0₂
      (midC (P := P) Fr p q C₀ ε₁ cls (fun sh => (sh.2.2.1, sh.2.2.2.1)) Prod.snd Wf m))
    (θ : ℝ) (a : ℕ → ℕ) :
    ∀ j, ∀ v ∈ perpSub (V₂ := Fr.V0) Fr.frameK,
      ‖((P : ℂ))⁻¹ • ∑ c : Fin P, ePhase (θ * trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) c)) •
        permOp (Fr.midP piece₁ mid0₁
          (midC (P := P) Fr p q C₀ ε₁ cls (fun sh => (sh.1, sh.2.1)) Prod.fst Wf m) j c)
          (Fr.midP piece₂ mid0₂
            (midC (P := P) Fr p q C₀ ε₁ cls (fun sh => (sh.2.2.1, sh.2.2.2.1)) Prod.snd Wf m)
            j c) v‖ ≤
        (if j < m ∧ Contracts Fr p q C₀ ε₁ cls (Wf j) then 1 - min ε₁ (1 / 2) else 1) * ‖v‖ := by
  intro j v hv
  by_cases hj : j < m ∧ Contracts Fr p q C₀ ε₁ cls (Wf j)
  · obtain ⟨sh, hsh, hcon⟩ := shp_contr Fr hj.2
    have e₁ := fun (piece mid0' : ℕ → List (Dig β)) => midP_midC_some (P := P)
      (spl := fun sh => (sh.1, sh.2.1)) (sel := Prod.fst) Fr piece mid0' hj.1 hsh
    have e₂ := fun (piece mid0' : ℕ → List (Dig β)) => midP_midC_some (P := P)
      (spl := fun sh => (sh.2.2.1, sh.2.2.2.1)) (sel := Prod.snd) Fr piece mid0' hj.1 hsh
    simp only [e₁, e₂]
    rw [if_pos hj]
    refine (norm_avg_class_le Fr hpart hP0 (hdvd j hj.1)
      (PisotFrame.entImg_min (F := Fr) h₁ j) (PisotFrame.entImg_min (F := Fr) h₂ j) θ (a j)
      hsh hcon hv).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ε₁ (1 / 2)]) (norm_nonneg _)
  · rw [if_neg hj, one_mul, norm_smul]
    have hsum : ‖∑ c : Fin P, ePhase (θ * trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) c)) •
        permOp (Fr.midP piece₁ mid0₁
          (midC (P := P) Fr p q C₀ ε₁ cls (fun sh => (sh.1, sh.2.1)) Prod.fst Wf m) j c)
          (Fr.midP piece₂ mid0₂
            (midC (P := P) Fr p q C₀ ε₁ cls (fun sh => (sh.2.2.1, sh.2.2.2.1)) Prod.snd Wf m)
            j c) v‖ ≤ ∑ _c : Fin P, ‖v‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [norm_smul, norm_ePhase, one_mul, norm_permOp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
    rw [norm_inv, Complex.norm_natCast]
    calc (P : ℝ)⁻¹ * _ ≤ (P : ℝ)⁻¹ * (P * ‖v‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ‖v‖ := by field_simp

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper, Appendix E, proof of `d:pisot-integer-change` ("Average independently over uniform
cycle powers ... the average is `O((1 − ε₁)^{c₀m/2})`"): at an input `n` whose bands at the
centers `a_j` form the pairs `W_j`, with resets, common upper words and remainders away from the
caps, the average of the summand over all cycle powers `ω` at the changed inputs
`n'_ω = n + Σ_j Tr(β^{a_j} δ_j(ω_j))` is at most `B₁B₂|V₀|² ∑‖Ψ‖ (1 − ε₁')^{#successes}`. -/
theorem avg_pair_change_le [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (Fr : PisotFrame (lowFirst M) β) {p q C₀ : ℕ} {ε₁ : ℝ} {cls : WPair β → Finset (WPair β)}
    (hpart : IsBandPartition M p q C₀ cls) {H₁ H₂ : ℕ} (tab₁ : TermTable β S H₁)
    (tab₂ : TermTable β S H₂) {Bd₁ Bd₂ : ℝ} (hB₁ : ∀ lw T, ‖tab₁ lw T‖ ≤ Bd₁)
    (hB₂ : ∀ lw T, ‖tab₂ lw T‖ ≤ Bd₂) (I₁ : Fin H₁ → ℕ) (I₂ : Fin H₂ → ℕ)
    {L Lc m R₁ R₂ P : ℕ} {a : ℕ → ℕ} {Wf : ℕ → WPair β} (hP0 : 0 < P)
    (hdvd : ∀ j < m, (cls (Wf j)).card ∣ P) {n b₁ b₂ : ℕ} {θ εr : ℝ}
    (hWf₁ : ∀ j < m, (Wf j).1 = bandAt β ((p * n + b₁ : ℕ) : ℝ) (a j) C₀)
    (hWf₂ : ∀ j < m, (Wf j).2 = bandAt β ((q * n + b₂ : ℕ) : ℝ) (a j) C₀)
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1)) (hLc : Lc ≤ a 0) (hLR₁ : L ≤ R₁) (hLR₂ : L ≤ R₂)
    (hRa₁ : R₁ + Fr.z.length ≤ a 0) (hRa₂ : R₂ + Fr.z.length ≤ a 0)
    (hRT₁ : R₁ + Fr.z.length ≤ max L (topPlace β ((p * n + b₁ : ℕ) : ℝ)) + 1)
    (hRT₂ : R₂ + Fr.z.length ≤ max L (topPlace β ((q * n + b₂ : ℕ) : ℝ)) + 1)
    (htop₁ : ∀ j < m, a j + 2 * C₀ < topPlace β ((p * n + b₁ : ℕ) : ℝ))
    (htop₂ : ∀ j < m, a j + 2 * C₀ < topPlace β ((q * n + b₂ : ℕ) : ℝ))
    (hLct₁ : Lc < topPlace β ((p * n + b₁ : ℕ) : ℝ))
    (hLct₂ : Lc < topPlace β ((q * n + b₂ : ℕ) : ℝ))
    (hz₁ : zAt Fr (p * n + b₁) R₁) (hz₂ : zAt Fr (q * n + b₂) R₂)
    (hag₁ : UpperAgree β I₁ Lc (p * n + b₁)) (hag₂ : UpperAgree β I₂ Lc (q * n + b₂))
    (hrem₁ : ∀ x : ℕ, (x = p * n + b₁ ∨ ∃ k, x = p * n + b₁ + I₁ k) →
      εr ≤ rh β (x : ℝ) 0 ∧ ∀ c ∈ caps β, εr ≤ |rh β (x : ℝ) 0 - c|)
    (hrem₂ : ∀ x : ℕ, (x = q * n + b₂ ∨ ∃ k, x = q * n + b₂ + I₂ k) →
      εr ≤ rh β (x : ℝ) 0 ∧ ∀ c ∈ caps β, εr ≤ |rh β (x : ℝ) 0 - c|)
    (nω : (Fin m → Fin P) → ℕ)
    (hn' : ∀ ω, (nω ω : ℝ) = n + ∑ j : Fin m, trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)))
    (ht₁ : ∀ ω : Fin m → Fin P, |(p : ℝ) * ∑ j : Fin m,
      (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)) -
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ))| < εr)
    (ht₂ : ∀ ω : Fin m → Fin P, |(q : ℝ) * ∑ j : Fin m,
      (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)) -
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ))| < εr) :
    ‖((P : ℂ) ^ m)⁻¹ * ∑ ω : Fin m → Fin P,
        (finalTable M tab₁ I₁ L (p * nω ω + b₁) - orbitTable Fr tab₁ I₁ L (p * nω ω + b₁)) *
          (starRingEnd ℂ) (finalTable M tab₂ I₂ L (q * nω ω + b₂)) *
          Complex.exp (2 * Real.pi * Complex.I * (θ * nω ω))‖ ≤
      Bd₁ * Bd₂ * Fintype.card (Fr.V0 × Fr.V0) *
        (∑ y : Fr.V0 × Fr.V0, ‖Fr.startVec y.1 y.2‖) *
        (1 - min ε₁ (1 / 2)) ^ ((range m).filter fun j => Contracts Fr p q C₀ ε₁ cls (Wf j)).card := by
  have hBd₁ : 0 ≤ Bd₁ := (norm_nonneg _).trans (hB₁ (fun _ => []) id)
  have hBd₂ : 0 ≤ Bd₂ := (norm_nonneg _).trans (hB₂ (fun _ => []) id)
  have h₁ := chainOK_input (P := P) (L := L) (ε₁ := ε₁) hP Fr hpart selShape_fst hWf₁ hmono hRa₁
    hRT₁ htop₁
  have h₂ := chainOK_input (P := P) (L := L) (ε₁ := ε₁) hP Fr hpart selShape_snd hWf₂ hmono hRa₂
    hRT₂ htop₂
  have hε₁'2 : min ε₁ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  set κ : ℕ → ℝ := fun j => if j < m ∧ Contracts Fr p q C₀ ε₁ cls (Wf j) then 1 - min ε₁ (1 / 2)
    else 1 with hκdef
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => by
    simp only [hκdef]; split_ifs <;> linarith
  obtain ⟨y₁, hy₁⟩ : ∃ y : Fr.V0, (y : S → S) = (lowFirst M).run
      (toLetters β (digitsLF β ((p * n + b₁ : ℕ) : ℝ) L (R₁ - L)) ++ Fr.z) id :=
    ⟨⟨_, by rw [Automaton.run_append]; exact Fr.run_z_mem _⟩, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y : Fr.V0, (y : S → S) = (lowFirst M).run
      (toLetters β (digitsLF β ((q * n + b₂ : ℕ) : ℝ) L (R₂ - L)) ++ Fr.z) id :=
    ⟨⟨_, by rw [Automaton.run_append]; exact Fr.run_z_mem _⟩, rfl⟩
  have hexp0 : ‖Complex.exp (2 * Real.pi * Complex.I * (θ * n))‖ ≤ 1 := by
    rw [exp_eq_ePhase, norm_ePhase]
  refine (avg_chain_le Fr tab₁ tab₂ (B := Bd₁ * Bd₂) (mul_nonneg hBd₁ hBd₂) (fun lw lw' T T' => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hB₁ _ _) (hB₂ _ _) (norm_nonneg _) hBd₁)
    (fun k => lowerWord β (p * n + b₁ + I₁ k) L) (fun k => lowerWord β (q * n + b₂ + I₂ k) L) hP0
    h₁ h₂ (fun j c => θ * trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) c)) κ hκ0 ?_ y₁ y₂ _ hexp0 _
    ?_).trans ?_
  · exact class_avg_bound Fr hpart hP0 hdvd h₁ h₂ θ a
  · -- the summands at the changed inputs
    intro ω
    set t₁ : ℝ := (p : ℝ) * ∑ j : Fin m, (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)) -
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ)) with ht₁def
    set t₂ : ℝ := (q : ℝ) * ∑ j : Fin m, (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)) -
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ)) with ht₂def
    have hu₁ : ((p * nω ω + b₁ : ℕ) : ℝ) = ((p * n + b₁ : ℕ) : ℝ) + (p : ℝ) * ∑ j : Fin m,
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ) + t₁ := by
      rw [ht₁def, Finset.sum_sub_distrib]
      push_cast
      rw [hn' ω]
      ring
    have hu₂ : ((q * nω ω + b₂ : ℕ) : ℝ) = ((q * n + b₂ : ℕ) : ℝ) + (q : ℝ) * ∑ j : Fin m,
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ) + t₂ := by
      rw [ht₂def, Finset.sum_sub_distrib]
      push_cast
      rw [hn' ω]
      ring
    obtain ⟨hlow₁, -, hzat₁, hpre₁, hRT₁', -, hch₁⟩ := input_chain hP Fr hpart selShape_fst I₁ ω
      hWf₁ hmono hLc hLR₁ hRa₁ hRT₁ htop₁ hLct₁ hz₁ hag₁ hrem₁ (ht₁ ω) hu₁
    obtain ⟨hlow₂, -, hzat₂, hpre₂, hRT₂', -, hch₂⟩ := input_chain hP Fr hpart selShape_snd I₂ ω
      hWf₂ hmono hLc hLR₂ hRa₂ hRT₂ htop₂ hLct₂ hz₂ hag₂ hrem₂ (ht₂ ω) hu₂
    rw [rep_of_chains hP Fr tab₁ tab₂ I₁ I₂ L hzat₁ hzat₂ hLR₁ hLR₂ hRT₁' hRT₂' y₁ y₂
      (by rw [hy₁, hpre₁]) (by rw [hy₂, hpre₂]) hlow₁ hlow₂ ω h₁ h₂ hch₁ hch₂]
    rw [chainOp_smul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (θ * (nω ω : ℕ))) =
        Complex.exp (2 * Real.pi * Complex.I * (θ * n)) *
          ∏ i : Fin m, ePhase (θ * trPow β (a i) (dlt Fr p q C₀ ε₁ cls (Wf i) (ω i))) := by
      rw [exp_eq_ePhase, exp_eq_ePhase, hn' ω, mul_add, ePhase_add, Finset.mul_sum, ePhase_sum]
    rw [hexp, ContinuousLinearMap.smul_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  · -- the final bound
    have hprod : ∏ j ∈ range m, κ j =
        (1 - min ε₁ (1 / 2)) ^ ((range m).filter fun j => Contracts Fr p q C₀ ε₁ cls (Wf j)).card := by
      rw [Finset.prod_congr rfl (g := fun j => if Contracts Fr p q C₀ ε₁ cls (Wf j) then 1 - min ε₁ (1 / 2)
        else 1) (fun j hj => by simp only [hκdef, Finset.mem_range.1 hj, true_and])]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hprod]
    have hst : ‖Fr.startVec y₁ y₂‖ ≤ ∑ y : Fr.V0 × Fr.V0, ‖Fr.startVec y.1 y.2‖ := by
      have := Finset.single_le_sum (f := fun y : Fr.V0 × Fr.V0 => ‖Fr.startVec y.1 y.2‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ (y₁, y₂))
      exact this
    have hpow : 0 ≤ (1 - min ε₁ (1 / 2)) ^ ((range m).filter fun j => Contracts Fr p q C₀ ε₁ cls (Wf j)).card :=
      pow_nonneg (by linarith) _
    have hc : (0 : ℝ) ≤ Bd₁ * Bd₂ * Fintype.card (Fr.V0 × Fr.V0) := by positivity
    calc Bd₁ * Bd₂ * ↑(Fintype.card (Fr.V0 × Fr.V0)) *
          ((1 - min ε₁ (1 / 2)) ^ ((range m).filter fun j => Contracts Fr p q C₀ ε₁ cls (Wf j)).card *
            ‖Fr.startVec y₁ y₂‖) ≤ Bd₁ * Bd₂ * ↑(Fintype.card (Fr.V0 × Fr.V0)) *
          ((1 - min ε₁ (1 / 2)) ^ ((range m).filter fun j => Contracts Fr p q C₀ ε₁ cls (Wf j)).card *
            ∑ y : Fr.V0 × Fr.V0, ‖Fr.startVec y.1 y.2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst hpow) hc
      _ = _ := by ring

/-- The bands of the changed inputs are the cycled pairs (for the injectivity of `n ↦ n'_ω`). -/
theorem pair_change_bands [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (Fr : PisotFrame (lowFirst M) β) {p q C₀ : ℕ} {ε₁ : ℝ} {cls : WPair β → Finset (WPair β)}
    (hpart : IsBandPartition M p q C₀ cls) {H₁ H₂ : ℕ} (I₁ : Fin H₁ → ℕ) (I₂ : Fin H₂ → ℕ)
    {L Lc m R₁ R₂ P : ℕ} {a : ℕ → ℕ} {Wf : ℕ → WPair β} {n b₁ b₂ : ℕ} {εr : ℝ}
    (hWf₁ : ∀ j < m, (Wf j).1 = bandAt β ((p * n + b₁ : ℕ) : ℝ) (a j) C₀)
    (hWf₂ : ∀ j < m, (Wf j).2 = bandAt β ((q * n + b₂ : ℕ) : ℝ) (a j) C₀)
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1)) (hLc : Lc ≤ a 0) (hLR₁ : L ≤ R₁) (hLR₂ : L ≤ R₂)
    (hRa₁ : R₁ + Fr.z.length ≤ a 0) (hRa₂ : R₂ + Fr.z.length ≤ a 0)
    (hRT₁ : R₁ + Fr.z.length ≤ max L (topPlace β ((p * n + b₁ : ℕ) : ℝ)) + 1)
    (hRT₂ : R₂ + Fr.z.length ≤ max L (topPlace β ((q * n + b₂ : ℕ) : ℝ)) + 1)
    (htop₁ : ∀ j < m, a j + 2 * C₀ < topPlace β ((p * n + b₁ : ℕ) : ℝ))
    (htop₂ : ∀ j < m, a j + 2 * C₀ < topPlace β ((q * n + b₂ : ℕ) : ℝ))
    (hLct₁ : Lc < topPlace β ((p * n + b₁ : ℕ) : ℝ))
    (hLct₂ : Lc < topPlace β ((q * n + b₂ : ℕ) : ℝ))
    (hz₁ : zAt Fr (p * n + b₁) R₁) (hz₂ : zAt Fr (q * n + b₂) R₂)
    (hag₁ : UpperAgree β I₁ Lc (p * n + b₁)) (hag₂ : UpperAgree β I₂ Lc (q * n + b₂))
    (hrem₁ : ∀ x : ℕ, (x = p * n + b₁ ∨ ∃ k, x = p * n + b₁ + I₁ k) →
      εr ≤ rh β (x : ℝ) 0 ∧ ∀ c ∈ caps β, εr ≤ |rh β (x : ℝ) 0 - c|)
    (hrem₂ : ∀ x : ℕ, (x = q * n + b₂ ∨ ∃ k, x = q * n + b₂ + I₂ k) →
      εr ≤ rh β (x : ℝ) 0 ∧ ∀ c ∈ caps β, εr ≤ |rh β (x : ℝ) 0 - c|)
    (nω : (Fin m → Fin P) → ℕ)
    (hn' : ∀ ω, (nω ω : ℝ) = n + ∑ j : Fin m, trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)))
    (ht₁ : ∀ ω : Fin m → Fin P, |(p : ℝ) * ∑ j : Fin m,
      (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)) -
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ))| < εr)
    (ht₂ : ∀ ω : Fin m → Fin P, |(q : ℝ) * ∑ j : Fin m,
      (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)) -
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ))| < εr)
    (ω : Fin m → Fin P) (j : Fin m) :
    (bandAt β ((p * nω ω + b₁ : ℕ) : ℝ) (a j) C₀, bandAt β ((q * nω ω + b₂ : ℕ) : ℝ) (a j) C₀) =
      cyc (cls (Wf j)) (Wf j) (ω j) := by
  have hu₁ : ((p * nω ω + b₁ : ℕ) : ℝ) = ((p * n + b₁ : ℕ) : ℝ) + (p : ℝ) * ∑ j : Fin m,
      β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ) + (p : ℝ) * ∑ j : Fin m,
      (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)) -
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    push_cast
    rw [hn' ω]
    ring
  have hu₂ : ((q * nω ω + b₂ : ℕ) : ℝ) = ((q * n + b₂ : ℕ) : ℝ) + (q : ℝ) * ∑ j : Fin m,
      β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ) + (q : ℝ) * ∑ j : Fin m,
      (trPow β (a j) (dlt Fr p q C₀ ε₁ cls (Wf j) (ω j)) -
        β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    push_cast
    rw [hn' ω]
    ring
  obtain ⟨-, -, -, -, -, hb₁, -⟩ := input_chain hP Fr hpart selShape_fst I₁ ω
    hWf₁ hmono hLc hLR₁ hRa₁ hRT₁ htop₁ hLct₁ hz₁ hag₁ hrem₁ (ht₁ ω) hu₁
  obtain ⟨-, -, -, -, -, hb₂, -⟩ := input_chain hP Fr hpart selShape_snd I₂ ω
    hWf₂ hmono hLc hLR₂ hRa₂ hRT₂ htop₂ hLct₂ hz₂ hag₂ hrem₂ (ht₂ ω) hu₂
  exact Prod.ext (hb₁ j) (hb₂ j)

end

end GelfondSarnak.Pisot
