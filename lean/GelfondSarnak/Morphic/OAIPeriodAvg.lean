import GelfondSarnak.Morphic.OAIBlockDecomp

/-!
# Period averages for the graph sum: OAI Section 17, (17.5)

With `P = Q_B D₀` every sum in `graph_sum_le` is over an initial segment of a nonnegative
`P`-periodic sequence, so it is at most `(N + P)/P` times its period sum. The period sums are
evaluated with the residue averages of Section 17:

* `∑_{x<P} W = P L₀` ("`E W = L₀`");
* `∑_{x<P} W 1_{exc} ≤ P √(E W²) √(#exc/Q)` (Cauchy–Schwarz and the Markov count of exceptional
  blocks);
* `∑_{x<P} W 1_{Y^c} ≤ P √(E W²) √(P(Y^c))`;
* `∑_{x<P} W 1_{bd} ≤ P (L/D₀) L₀`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

theorem periodic_nat_mul_add {P : ℕ} {f : ℕ → ℝ} (hf : ∀ n, f (n + P) = f n) (q x : ℕ) :
    f (q * P + x) = f x := by
  induction q with
  | zero => simp
  | succ q ih => rw [add_mul, one_mul, add_right_comm, hf, ih]

theorem sum_range_mul_periodic_nat {P : ℕ} {f : ℕ → ℝ} (hf : ∀ n, f (n + P) = f n) (q : ℕ) :
    ∑ x ∈ Finset.range (q * P), f x = q * ∑ x ∈ Finset.range P, f x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih]
    simp only [periodic_nat_mul_add hf]
    push_cast; ring

theorem sum_range_le_periodic_nat {P : ℕ} (hP : 0 < P) {f : ℕ → ℝ} (hf : ∀ n, f (n + P) = f n)
    (h0 : ∀ n, 0 ≤ f n) (N : ℕ) :
    ∑ x ∈ Finset.range N, f x ≤ ((N : ℝ) + P) / P * ∑ x ∈ Finset.range P, f x := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hsub : Finset.range N ⊆ Finset.range ((N / P + 1) * P) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    have := Nat.lt_div_mul_add hP (a := N)
    nlinarith
  calc ∑ x ∈ Finset.range N, f x ≤ ∑ x ∈ Finset.range ((N / P + 1) * P), f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => h0 x
    _ = ((N / P + 1 : ℕ) : ℝ) * ∑ x ∈ Finset.range P, f x := sum_range_mul_periodic_nat hf _
    _ ≤ ((N : ℝ) + P) / P * ∑ x ∈ Finset.range P, f x := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => h0 x)
        rw [le_div_iff₀ hPr]
        push_cast
        have : ((N / P : ℕ) : ℝ) * P ≤ N := by exact_mod_cast Nat.div_mul_le_self N P
        linarith

/-- An initial-segment sum of a nonnegative `P`-periodic sequence, with a uniform length bound. -/
theorem sum_range_le_periodic_nat' {P : ℕ} (hP : 0 < P) {f : ℕ → ℝ} (hf : ∀ n, f (n + P) = f n)
    (h0 : ∀ n, 0 ≤ f n) {N N' : ℕ} (hN : N ≤ N') :
    ∑ x ∈ Finset.range N, f x ≤ ((N' : ℝ) + P) / P * ∑ x ∈ Finset.range P, f x := by
  refine (sum_range_le_periodic_nat hP hf h0 N).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => h0 x))
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have : (N : ℝ) ≤ N' := by exact_mod_cast hN
  exact div_le_div_of_nonneg_right (by linarith) hPr.le

theorem oaiW_periodic_nat (B : ℝ) (D₀ n : ℕ) :
    oaiW B ((n + oaiQ B * D₀ : ℕ) : ℤ) = oaiW B n := by
  push_cast
  rw [show (n : ℤ) + oaiQ B * D₀ = n + oaiQ B * D₀ by ring]
  exact oai_periodic_add_mul (oaiW_periodic B) _ _

theorem sum_range_W_period (B : ℝ) (D₀ : ℕ) :
    ∑ x ∈ Finset.range (oaiQ B * D₀), oaiW B x = D₀ * oaiQ B * oaiL0 B := by
  rw [mul_comm (oaiQ B), sum_range_mul_periodic (oaiW_periodic B) D₀, ← resAvg_oaiW B, resAvg]
  have hQ : (0 : ℝ) < oaiQ B := by exact_mod_cast oaiQ_pos B
  field_simp

theorem sum_range_period_eq (B : ℝ) (D₀ : ℕ) {f : ℤ → ℝ} (hf : ∀ n, f (n + oaiQ B) = f n) :
    ∑ x ∈ Finset.range (oaiQ B * D₀), f x = D₀ * oaiQ B * resAvg B f := by
  rw [mul_comm (oaiQ B), sum_range_mul_periodic hf D₀, resAvg]
  have hQ : (0 : ℝ) < oaiQ B := by exact_mod_cast oaiQ_pos B
  field_simp

/-- `√(Q a) √(Q b) = Q √a √b`. -/
theorem sqrt_mul_sqrt_scale {Q a b : ℝ} (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (Q * a) * Real.sqrt (Q * b) = Q * (Real.sqrt a * Real.sqrt b) := by
  rw [Real.sqrt_mul hQ, Real.sqrt_mul hQ]
  have := Real.mul_self_sqrt hQ
  calc Real.sqrt Q * Real.sqrt a * (Real.sqrt Q * Real.sqrt b)
      = (Real.sqrt Q * Real.sqrt Q) * (Real.sqrt a * Real.sqrt b) := by ring
    _ = Q * (Real.sqrt a * Real.sqrt b) := by rw [this]

theorem resAvg_nonneg (B : ℝ) {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n) : 0 ≤ resAvg B f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ => hf n)

theorem ycInd_periodic (B : ℝ) {Y : Set ℤ} (hY : ∀ n : ℤ, n + (oaiQ B : ℤ) ∈ Y ↔ n ∈ Y)
    (n : ℤ) : ycInd Y (n + oaiQ B) = ycInd Y n := by
  unfold ycInd
  by_cases hn : n ∈ Y
  · rw [Set.indicator_of_notMem (by simpa using (hY n).2 hn),
      Set.indicator_of_notMem (by simpa using hn)]
  · rw [Set.indicator_of_mem (by simpa using fun h' => hn ((hY n).1 h')),
      Set.indicator_of_mem (by simpa using hn)]

/-- The `Y^c` period sum: `∑_{x<P} W 1_{Y^c} ≤ P √(E W²) √(E 1_{Y^c})`. -/
theorem sum_period_Wyc_le (B : ℝ) (D₀ : ℕ) {Y : Set ℤ}
    (hY : ∀ n : ℤ, n + (oaiQ B : ℤ) ∈ Y ↔ n ∈ Y) :
    ∑ x ∈ Finset.range (oaiQ B * D₀), oaiW B x * ycInd Y x ≤
      D₀ * oaiQ B * (Real.sqrt (resAvg B fun n => oaiW B n ^ 2) *
        Real.sqrt (resAvg B fun n => ycInd Y n)) := by
  have hyc := ycInd_periodic B hY
  rw [sum_range_period_eq B D₀ (f := fun n => oaiW B n * ycInd Y n)
    (fun n => by simp only [oaiW_periodic, hyc])]
  have hD : (0 : ℝ) ≤ D₀ * oaiQ B := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hD
  have hQ : (0 : ℝ) < oaiQ B := by exact_mod_cast oaiQ_pos B
  have hcs := sum_mul_ind_le (Finset.range (oaiQ B)) (fun n => oaiW B n) (fun n => ycInd Y n)
    (fun x => by unfold ycInd; by_cases hx : (x : ℤ) ∈ Yᶜ <;> simp [hx])
  unfold resAvg
  have hq : (0 : ℝ) ≤ (oaiQ B : ℝ)⁻¹ := inv_nonneg.2 hQ.le
  calc (oaiQ B : ℝ)⁻¹ * ∑ n ∈ Finset.range (oaiQ B), oaiW B n * ycInd Y n
      ≤ (oaiQ B : ℝ)⁻¹ * (Real.sqrt (∑ x ∈ Finset.range (oaiQ B), oaiW B x ^ 2) *
          Real.sqrt (∑ x ∈ Finset.range (oaiQ B), ycInd Y x)) :=
        mul_le_mul_of_nonneg_left hcs hq
    _ = (Real.sqrt (oaiQ B : ℝ)⁻¹ * Real.sqrt (oaiQ B : ℝ)⁻¹) *
          (Real.sqrt (∑ x ∈ Finset.range (oaiQ B), oaiW B x ^ 2) *
          Real.sqrt (∑ x ∈ Finset.range (oaiQ B), ycInd Y x)) := by rw [Real.mul_self_sqrt hq]
    _ = _ := by rw [Real.sqrt_mul hq, Real.sqrt_mul hq]; ring

/-- The exceptional period sum: `∑_{x<P} W 1_{exc} ≤ P √(E W²) √(#exc/Q)`. -/
theorem sum_period_Wexc_le (B : ℝ) (D₀ : ℕ) (hD₀ : 0 < D₀) (E : ℕ → ℝ)
    (hE : ∀ k, E k * E k = E k) :
    ∑ x ∈ Finset.range (oaiQ B * D₀), oaiW B x * E (x / D₀) ≤
      D₀ * oaiQ B * (Real.sqrt (resAvg B fun n => oaiW B n ^ 2) *
        Real.sqrt ((oaiQ B : ℝ)⁻¹ * ∑ k ∈ Finset.range (oaiQ B), E k)) := by
  have hcs := sum_mul_ind_le (Finset.range (oaiQ B * D₀)) (fun x => oaiW B x)
    (fun x => E (x / D₀)) (fun x => hE _)
  have hW2 : ∑ x ∈ Finset.range (oaiQ B * D₀), oaiW B x ^ 2 =
      D₀ * oaiQ B * resAvg B fun n => oaiW B n ^ 2 :=
    sum_range_period_eq B D₀ (f := fun n => oaiW B n ^ 2) fun n => by simp only [oaiW_periodic]
  have hEs := sum_range_blockfun D₀ (oaiQ B) hD₀ E
  rw [hW2, hEs] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hQ : (0 : ℝ) < oaiQ B := by exact_mod_cast oaiQ_pos B
  have e : (D₀ : ℝ) * ∑ k ∈ Finset.range (oaiQ B), E k =
      D₀ * oaiQ B * ((oaiQ B : ℝ)⁻¹ * ∑ k ∈ Finset.range (oaiQ B), E k) := by
    field_simp
  have hEn : 0 ≤ ∑ k ∈ Finset.range (oaiQ B), E k :=
    Finset.sum_nonneg fun k _ => by nlinarith [hE k, sq_nonneg (E k)]
  rw [e, sqrt_mul_sqrt_scale (by positivity)
    (resAvg_nonneg B fun n => sq_nonneg _) (by positivity)]

theorem sum_bdInd_le (D₀ L : ℕ) : ∑ r ∈ Finset.range D₀, bdInd D₀ L r ≤ L := by
  classical
  unfold bdInd
  rw [Finset.sum_boole]
  have hsub : (Finset.range D₀).filter (fun r => D₀ ≤ r + L) ⊆ Finset.Ico (D₀ - L) D₀ := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr ⊢
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  exact_mod_cast this.trans (by omega)

/-- The boundary period sum: `∑_{x<P} W 1_{bd} ≤ Q L L₀`. -/
theorem sum_period_Wbd_le (B : ℝ) (D₀ L : ℕ) (hcop : Nat.Coprime D₀ (oaiQ B)) :
    ∑ x ∈ Finset.range (oaiQ B * D₀), oaiW B x * bdInd D₀ L (x % D₀) ≤
      oaiQ B * L * oaiL0 B := by
  rw [sum_W_mul_bd (oaiQ_pos B) hcop (oaiW_periodic B)]
  have hW : ∑ n ∈ Finset.range (oaiQ B), oaiW B n = oaiQ B * oaiL0 B := by
    rw [← resAvg_oaiW B, resAvg]
    have hQ : (0 : ℝ) < oaiQ B := by exact_mod_cast oaiQ_pos B
    field_simp
  rw [hW]
  have hL0 : 0 ≤ (oaiQ B : ℝ) * oaiL0 B := by positivity [oaiL0_ge_one B]
  calc (∑ r ∈ Finset.range D₀, bdInd D₀ L r) * (oaiQ B * oaiL0 B) ≤ L * (oaiQ B * oaiL0 B) :=
        mul_le_mul_of_nonneg_right (sum_bdInd_le D₀ L) hL0
    _ = _ := by ring

theorem blockTrace_nonneg (B : ℝ) (D : Finset ℕ) (h : ℕ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ)
    (Y : Set ℤ) (D₀ k m : ℕ) : 0 ≤ blockTrace B D h w a Y D₀ k m := by
  unfold blockTrace
  rw [← trace_eq (D := D) (h := h) (blockCoef_supported B h w a Y D₀ k) m]
  exact Finset.sum_nonneg fun x _ => blockNrm2_nonneg _ _

/-- Markov's inequality for the exceptional blocks:
`ρ^{2m} #{k < Q : Tr_k > ρ^{2m}} ≤ ∑_{k<Q} Tr_k ≤ Q D₀ Λ`. -/
theorem markov_exc (B : ℝ) (D : Finset ℕ) (h : ℕ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ)
    (ha : ∀ d, ‖a d‖ ≤ 1) (Y : Set ℤ) (D₀ m : ℕ) (hm : 1 ≤ m)
    (hcop : Nat.Coprime D₀ (oaiQ B))
    (hΨ : ∀ (e : Fin (2 * m) → D) (n : ℤ),
      linePsi B h w Y (altLine (2 * m)) e (n + oaiQ B) = linePsi B h w Y (altLine (2 * m)) e n)
    (ρ : ℝ) :
    (ρ ^ 2) ^ m * ((oaiQ B : ℝ)⁻¹ * ∑ k ∈ Finset.range (oaiQ B), excInd B h D w a Y D₀ m ρ k) ≤
      D₀ * ∑ e : Fin (2 * m) → D,
        if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then
          |resAvg B (linePsi B h w Y (altLine (2 * m)) e)| else 0 := by
  refine le_trans ?_ (trace_avg_le B w a ha Y D₀ m hm (oaiQ_pos B) hcop hΨ)
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg _))
  unfold excInd
  split_ifs with hk
  · rw [mul_one]; exact hk.le
  · rw [mul_zero]; exact blockTrace_nonneg B D h w a Y D₀ k m

/-- The bound (17.5) for fixed `B`:
`|X⁻¹ S(X)| ≤ (1 + O(P)/X) (ρ L₀ + e^{θ v_Z} (√(EW²) √(#exc/Q) + 2 √(EW²) √(P(Y^c)) + (L/D₀) L₀))`.
-/
theorem graph_avg_le (B : ℝ) (hB : 1 ≤ B) {τ C₀ H T : ℝ} {D : Finset ℕ}
    (hD : IsAdmissibleFamily B τ C₀ H D) {Y : Set ℤ}
    (hY : ∀ n : ℤ, n + (oaiQ B : ℤ) ∈ Y ↔ n ∈ Y) {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d)) {a : ℕ → ℂ} (ha : ∀ d, ‖a d‖ ≤ 1)
    {F G : ℕ → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (h D₀ : ℕ) (hD₀ : 0 < D₀)
    (hcop : Nat.Coprime D₀ (oaiQ B)) (L : ℕ) (hL : ∀ d ∈ D, h * d ≤ L) (m : ℕ) (hm : 1 ≤ m)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (X : ℕ) (hX : 1 ≤ X) :
    ‖(X : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D,
        a d * F x * G (x + h * d) * (edgeWeight B d (w d) (x : ℤ) ((x + h * d : ℕ) : ℤ) : ℂ)‖ ≤
      (1 + ((D₀ + L + 1 + oaiQ B * D₀ : ℕ) : ℝ) / X) *
        (ρ * oaiL0 B + Real.exp (oaiTheta * centerMass B) *
          (Real.sqrt (resAvg B fun n => oaiW B n ^ 2) *
              Real.sqrt ((oaiQ B : ℝ)⁻¹ *
                ∑ k ∈ Finset.range (oaiQ B), excInd B h D w a Y D₀ m ρ k) +
            2 * (Real.sqrt (resAvg B fun n => oaiW B n ^ 2) *
              Real.sqrt (resAvg B fun n => ycInd Y n)) +
            L / D₀ * oaiL0 B)) := by
  set P := oaiQ B * D₀ with hPdef
  set E₀ := Real.exp (oaiTheta * centerMass B)
  have hE₀ : 0 ≤ E₀ := (Real.exp_pos _).le
  have hP : 0 < P := Nat.mul_pos (oaiQ_pos B) hD₀
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hw01 : ∀ d ∈ D, ∀ x, 0 ≤ w d x ∧ w d x ≤ 1 := fun d hd x => (hw d hd).1 x
  have hwper : ∀ d ∈ D, ∀ x, w d (x + oaiQ B) = w d x := fun d hd x => cutoff_periodic (hw d hd) x
  have hS := graph_sum_le B h D w a F G Y D₀ X hD₀ hD hB ha hF hG hw01 L hL m hm ρ hρ
  set N' := X + D₀ + L + 1
  set c : ℝ := ((N' : ℝ) + P) / P
  have hc : 0 ≤ c := by positivity
  -- periodicity
  have hf₁ : ∀ n, oaiW B ((n + P : ℕ) : ℤ) = oaiW B n := fun n => oaiW_periodic_nat B D₀ n
  have hexc : ∀ k, excInd B h D w a Y D₀ m ρ (k + oaiQ B) = excInd B h D w a Y D₀ m ρ k := by
    intro k; unfold excInd; rw [blockTrace_periodic B hwper a hY D₀ k m hm]
  have hf₂ : ∀ n, oaiW B ((n + P : ℕ) : ℤ) * excInd B h D w a Y D₀ m ρ ((n + P) / D₀) =
      oaiW B n * excInd B h D w a Y D₀ m ρ (n / D₀) := by
    intro n; rw [hf₁, hPdef, Nat.add_mul_div_right n _ hD₀, hexc]
  have hf₃ : ∀ n, oaiW B ((n + P : ℕ) : ℤ) * ycInd Y ((n + P : ℕ) : ℤ) =
      oaiW B n * ycInd Y n := by
    intro n; rw [hf₁]; congr 1
    rw [hPdef]; push_cast
    exact oai_periodic_add_mul (ycInd_periodic B hY) _ _
  have hf₄ : ∀ n, oaiW B ((n + P : ℕ) : ℤ) * bdInd D₀ L ((n + P) % D₀) =
      oaiW B n * bdInd D₀ L (n % D₀) := by
    intro n; rw [hf₁, hPdef, Nat.add_mul_mod_self_right]
  have hW0 : ∀ n : ℕ, 0 ≤ oaiW B n := fun n => (oaiW_pos B n).le
  have h1 := sum_range_le_periodic_nat' hP (f := fun n => oaiW B n) hf₁ hW0
    (N := X + D₀) (N' := N') (by omega)
  have h2 := sum_range_le_periodic_nat' hP
    (f := fun n => oaiW B n * excInd B h D w a Y D₀ m ρ (n / D₀)) hf₂
    (fun n => mul_nonneg (hW0 n) (excInd_nonneg _ _ _ _ _ _ _ _ _ _)) (N := X + D₀) (N' := N')
    (by omega)
  have h3 := sum_range_le_periodic_nat' hP (f := fun n => oaiW B n * ycInd Y n) hf₃
    (fun n => mul_nonneg (hW0 n) (ycInd_nonneg _ _)) (N := X + 1) (N' := N') (by omega)
  have h3' := sum_range_le_periodic_nat' hP (f := fun n => oaiW B n * ycInd Y n) hf₃
    (fun n => mul_nonneg (hW0 n) (ycInd_nonneg _ _)) (N := X + L + 1) (N' := N') (by omega)
  have h4 := sum_range_le_periodic_nat' hP (f := fun n => oaiW B n * bdInd D₀ L (n % D₀)) hf₄
    (fun n => mul_nonneg (hW0 n) (bdInd_nonneg _ _ _)) (N := X + 1) (N' := N') (by omega)
  -- period sums
  have p1 := sum_range_W_period B D₀
  have p2 := sum_period_Wexc_le B D₀ hD₀ (excInd B h D w a Y D₀ m ρ)
    (excInd_mul_self B h D w a Y D₀ m ρ)
  have p3 := sum_period_Wyc_le B D₀ hY
  have p4 := sum_period_Wbd_le B D₀ L hcop
  set R2 := Real.sqrt (resAvg B fun n => oaiW B n ^ 2) *
    Real.sqrt ((oaiQ B : ℝ)⁻¹ * ∑ k ∈ Finset.range (oaiQ B), excInd B h D w a Y D₀ m ρ k)
  set R3 := Real.sqrt (resAvg B fun n => oaiW B n ^ 2) * Real.sqrt (resAvg B fun n => ycInd Y n)
  have hPe : (P : ℝ) = D₀ * oaiQ B := by rw [hPdef]; push_cast; ring
  have hR4 : (oaiQ B : ℝ) * L * oaiL0 B = P * (L / D₀ * oaiL0 B) := by
    rw [hPe]; have : (D₀ : ℝ) ≠ 0 := by exact_mod_cast hD₀.ne'
    field_simp
  rw [hR4] at p4
  rw [← hPe] at p1 p2 p3
  have hmain : ‖∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D,
      a d * F x * G (x + h * d) * (edgeWeight B d (w d) (x : ℤ) ((x + h * d : ℕ) : ℤ) : ℂ)‖ ≤
      c * P * (ρ * oaiL0 B + E₀ * (R2 + 2 * R3 + L / D₀ * oaiL0 B)) := by
    refine hS.trans ?_
    have e1 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left p1.le hc)) hρ
    have e2 := h2.trans (mul_le_mul_of_nonneg_left p2 hc)
    have e3 := h3.trans (mul_le_mul_of_nonneg_left p3 hc)
    have e3' := h3'.trans (mul_le_mul_of_nonneg_left p3 hc)
    have e4 := h4.trans (mul_le_mul_of_nonneg_left p4 hc)
    have : ∑ x ∈ Finset.range (X + D₀), oaiW B ↑x * excInd B h D w a Y D₀ m ρ (x / D₀) +
        (∑ x ∈ Finset.range (X + 1), oaiW B ↑x * ycInd Y ↑x +
          ∑ y ∈ Finset.range (X + L + 1), oaiW B ↑y * ycInd Y ↑y +
          ∑ x ∈ Finset.range (X + 1), oaiW B ↑x * bdInd D₀ L (x % D₀)) ≤
        c * (P * R2) + (c * (P * R3) + c * (P * R3) + c * (P * (L / D₀ * oaiL0 B))) := by
      linarith
    calc _ ≤ ρ * (c * (P * oaiL0 B)) +
          E₀ * (c * (P * R2) + (c * (P * R3) + c * (P * R3) + c * (P * (L / D₀ * oaiL0 B)))) :=
          add_le_add e1 (mul_le_mul_of_nonneg_left this hE₀)
      _ = _ := by ring
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (X : ℝ)⁻¹ * ‖_‖ ≤ (X : ℝ)⁻¹ *
        (c * P * (ρ * oaiL0 B + E₀ * (R2 + 2 * R3 + L / D₀ * oaiL0 B))) :=
        mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hXr.le)
    _ = _ := by
        have hcP : c * P = (N' : ℝ) + P := by
          simp only [c]; field_simp
        rw [hcP]
        have : ((D₀ + L + 1 + oaiQ B * D₀ : ℕ) : ℝ) = (N' : ℝ) + P - X := by
          simp only [N', hPdef]; push_cast; ring
        rw [this]
        field_simp
        ring

end

end GelfondSarnak.Morphic
