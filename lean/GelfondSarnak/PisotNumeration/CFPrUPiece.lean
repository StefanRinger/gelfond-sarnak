import GelfondSarnak.PisotNumeration.CFPrUDyadic
import GelfondSarnak.PisotNumeration.CTermRayTori
import GelfondSarnak.PisotNumeration.CFPrTCl3Fin
import GelfondSarnak.PisotNumeration.CFOrbSplit

/-!
# One block of the prime evaluation, and the class averages

Paper, Theorem `c:finite-state-primes`, proof ("For fixed `R` and `J ⊂ [X, 2X)`, use centred
comparison and the table on the `O(H)` successful high intervals `J'`. … Lemma
`a:grh-progression` evaluates a class mode by `|J'| 1_{(u,T_R)=1}/φ(T_R) + o_R(X)`"):

* `cfprU_block_eval`: on a block with the pieces of Lemma `c:marker-failure` (3), the
  `Λ`-weighted sum is `∑_j |J_j| φ(T)⁻¹ ∑_{(u,T)=1} ∫ 𝒯_{U_j} dν_{P(u)+b}`, with the errors of
  Lemmas `c:table-modes` and `a:grh-progression` on every piece;
* `cfprU_main_conv`: the reduced-class average modulo `s!M`, `M = qM'`, of the class laws at the
  residues is the reduced-class average modulo `s!M'` of the class laws at the integers;
* `cfprU_hbound`: the size bound of Lemma `c:ray-tori` (1) for the matrix `U` of any
  representation `x₁ = (a + Uα)/(C D₀ N_β^R)`;
* `cfprU_good_eq`: the orbit expectation of a successful input is its table at any terminal cut
  above `cfcmpTop` (Lemma `c:finite-tail`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:finite-state-primes (proof), one block: the table on the successful high
intervals, evaluated by Lemmas `c:table-modes` (`hTM`) and `a:grh-progression` (`hG`). -/
theorem cfprU_block_eval (x₁ : Fin (dimP β) → ℝ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M' : ℕ} (hM' : 0 < M')
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    {ι : Type} (tbl : ι → (Fin (dimP β) → ℝ) → ℂ) (htbl1 : ∀ V y, ‖tbl V y‖ ≤ 1)
    (htblper : ∀ V (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ),
      tbl V (y + fun k => (z k : ℝ)) = tbl V y)
    (htblpw : ∀ V, CFPrTAffPW (tbl V)) (P : Polynomial ℚ) {s : ℕ} (A : Fin s → ℤ) (l₀ : Fin s)
    (hA : A l₀ ≠ 0) (b : ℤ)
    (hct : ∀ u n : ℕ, n ≡ u [MOD s.factorial * M'] → ∃ z : Fin (dimP β) → ℤ, ∀ k,
      ((intEval P n + b : ℤ) : ℝ) * x₁ k =
        cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A
          (cTermParam β s (s.factorial * M') n) k + z k)
    (Fb : ℕ → ℂ) (hFb1 : ∀ n, ‖Fb n‖ ≤ 1) (img : ℕ → ι) (good : ℕ → Prop) [DecidablePred good]
    (a' : ℕ → ℕ) (ha' : Monotone a') (m lb hb : ℕ) (hlb : 1 ≤ lb) (h0 : a' 0 ≤ lb)
    (hm : hb ≤ a' m)
    (hU : ∀ j < m, ∀ n ∈ cfOrbPiece a' lb hb j, ∀ n' ∈ cfOrbPiece a' lb hb j, good n → good n' →
      img n = img n')
    (hFG : ∀ n ∈ Ico lb hb, good n →
      Fb n = tbl (img n) (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k))
    {Bw : ℝ} (hBw0 : 0 ≤ Bw) (hBw : ∀ n ∈ Ico lb hb, ArithmeticFunction.vonMangoldt n ≤ Bw)
    {E₁ E₂ : ℝ}
    (hTM : ∀ V lo hi, lb ≤ lo → hi ≤ hb - 1 → ∑ u ∈ range (s.factorial * M'),
      ‖∑ n ∈ (Icc lo hi).filter (fun n => n % (s.factorial * M') = u),
          ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) *
            tbl V (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A
              (cTermParam β s (s.factorial * M') n)) -
        cTermHaar (fun θ => tbl V (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ)) *
          ∑ n ∈ (Icc lo hi).filter (fun n => n % (s.factorial * M') = u),
            ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ)‖ ≤ E₁)
    (hG : ∀ lo hi, lb ≤ lo → hi ≤ hb - 1 → ∀ residue : ZMod (s.factorial * M'),
      ‖GRH.progressionSum .vonMangoldt lo hi (s.factorial * M') residue -
        GRH.progressionMainTerm .vonMangoldt lo hi (s.factorial * M') residue‖ ≤ E₂) :
    ∃ (G : Finset ℕ) (rep : ℕ → ℕ), (∀ j ∈ G, rep j ∈ Ico lb hb ∧ good (rep j)) ∧
      ‖∑ n ∈ Ico lb hb, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Fb n -
          ∑ j ∈ G, ((cfOrbPiece a' lb hb j).card : ℂ) *
            (((Nat.totient (s.factorial * M') : ℕ) : ℂ)⁻¹ *
              ∑ u ∈ (range (s.factorial * M')).filter
                  (fun u => Nat.Coprime u (s.factorial * M')),
                cfprtLaw U (tbl (img (rep j))) (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k))‖ ≤
        2 * Bw * (((Ico lb hb).filter (fun n => ¬ good n)).card : ℝ) +
          m * (E₁ + (s.factorial * M' : ℕ) * E₂) ∧
      ((Ico lb hb).card : ℝ) - ((Ico lb hb).filter (fun n => ¬ good n)).card ≤
        ∑ j ∈ G, ((cfOrbPiece a' lb hb j).card : ℝ) ∧
      ∑ j ∈ G, ((cfOrbPiece a' lb hb j).card : ℝ) ≤ (Ico lb hb).card := by
  have hcl : ∀ V, ∀ j < m, ‖∑ n ∈ cfOrbPiece a' lb hb j,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        tbl V (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) -
      ((cfOrbPiece a' lb hb j).card : ℂ) * (((Nat.totient (s.factorial * M') : ℕ) : ℂ)⁻¹ *
        ∑ u ∈ (range (s.factorial * M')).filter (fun u => Nat.Coprime u (s.factorial * M')),
          cfprtLaw U (tbl V) (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k))‖ ≤
      E₁ + (s.factorial * M' : ℕ) * E₂ := by
    intro V j _
    have hlo : lb ≤ max (a' j) lb := le_max_right _ _
    have hhi : min (a' (j + 1)) hb - 1 ≤ hb - 1 := by omega
    exact cfprU_interval_eval x₁ a U hM' hrep (htbl1 V) (htblper V) (htblpw V) P A l₀ hA b hct
      (max (a' j) lb) (min (a' (j + 1)) hb - 1) (hTM V _ _ hlo hhi) (hG _ _ hlo hhi)
  obtain ⟨G, rep, h1, h2, h3, h4⟩ := cfprU_block a' ha' m lb hb hlb h0 hm
    (fun n => ArithmeticFunction.vonMangoldt n)
    (fun n => ArithmeticFunction.vonMangoldt_nonneg) hBw0 hBw Fb hFb1 img
    (fun V n => tbl V (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k)) (fun V n => htbl1 V _)
    good hU hFG (fun V => ((Nat.totient (s.factorial * M') : ℕ) : ℂ)⁻¹ *
        ∑ u ∈ (range (s.factorial * M')).filter (fun u => Nat.Coprime u (s.factorial * M')),
          cfprtLaw U (tbl V) (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k)) hcl
  exact ⟨G, rep, h1, h2, h3, h4⟩

/-- Paper: c:finite-state-primes (proof; eq. `c:class-torus-law`): the reduced-class average
modulo `s!M`, `M = qM'`, of the class laws at the residues `P(u) + b mod M` is the reduced-class
average modulo `s!M'` of the class laws at `P(u) + b`, if every prime of `q` divides `M'`. -/
theorem cfprU_main_conv (x₁ : Fin (dimP β) → ℝ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M' : ℕ} (hM' : 0 < M')
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    {g : (Fin (dimP β) → ℝ) → ℂ} (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hgper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y)
    (hgpw : CFPrTAffPW g) (P : Polynomial ℚ) (hint : IntegerValued P) {s : ℕ}
    (hs : P.natDegree = s) (b : ℤ) {Mod q : ℕ} (hq : 0 < q) (hMod : Mod = q * M')
    (hprime : ∀ p, p.Prime → p ∣ q → p ∣ M') :
    ((Nat.totient (s.factorial * Mod) : ℕ) : ℂ)⁻¹ *
        ∑ u ∈ (range (s.factorial * Mod)).filter (fun u => Nat.Coprime u (s.factorial * Mod)),
          cfprtLaw U g (fun k => ((((intEval P u + b : ℤ) : ZMod Mod).val : ℕ) : ℝ) * x₁ k) =
      ((Nat.totient (s.factorial * M') : ℕ) : ℂ)⁻¹ *
        ∑ u ∈ (range (s.factorial * M')).filter (fun u => Nat.Coprime u (s.factorial * M')),
          cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k) := by
  have hMod0 : 0 < Mod := by rw [hMod]; exact Nat.mul_pos hq hM'
  have hdvd : M' ∣ Mod := ⟨q, by rw [hMod]; ring⟩
  have hval : ∀ u : ℕ, cfprtLaw U g (fun k => ((((intEval P u + b : ℤ) : ZMod Mod).val : ℕ) : ℝ) *
      x₁ k) = cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k) := fun u =>
    cfprt_law_val U a hM' hrep hg1 hgper hgpw hMod0 hdvd _
  simp only [hval]
  set T := s.factorial * M' with hT
  have hT0 : 0 < T := Nat.mul_pos (Nat.factorial_pos s) hM'
  have hsM : s.factorial * Mod = q * T := by rw [hMod, hT]; ring
  rw [hsM]
  refine cfprU_class_avg hT0 hq (fun p hp hpq => (hprime p hp hpq).trans (Dvd.intro_left _ rfl))
    _ fun u => ?_
  have hd := cterm_intEval_modEq P hint 0 M' (n := u) (u := u % T) (by
    rw [hs]; exact (Nat.mod_modEq u T).symm)
  simp only [Nat.add_zero] at hd
  refine cfprt_law_congr U a hM' hrep hg1 hgper hgpw ?_
  have : intEval P u + b - (intEval P (u % T) + b) = intEval P u - intEval P (u % T) := by ring
  rw [this]
  exact hd

/-- Paper: c:ray-tori (1): the matrix `U` of any representation
`x₁ = (a + Uα)/(C D N_β^R)` is `O(β^{2R})`. -/
theorem cfprU_hbound (hP : IsPisot β) (c : ℝ) (hc : ∃ x : Fld β, (x : ℝ) = c) (hc0 : 0 < c)
    {Cβc : ℕ} (hC : 0 < Cβc) : ∃ Csize : ℝ, ∀ D R : ℕ, 0 < D → ∀ (a : Fin (dimP β) → ℤ)
      (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k, physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (Cβc * D * cTermNβ β ^ R : ℕ)) →
      ∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R) := by
  obtain ⟨C₀, Cs₀, hC₀, h123⟩ := cterm_ray_tori_rep hP c hc hc0
  refine ⟨Cβc * Cs₀, fun D R hD a U hrep k p => ?_⟩
  obtain ⟨a', U', h1, -, h3, -⟩ := h123 D R hD
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hNβ : 0 < cTermNβ β := calgNβ_pos (β := β) hβ0
  set x := physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) with hx
  set N := cTermNβ β ^ R with hN
  have hN0 : 0 < N := pow_pos hNβ R
  set M'' : ℕ := C₀ * (Cβc * D * N) with hM''
  have hM''0 : 0 < M'' := Nat.mul_pos hC₀ (Nat.mul_pos (Nat.mul_pos hC hD) hN0)
  have hr1 : ∀ k, x k = ((((C₀ : ℤ) * a k : ℤ) : ℝ) +
      ∑ p, (((C₀ : ℤ) * U k p : ℤ) : ℝ) * β ^ ((p : ℕ) + 1)) / M'' := by
    intro k
    rw [hrep k, hM'']
    have hC₀' : (C₀ : ℝ) ≠ 0 := by exact_mod_cast hC₀.ne'
    have e : ∑ p, (((C₀ : ℤ) * U k p : ℤ) : ℝ) * β ^ ((p : ℕ) + 1) =
        (C₀ : ℝ) * ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1) := by
      rw [Finset.mul_sum]; push_cast; exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    push_cast
    rw [← mul_add, mul_div_mul_left _ _ hC₀']
  have hr2 : ∀ k, x k = ((((Cβc : ℤ) * a' k : ℤ) : ℝ) +
      ∑ p, (((Cβc : ℤ) * U' k p : ℤ) : ℝ) * β ^ ((p : ℕ) + 1)) / M'' := by
    intro k
    have hM''e : M'' = Cβc * (C₀ * D * N) := by rw [hM'']; ring
    rw [h1 k, hM''e]
    have hC' : (Cβc : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    have e : ∑ p, (((Cβc : ℤ) * U' k p : ℤ) : ℝ) * β ^ ((p : ℕ) + 1) =
        (Cβc : ℝ) * ∑ p, (U' k p : ℝ) * β ^ ((p : ℕ) + 1) := by
      rw [Finset.mul_sum]; push_cast; exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    push_cast
    rw [← mul_add, mul_div_mul_left _ _ hC']
  have hUU := congrFun (congrFun (cterm_rep_unique hM''0 x _ _ _ _ hr1 hr2) k) p
  have hR : ((C₀ : ℝ)) * (U k p : ℝ) = (Cβc : ℝ) * (U' k p : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hUU
    push_cast at this
    exact this
  have hC₀1 : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
  have habs : |(U k p : ℝ)| ≤ (Cβc : ℝ) * |(U' k p : ℝ)| := by
    have h := congrArg abs hR
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg C₀ : (0 : ℝ) ≤ C₀),
      abs_of_nonneg (Nat.cast_nonneg Cβc : (0 : ℝ) ≤ Cβc)] at h
    nlinarith [abs_nonneg (U k p : ℝ)]
  calc |(U k p : ℝ)| ≤ (Cβc : ℝ) * |(U' k p : ℝ)| := habs
    _ ≤ (Cβc : ℝ) * (Cs₀ * β ^ (2 * R)) :=
        mul_le_mul_of_nonneg_left (h3 k p) (Nat.cast_nonneg _)
    _ = (Cβc * Cs₀) * β ^ (2 * R) := by ring

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper: c:finite-tail (as used in the proof of `c:finite-state-primes`): the orbit
expectation of a successful input `v` is the table `𝒯_{U,W,w}(x_v)` of its image at any terminal
cut `W` above `cfcmpTop`. -/
theorem cfprU_good_eq (hW : WeakFiniteness) (hP : IsPisot β) (c : Fld β)
    (St : CTermSetup β M) (hSt : St.c = (c : ℝ)) (o : S → ℂ) (Φ : (Fin St.h₀ → ℂ) → ℂ)
    (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4)
    (hwh : (St.h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀)
    (hmark : ∀ v : ℕ, ∀ l : ℕ, l + St.B.J₀ ≤ cTermR β St.s w →
      cTermMarkerTest St.B St.D0 (cTermR β St.s w) l
          (cTermPt β St.c St.D0 (cTermR β St.s w) v) →
        Yh β ((v : ℝ) / St.c) l = β ^ St.B.J₀ * (St.t₀ - ∑ k, (boxVec St.D0 St.B.P
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) k :
            ℝ) * β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / St.c) l = chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / St.c) l ∧ rh β ((v : ℝ) / St.c) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / St.c) i = dg β (chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)))
            (l - 1 - i))
    (D₁ v W : ℕ) (hsucc : cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w (v : ℝ))
    (hTW : cfcmpTop β (S → S) ((v : ℝ) / St.c) (cTermL β St.s w) ≤ W) :
    cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁ (cTermL β St.s w) (v : ℝ) =
      St.table (cylTable M o Φ) (cTermImage St.Fr St.s w W ((v : ℝ) / St.c)) W w
        (cTermPt β St.c St.D0 (cTermR β St.s w) (v : ℝ)) := by
  rw [cfOrb_cfcmpOrb_eq c M o St.Fr Φ D₁ _ v, ← hSt]
  exact (cfOrbT_table_eq hW hP St o Φ hM0 hc hv₀ hcmin hN hwN hwh v (hmark v) hsucc hTW).symm

end GelfondSarnak.PisotNumeration
