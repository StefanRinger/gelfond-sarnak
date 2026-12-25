import GelfondSarnak.PisotNumeration.COstRResid

/-!
# The exact Ostrowski resonance: the class indicators and the classes of a progression cut

Paper, Proposition `c:ostrowski-resonance`: the indicator
`F_c(x) = 1{G_{V_j(c)}(αa_{j0}/d_α + ∑_l a_{jl}x_l) ≡ w_j (mod g) for j ∈ S}` on `[0,1)^s`,
whose Haar average is the probability in `W_c(w)`.

* `costr_F_norm`, `costr_F_piecewise` (constant off a fixed number of hyperplanes, uniformly in
  the shifts, the class and the word), `costr_F_haar` (Haar average = volume);
* `costr_wlaw_haar`: `W_c(w) = (g₀/m)^{|S|} · Haar(F_c)` with `g = g₀ = (m, d_α)`;
* `costr_cut_classes`: the sum over a progression cut `n ≡ ρ (mod M)` splits into full classes
  `n ≡ u (mod T)` of an interval, `M ∣ T`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

open Classical in
/-- The class indicator `F_c` on `[0,1)^s` (modulus `g`). -/
def costrF (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (g j₀ : ℕ)
    (r s : ℤ) (c : ℕ) (w : ℕ → ℤ) (x : Fin P.natDegree → ℝ) : ℂ :=
  if ∀ j ∈ S, Gres a (dAlpha a A) j₀ r s (Vval P b j c)
      (alpha a * Vval P b j 0 / dAlpha a A +
        ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * x l) ≡ w j [ZMOD g]
  then 1 else 0

theorem costr_F_norm (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (g j₀ : ℕ) (r s : ℤ)
    (c : ℕ) (w : ℕ → ℤ) (x : Fin P.natDegree → ℝ) :
    ‖costrF a A P S b g j₀ r s c w x‖ ≤ 1 := by
  unfold costrF; split_ifs <;> simp

/-- Paper: c:ostrowski-resonance (proof). The class indicators are constant off a fixed
number of affine hyperplanes, uniformly in the shifts `b`, the class `c` and the word `w`. -/
theorem costr_F_piecewise (hb : Bounded a A) (P : Polynomial ℚ) (S : Finset ℕ) (g j₀ : ℕ)
    (r s : ℤ) : ∃ N : ℝ, ∀ (b : ℕ → ℕ) (c : ℕ) (w : ℕ → ℤ),
      CTermPiecewise (costrF a A P S b g j₀ r s c w) N := by
  classical
  obtain ⟨hper, Fb, hFb⟩ := (cost_residue_arcs hb j₀ r s).2 0
  set W : ℕ → ℕ := fun j => ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1)).natAbs with hW
  refine ⟨∑ j ∈ S, ((Fb.card : ℝ) + 1) * (2 * (W j : ℝ) + 5), fun b c w => ?_⟩
  have hex := fun j : ℕ => costr_arc_affine hper Fb hFb (fun l : Fin P.natDegree =>
    rowCoeff P j (l + 1)) (alpha a * Vval P b j 0 / dAlpha a A)
  choose Fj hFjc hFj0 hFj using hex
  refine ⟨S.biUnion Fj, ?_, ?_, ?_⟩
  · have h1 := card_biUnion_le (s := S) (t := Fj)
    have h2 : ((S.biUnion Fj).card : ℝ) ≤ ∑ j ∈ S, ((Fj j).card : ℝ) := by exact_mod_cast h1
    exact h2.trans (sum_le_sum fun j _ => hFjc j)
  · intro p hp
    obtain ⟨j, -, hpj⟩ := mem_biUnion.1 hp
    exact hFj0 j p hpj
  · intro t ht t' ht' hsgn
    have heq : ∀ j ∈ S, Gres a (dAlpha a A) j₀ r s (Vval P b j c)
        (alpha a * Vval P b j 0 / dAlpha a A +
          ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * t l) =
        Gres a (dAlpha a A) j₀ r s (Vval P b j c)
        (alpha a * Vval P b j 0 / dAlpha a A +
          ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * t' l) := by
      intro j hj
      simp only [costr_gres_c (a := a) (dAlpha a A) j₀ r s (Vval P b j c)]
      rw [hFj j t ht t' ht' fun p hp => hsgn p (mem_biUnion.2 ⟨j, hj, hp⟩)]
    unfold costrF
    have hiff : (∀ j ∈ S, Gres a (dAlpha a A) j₀ r s (Vval P b j c)
        (alpha a * Vval P b j 0 / dAlpha a A +
          ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * t l) ≡ w j [ZMOD g]) ↔
        (∀ j ∈ S, Gres a (dAlpha a A) j₀ r s (Vval P b j c)
        (alpha a * Vval P b j 0 / dAlpha a A +
          ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * t' l) ≡ w j [ZMOD g]) :=
      ⟨fun h j hj => heq j hj ▸ h j hj, fun h j hj => (heq j hj).symm ▸ h j hj⟩
    simp only [hiff]

open Classical in
/-- The set of `x` read by `F_c`. -/
def costrE (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (g j₀ : ℕ)
    (r s : ℤ) (c : ℕ) (w : ℕ → ℤ) : Set (Fin P.natDegree → ℝ) :=
  {x | ∀ j ∈ S, Gres a (dAlpha a A) j₀ r s (Vval P b j c)
      (alpha a * Vval P b j 0 / dAlpha a A +
        ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * x l) ≡ w j [ZMOD g]}

theorem costr_E_measurable (hb : Bounded a A) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g j₀ : ℕ) (r s : ℤ) (c : ℕ) (w : ℕ → ℤ) :
    MeasurableSet (costrE a A P S b g j₀ r s c w) := by
  have hset : costrE a A P S b g j₀ r s c w = ⋂ j ∈ S,
      (fun x : Fin P.natDegree → ℝ => Gres a (dAlpha a A) j₀ r s (Vval P b j c)
        (alpha a * Vval P b j 0 / dAlpha a A +
          ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * x l)) ⁻¹'
        {u : ℤ | u ≡ w j [ZMOD g]} := by
    ext x; simp [costrE]
  rw [hset]
  refine Finset.measurableSet_biInter S fun j _ => ?_
  have hL : Measurable (fun x : Fin P.natDegree → ℝ => alpha a * Vval P b j 0 / dAlpha a A +
      ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * x l) :=
    measurable_const.add (Finset.measurable_sum _ fun l _ =>
      measurable_const.mul (measurable_pi_apply l))
  exact ((costu_Gres_measurable hb _ j₀ r s _).comp hL) (MeasurableSet.of_discrete)

/-- The Haar average of `F_c` is the volume of its set in the cube. -/
theorem costr_F_haar (hb : Bounded a A) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g j₀ : ℕ) (r s : ℤ) (c : ℕ) (w : ℕ → ℤ) :
    cTermHaar (costrF a A P S b g j₀ r s c w) =
      (((volume {x : Fin P.natDegree → ℝ | (∀ l, x l ∈ Set.Ico (0 : ℝ) 1) ∧
        ∀ j ∈ S, Gres a (dAlpha a A) j₀ r s (Vval P b j c)
          (alpha a * Vval P b j 0 / dAlpha a A +
            ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * x l) ≡ w j
          [ZMOD g]}).toReal : ℝ) : ℂ) := by
  classical
  have hf : costrF a A P S b g j₀ r s c w =
      fun t => if t ∈ costrE a A P S b g j₀ r s c w then (1 : ℂ) else 0 := by
    funext t
    unfold costrF
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  rw [hf]
  exact costr_haar_ind _ (costr_E_measurable hb P S b g j₀ r s c w)

/-- `W_c(w) = (g₀/m)^{|S|} Haar(F_c)` with `g₀ = (m, d_α)`. -/
theorem costr_wlaw_haar (hb : Bounded a A) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (m j₀ : ℕ) (r s : ℤ) (c : ℕ) (w : ℕ → ℤ) :
    ((Wlaw a A P S b m j₀ r s c w : ℝ) : ℂ) =
      (((Nat.gcd m (dAlpha a A) : ℂ) / m) ^ S.card) *
        cTermHaar (costrF a A P S b (Nat.gcd m (dAlpha a A)) j₀ r s c w) := by
  rw [costr_F_haar hb]
  unfold Wlaw
  push_cast
  rfl

end GelfondSarnak.PisotNumeration.COst

namespace GelfondSarnak.PisotNumeration

open Finset

open Classical in
/-- A progression cut `n ≡ ρ (mod M)` of `[1, N]` splits into the full classes `n ≡ u (mod T)`
(`M ∣ T`, `u ≡ ρ (mod M)`) of the interval `[⌈lower⌉, min(⌊upper⌋, N)]`. -/
theorem costr_cut_classes (cut : Targets.ProgressionCut) (N T : ℕ) (hT : 0 < T)
    (hMT : cut.modulus ∣ T) (hl : 1 ≤ cut.lower) (G : ℕ → ℂ) :
    ∑ n ∈ cut.indices N, G n =
      ∑ u ∈ (range T).filter (fun u : ℕ => Int.ModEq (cut.modulus : ℤ) (u : ℤ) cut.residue),
        ∑ n ∈ (Icc ⌈cut.lower⌉₊ (min ⌊cut.upper⌋₊ N)).filter (fun n => n % T = u), G n := by
  set I := Icc ⌈cut.lower⌉₊ (min ⌊cut.upper⌋₊ N) with hI
  have hind : cut.indices N =
      I.filter (fun n : ℕ => Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue) := by
    ext n
    simp only [Targets.ProgressionCut.indices, mem_filter, mem_Icc, hI, le_min_iff, Nat.ceil_le]
    have hl0 : (0 : ℝ) < cut.lower := by linarith
    constructor
    · rintro ⟨⟨h1, hN⟩, hlo, hup, hm⟩
      have hn0 : n ≠ 0 := by omega
      exact ⟨⟨hlo, (Nat.le_floor_iff' hn0).2 hup, hN⟩, hm⟩
    · rintro ⟨⟨hlo, hup, hN⟩, hm⟩
      have hn1 : 1 ≤ n := by
        have : (0 : ℝ) < n := lt_of_lt_of_le hl0 hlo
        exact_mod_cast this
      have hn0 : n ≠ 0 := by omega
      exact ⟨⟨hn1, hN⟩, hlo, (Nat.le_floor_iff' hn0).1 hup, hm⟩
  rw [hind, ← sum_fiberwise_of_maps_to (g := fun n => n % T) (t := range T)
    (fun n _ => mem_range.2 (Nat.mod_lt _ hT)), sum_filter]
  refine sum_congr rfl fun u hu => ?_
  have hcl : ∀ n, n % T = u → (Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue ↔
      Int.ModEq (cut.modulus : ℤ) (u : ℤ) cut.residue) := by
    intro n hn
    have hnu : Int.ModEq (cut.modulus : ℤ) (n : ℤ) (u : ℤ) := by
      have : (n : ℤ) ≡ (u : ℤ) [ZMOD (T : ℤ)] := by
        refine Int.natCast_modEq_iff.2 ?_
        unfold Nat.ModEq
        rw [hn, Nat.mod_eq_of_lt (mem_range.1 hu)]
      exact this.of_dvd (Int.natCast_dvd_natCast.2 hMT)
    exact ⟨fun h => hnu.symm.trans h, fun h => hnu.trans h⟩
  split_ifs with hρ
  · rw [filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn, -, hnu⟩; exact ⟨hn, hnu⟩
    · rintro ⟨hn, hnu⟩; exact ⟨hn, (hcl n hnu).2 hρ, hnu⟩
  · rw [filter_filter]
    refine sum_eq_zero fun n hn => ?_
    simp only [mem_filter] at hn
    exact absurd ((hcl n hn.2.2).1 hn.2.1) hρ

end GelfondSarnak.PisotNumeration
