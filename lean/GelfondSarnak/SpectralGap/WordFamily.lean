import GelfondSarnak.SpectralGap.WordSum
import GelfondSarnak.Spectral.PerronParseval
import GelfondSarnak.Spectral.Statements

/-!
# The two maximal functions as suprema over admissible coefficient sequences

Both maximal functions `maximalWordSumTwo` and `maximalWordSumOne` are suprema of
`‖∑_{j<H} c j e(jt)‖` over sets of sequences `c`; every such sum is, up to `2 l`, a local sum over
a factor of length `H` of the output language (`WoAdmissible`). Continuity follows from a uniform
modulus of continuity.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators
open Filter Topology

variable {d b : ℕ}

/-- A coefficient sequence whose initial sums are local sums over factors of the language. -/
def WoAdmissible (Lang : Set (List (Fin b))) (l : ℕ) (c : ℕ → ℂ) : Prop :=
  (∀ j, ‖c j‖ ≤ 1) ∧ ∀ H : ℕ, ∃ V ∈ Lang, V.length = H ∧ ∃ g, WoLocal l g ∧ ∀ z : ℂ, ‖z‖ = 1 →
    ‖∑ j ∈ Finset.range H, c j * z ^ j - woSum g z V‖ ≤ 2 * l

theorem woAdmissible_of_sequence {Lang : Set (List (Fin b))} {l : ℕ} (y : ℕ → Fin b)
    (hy : ∀ n : ℕ, List.ofFn (fun j : Fin n => y j) ∈ Lang) (F : (Fin l → Fin b) → ℂ)
    (hF : ∀ w, ‖F w‖ ≤ 1) : WoAdmissible Lang l (fun j => F (fun k => y (j + k))) := by
  refine ⟨fun j => hF _, fun H => ⟨_, hy H, by simp,
    fun L => F (fun k => L.getD k (y 0)), ⟨fun L => hF _, fun L => ?_⟩, fun z hz => ?_⟩⟩
  · congr 1
    funext k
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt k.2]
  · rw [woSum_eq_sum, List.length_ofFn, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range H, (if H < j + l then (2 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← sub_mul, norm_mul, norm_pow, hz, one_pow, mul_one]
          split_ifs with h
          · refine (norm_sub_le _ _).trans ?_
            have h1 := hF (fun k => y (j + k))
            have h2 := hF (fun k => (List.drop j (List.ofFn fun j : Fin H => y j)).getD k (y 0))
            linarith
          · rw [norm_le_zero_iff, sub_eq_zero]
            show F _ = F _
            congr 1
            funext k
            have hk : j + (k : ℕ) < H := by have := k.2; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_ofFn]
            simp [hk]
      _ = 2 * ((Finset.range H).filter (fun j => H < j + l)).card := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 2 * l := by
          have : ((Finset.range H).filter (fun j => H < j + l)).card ≤ l := by
            calc _ ≤ (Finset.Ico (H - l) H).card := by
                  refine Finset.card_le_card fun j hj => ?_
                  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
                  omega
              _ ≤ l := by rw [Nat.card_Ico]; omega
          gcongr

/-- Coefficients of a cylinder sum on `[a, ∞)`, two-sided. -/
def woCoeffTwo (x : ℤ → Fin b) (a : ℤ) (l : ℕ) (F : (Fin l → Fin b) → ℂ) : ℕ → ℂ :=
  fun j => F (fun k => x (a + (j : ℤ) + (k.val : ℤ)))

/-- Coefficients of a cylinder sum on `[a, ∞)`, one-sided. -/
def woCoeffOne (x : ℕ → Fin b) (a l : ℕ) (F : (Fin l → Fin b) → ℂ) : ℕ → ℂ :=
  fun j => F (fun k => x (a + j + k.val))

theorem woCoeffTwo_admissible {σ : Substitution (Fin d)} {π : WordOutput d b} {x : ℤ → Fin b}
    (hx : x ∈ outputSpaceTwo σ π) (a : ℤ) {l : ℕ} {F : (Fin l → Fin b) → ℂ}
    (hF : ∀ w, ‖F w‖ ≤ 1) : WoAdmissible (outputLanguage σ π) l (woCoeffTwo x a l F) := by
  have h := woAdmissible_of_sequence (fun j : ℕ => x (a + (j : ℤ))) (fun n => hx a n) F hF
  unfold woCoeffTwo
  simpa only [Nat.cast_add, add_assoc] using h

theorem woCoeffOne_admissible {σ : Substitution (Fin d)} {π : WordOutput d b} {x : ℕ → Fin b}
    (hx : x ∈ outputSpaceOne σ π) (a : ℕ) {l : ℕ} {F : (Fin l → Fin b) → ℂ}
    (hF : ∀ w, ‖F w‖ ≤ 1) : WoAdmissible (outputLanguage σ π) l (woCoeffOne x a l F) := by
  have h := woAdmissible_of_sequence (fun j : ℕ => x (a + j)) (fun n => hx a n) F hF
  unfold woCoeffOne
  simpa only [add_assoc] using h

/-- The shift identity: the interval start only contributes a unit factor. -/
theorem norm_cylinderSumTwo (x : ℤ → Fin b) (a : ℤ) (H l : ℕ) (F : (Fin l → Fin b) → ℂ)
    (t : FrequencyCircle) : ‖cylinderSumTwo x a H l F t‖ =
      ‖∑ j ∈ Finset.range H, woCoeffTwo x a l F j * (fourier 1 t : ℂ) ^ j‖ := by
  have h : cylinderSumTwo x a H l F t =
      fourier a t * ∑ j ∈ Finset.range H, woCoeffTwo x a l F j * (fourier 1 t : ℂ) ^ j := by
    rw [cylinderSumTwo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fourier_add, fourier_natCast_eq_pow, woCoeffTwo]
    ring
  rw [h, norm_mul, show ‖(fourier a t : ℂ)‖ = 1 from Circle.norm_coe _, one_mul]

theorem norm_cylinderSumOne (x : ℕ → Fin b) (a H l : ℕ) (F : (Fin l → Fin b) → ℂ)
    (t : FrequencyCircle) : ‖cylinderSumOne x a H l F t‖ =
      ‖∑ j ∈ Finset.range H, woCoeffOne x a l F j * (fourier 1 t : ℂ) ^ j‖ := by
  have h : cylinderSumOne x a H l F t =
      fourier (a : ℤ) t * ∑ j ∈ Finset.range H, woCoeffOne x a l F j * (fourier 1 t : ℂ) ^ j := by
    rw [cylinderSumOne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, fourier_add, fourier_natCast_eq_pow j, woCoeffOne]
    ring
  rw [h, norm_mul, show ‖(fourier (a : ℤ) t : ℂ)‖ = 1 from Circle.norm_coe _, one_mul]

/-- Supremum of the exponential sums of length `H` over a set of coefficient sequences. -/
def woMax (S : Set (ℕ → ℂ)) (H : ℕ) (t : FrequencyCircle) : ℝ :=
  sSup {r | ∃ c ∈ S, r = ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖}

/-- The coefficient sequences of the two-sided system. -/
def woFamilyTwo (σ : Substitution (Fin d)) (π : WordOutput d b) (l : ℕ) : Set (ℕ → ℂ) :=
  {c | ∃ x ∈ outputSpaceTwo σ π, ∃ F : (Fin l → Fin b) → ℂ, (∀ w, ‖F w‖ ≤ 1) ∧
    c = woCoeffTwo x 0 l F}

/-- The coefficient sequences of the one-sided system. -/
def woFamilyOne (σ : Substitution (Fin d)) (π : WordOutput d b) (l : ℕ) : Set (ℕ → ℂ) :=
  {c | ∃ x ∈ outputSpaceOne σ π, ∃ F : (Fin l → Fin b) → ℂ, (∀ w, ‖F w‖ ≤ 1) ∧
    c = woCoeffOne x 0 l F}

theorem woFamilyTwo_admissible {σ : Substitution (Fin d)} {π : WordOutput d b} {l : ℕ} :
    ∀ c ∈ woFamilyTwo σ π l, WoAdmissible (outputLanguage σ π) l c := by
  rintro c ⟨x, hx, F, hF, rfl⟩
  exact woCoeffTwo_admissible hx 0 hF

theorem woFamilyOne_admissible {σ : Substitution (Fin d)} {π : WordOutput d b} {l : ℕ} :
    ∀ c ∈ woFamilyOne σ π l, WoAdmissible (outputLanguage σ π) l c := by
  rintro c ⟨x, hx, F, hF, rfl⟩
  exact woCoeffOne_admissible hx 0 hF

theorem maximalWordSumTwo_eq (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ) :
    maximalWordSumTwo σ π H l = woMax (woFamilyTwo σ π l) H := by
  funext t
  unfold maximalWordSumTwo woMax
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, F, hF, rfl⟩
    exact ⟨_, ⟨x, hx, F, hF, rfl⟩, norm_cylinderSumTwo _ _ _ _ _ _⟩
  · rintro ⟨_, ⟨x, hx, F, hF, rfl⟩, rfl⟩
    exact ⟨x, hx, F, hF, (norm_cylinderSumTwo _ _ _ _ _ _).symm⟩

theorem maximalWordSumOne_eq (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ) :
    maximalWordSumOne σ π H l = woMax (woFamilyOne σ π l) H := by
  funext t
  unfold maximalWordSumOne woMax
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, F, hF, rfl⟩
    exact ⟨_, ⟨x, hx, F, hF, rfl⟩, norm_cylinderSumOne _ _ _ _ _ _⟩
  · rintro ⟨_, ⟨x, hx, F, hF, rfl⟩, rfl⟩
    exact ⟨x, hx, F, hF, (norm_cylinderSumOne _ _ _ _ _ _).symm⟩

theorem woMax_nonneg (S : Set (ℕ → ℂ)) (H : ℕ) (t : FrequencyCircle) : 0 ≤ woMax S H t :=
  Real.sSup_nonneg (by rintro r ⟨c, _, rfl⟩; exact norm_nonneg _)

theorem woMax_le {S : Set (ℕ → ℂ)} {H : ℕ} {t : FrequencyCircle} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ c ∈ S, ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖ ≤ X) : woMax S H t ≤ X :=
  Real.sSup_le (by rintro r ⟨c, hc, rfl⟩; exact h c hc) hX

theorem le_woMax {S : Set (ℕ → ℂ)} (hS : ∀ c ∈ S, ∀ j, ‖c j‖ ≤ 1) {H : ℕ} {t : FrequencyCircle}
    {c : ℕ → ℂ} (hc : c ∈ S) :
    ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖ ≤ woMax S H t :=
  le_csSup ⟨H, by
    rintro r ⟨c, hc, rfl⟩
    exact wo_norm_sum_le (Circle.norm_coe _) c (hS c hc) H⟩ ⟨c, hc, rfl⟩

theorem woMax_diff_le {S : Set (ℕ → ℂ)} (hS : ∀ c ∈ S, ∀ j, ‖c j‖ ≤ 1) (H : ℕ)
    (s t : FrequencyCircle) :
    woMax S H s ≤ woMax S H t +
      ∑ j ∈ Finset.range H, ‖(fourier 1 s : ℂ) ^ j - (fourier 1 t : ℂ) ^ j‖ := by
  refine woMax_le (add_nonneg (woMax_nonneg _ _ _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)) fun c hc => ?_
  have h1 : ∑ j ∈ Finset.range H, c j * (fourier 1 s : ℂ) ^ j =
      ∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j +
        ∑ j ∈ Finset.range H, c j * ((fourier 1 s : ℂ) ^ j - (fourier 1 t : ℂ) ^ j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (le_woMax hS hc) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hS c hc j)

/-- Paper: eq:main-word-maximum. The maximal function is continuous. -/
theorem continuous_woMax {S : Set (ℕ → ℂ)} (hS : ∀ c ∈ S, ∀ j, ‖c j‖ ≤ 1) (H : ℕ) :
    Continuous (woMax S H) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hg : Continuous fun s : FrequencyCircle =>
      ∑ j ∈ Finset.range H, ‖(fourier 1 s : ℂ) ^ j - (fourier 1 t : ℂ) ^ j‖ :=
    continuous_finsetSum _ fun j _ => (((fourier 1).continuous.pow j).sub continuous_const).norm
  have h0 := hg.tendsto t
  simp only [sub_self, norm_zero, Finset.sum_const_zero] at h0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h0
  rw [Real.norm_eq_abs, abs_le]
  have h1 := woMax_diff_le hS H s t
  have h2 := woMax_diff_le hS H t s
  simp_rw [norm_sub_rev ((fourier 1 t : ℂ) ^ _)] at h2
  constructor <;> linarith

end GelfondSarnak.Spectral
