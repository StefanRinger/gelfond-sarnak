import GelfondSarnak.LocalLaws.FibColorsA
import GelfondSarnak.LocalLaws.BlockStatements

/-!
# Block cube: integer defects

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`, paragraph "Integer defects".
For a modulus `D` that is not a unit we construct four finite legal words
`e₀ = exp(y)`, `e₁ = exp(y + φ^{-L})`, `e₂ = exp(y + 1)`, `e₃ = exp(y + φ^{-L} + 1)` whose isolated
scores satisfy `(S(e₃) - S(e₁)) - (S(e₂) - S(e₀)) ≢ 0 (mod D)`, for every large `L`.

The paper's claim gives two additions of a common displacement (normalized here to `Δ = 1`)
whose score changes `R(x) = S(exp(x + 1)) - S(exp(x))` differ modulo `D`. Deviation from the
paper: instead of a contact point of two color classes and a progression, a discrete
intermediate value argument on the lattice path from `x₁` to `x₂` with steps `φ^{-L}` and
`φ^{-L-1}` gives `y` and `y + f`, `f ∈ {φ^{-L}, φ^{-L-1}}`, with `R(y) ≢ R(y + f)`. For the cube of
order two (`d = 1` in the paper's notation) only this first difference is needed.

* `bcExp`, `bcR`: the expansion and the score change;
* `bc_claim`: the paper's claim;
* `bc_ivt`: the discrete intermediate value step;
* `BcDefectData`, `bc_defect`: the defect words for every large `L`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### `ℤ[φ]` -/

lemma bc_ring_add {x y : ℝ} (hx : FibRing x) (hy : FibRing y) : FibRing (x + y) := by
  obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a + c, b + d, by push_cast; ring⟩

lemma bc_ring_nat_mul {x : ℝ} (hx : FibRing x) (n : ℕ) : FibRing (n * x) := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨n * a, n * b, by push_cast; ring⟩

lemma bc_ring_one : FibRing 1 := ⟨1, 0, by simp⟩

lemma bc_ring_zero : FibRing 0 := ⟨0, 0, by simp⟩

lemma bc_ring_zpow (t : ℤ) : FibRing (φ ^ t) := by
  induction t using Int.induction_on with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨b, a + b, ?_⟩
    rw [zpow_add_one₀ Real.goldenRatio_ne_zero, hab]
    have := Real.goldenRatio_sq
    push_cast; linear_combination (b : ℝ) * this
  | pred n ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨b - a, a, ?_⟩
    rw [zpow_sub_one₀ Real.goldenRatio_ne_zero, hab, Real.inv_goldenRatio]
    have h1 : ψ = 1 - φ := by unfold Real.goldenRatio Real.goldenConj; ring
    have := Real.goldenRatio_sq
    rw [h1]; push_cast; linear_combination (b : ℝ) * this

lemma bc_ring_phys {w : ℤ → ℕ} (hw : FibFinWord w) : FibRing (fibPhys w) := by
  classical
  rw [fibc_phys_sum (s := hw.2.2.toFinset) fun t ht => by simpa using ht]
  induction hw.2.2.toFinset using Finset.induction_on with
  | empty => simpa using bc_ring_zero
  | insert t s _ ih =>
    rw [sum_insert ‹_›]
    exact bc_ring_add (bc_ring_nat_mul (bc_ring_zpow t) _) ih

lemma bc_phys_nonneg (w : ℤ → ℕ) : 0 ≤ fibPhys w := by
  unfold fibPhys
  exact finsum_nonneg fun t => mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by positivity) _)

/-! ### The expansion and the score change -/

open Classical in
/-- The finite legal expansion of `x ∈ ℤ[φ]`, `x ≥ 0` (zero otherwise). -/
def bcExp (x : ℝ) : ℤ → ℕ :=
  if h : FibRing x ∧ 0 ≤ x then (fibColorsExpansion_holds x h.1 h.2).exists.choose else 0

lemma bc_exp_spec {x : ℝ} (hx : FibRing x) (h0 : 0 ≤ x) :
    FibFinWord (bcExp x) ∧ fibPhys (bcExp x) = x := by
  unfold bcExp
  rw [dif_pos ⟨hx, h0⟩]
  exact (fibColorsExpansion_holds x hx h0).exists.choose_spec

lemma bc_exp_eq {w : ℤ → ℕ} (hw : FibFinWord w) : bcExp (fibPhys w) = w :=
  fibc_unique (bc_exp_spec (bc_ring_phys hw) (bc_phys_nonneg w)).1 hw
    (bc_exp_spec (bc_ring_phys hw) (bc_phys_nonneg w)).2

/-- `R(x) = S(exp(x + 1)) - S(exp(x))`, the isolated score change of adding `1 = φ^0`. -/
def bcR (m : ℕ) (F : (Fin m → ℕ) → ℤ) (x : ℝ) : ℤ :=
  blockIso m F (bcExp (x + 1)) - blockIso m F (bcExp x)

/-! ### Isolated scores -/

lemma bc_iso_zero (m : ℕ) (F : (Fin m → ℕ) → ℤ) : blockIso m F (fun _ => 0) = 0 := by
  unfold blockIso blockBeta; simp

lemma bc_iso_shift (m : ℕ) (F : (Fin m → ℕ) → ℤ) (w : ℤ → ℕ) (s : ℤ) :
    blockIso m F (fun i => w (i + s)) = blockIso m F w := by
  unfold blockIso
  have := finsum_comp_equiv (Equiv.addRight s)
    (f := fun i : ℤ => F (fun t : Fin m => w (i + t)) - blockBeta m F)
  rw [← this]
  congr 1; funext i
  simp only [Equiv.coe_addRight]
  congr 2; funext t; congr 1; ring

lemma bc_one_fin (t : ℤ) : FibFinWord (fibcOne t) := by
  refine ⟨fun i => by unfold fibcOne; split_ifs <;> norm_num, fun i => ?_, ?_⟩
  · rintro ⟨h1, h2⟩; unfold fibcOne at h1 h2; split_ifs at h1 h2 <;> omega
  · exact ({t} : Finset ℤ).finite_toSet.subset fun i hi => fibc_one_supp t i hi

lemma bc_one_shift (t s : ℤ) : (fun i => fibcOne t (i + s)) = fibcOne (t - s) := by
  funext i; unfold fibcOne; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩

/-! ### The claim -/

/-- The restriction of `w` to a finite set of places. -/
def bcRestr (w : ℤ → ℕ) (T : Finset ℤ) : ℤ → ℕ := fun i => if i ∈ T then w i else 0

lemma bc_restr_fin {w : ℤ → ℕ} (hw : FibFinWord w) (T : Finset ℤ) : FibFinWord (bcRestr w T) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · unfold bcRestr; split_ifs
    · exact hw.1 i
    · norm_num
  · rintro ⟨h1, h2⟩; unfold bcRestr at h1 h2
    split_ifs at h1 h2 <;> first | exact hw.2.1 i ⟨h1, h2⟩ | omega
  · refine T.finite_toSet.subset fun i hi => ?_
    simp only [Function.mem_support, bcRestr] at hi
    split_ifs at hi with h
    · exact Finset.mem_coe.mpr h
    · exact absurd rfl hi

lemma bc_score_insert (m : ℕ) (F : (Fin m → ℕ) → ℤ) {v : ℤ → ℕ} (hv : FibFinWord v) {i : ℤ}
    (hvi : v i = 0) (hvi1 : v (i + 1) = 0) (hvi0 : v (i - 1) = 0) :
    bcR m F (fibPhys (fun j => v (j + i))) =
      blockIso m F (v + fibcOne i) - blockIso m F v := by
  set v' : ℤ → ℕ := fun j => v (j + i)
  have hv' : FibFinWord v' := by
    refine ⟨fun j => hv.1 _, fun j => ?_, ?_⟩
    · have := hv.2.1 (j + i); rwa [show j + i + 1 = j + 1 + i by ring] at this
    · exact (hv.2.2.preimage (fun a _ b _ h => by simpa using h)).subset fun j hj => hj
  have hsum : FibFinWord (v' + fibcOne 0) := by
    refine ⟨fun j => ?_, fun j => ?_, ?_⟩
    · simp only [Pi.add_apply, v', fibcOne]; split_ifs with h
      · subst h; simp [hvi]
      · simpa using hv.1 _
    · rintro ⟨h1, h2⟩
      simp only [Pi.add_apply, v', fibcOne] at h1 h2
      by_cases hj : j = 0
      · rw [hj, show (0 : ℤ) + 1 + i = i + 1 by ring, hvi1] at h2
        simp at h2
      · by_cases hj1 : j = -1
        · rw [hj1, show (-1 : ℤ) + i = i - 1 by ring, hvi0] at h1
          simp at h1
        · rw [if_neg hj] at h1; rw [if_neg (by omega)] at h2
          exact hv.2.1 (j + i) ⟨by simpa using h1,
            by rw [show j + i + 1 = j + 1 + i by ring]; simpa using h2⟩
    · exact (hv'.2.2.union (bc_one_fin 0).2.2).subset fun j hj => by
        simp only [Function.mem_support, Pi.add_apply, ne_eq] at hj
        by_cases h : v' j = 0
        · right; simpa [h] using hj
        · left; exact h
  have hs : ∀ t, v' t ≠ 0 → t ∈ hv'.2.2.toFinset ∪ {0} := fun t ht => by simp [ht]
  have hs1 : ∀ t, fibcOne 0 t ≠ 0 → t ∈ hv'.2.2.toFinset ∪ {0} := fun t ht => by
    have := fibc_one_supp 0 t ht; simp at this; simp [this]
  have hval : fibPhys (v' + fibcOne 0) = fibPhys v' + 1 := by
    rw [fibc_phys_add hs hs1, fibc_phys_one]; simp
  unfold bcR
  rw [← hval, bc_exp_eq hsum, bc_exp_eq hv']
  have e1 : v' + fibcOne 0 = fun j => (v + fibcOne i) (j + i) := by
    funext j; simp only [Pi.add_apply, v', fibcOne]; congr 1
    exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  rw [e1, bc_iso_shift, bc_iso_shift m F v i]

/-- Paper: cllt:blockcube, "we claim there are two additions of a physical displacement
between finite legal words whose changes of isolated score differ modulo `p`" (normalized to the
displacement `1`). -/
theorem bc_claim {m : ℕ} {F : (Fin m → ℕ) → ℤ} (hspan : BlockSpan m F) {D : ℤ}
    (hD : ¬ IsUnit D) :
    ∃ x₁ x₂ : ℝ, FibRing x₁ ∧ 0 ≤ x₁ ∧ FibRing x₂ ∧ 0 ≤ x₂ ∧
      ¬ D ∣ bcR m F x₁ - bcR m F x₂ := by
  classical
  have hw : ∃ w, FibFinWord w ∧ ¬ D ∣ blockIso m F w := by
    by_contra h; push_neg at h; exact hD (hspan D h)
  obtain ⟨w, hw, hwD⟩ := hw
  set s₁ := blockIso m F (fibcOne 0)
  have hR0 : bcR m F 0 = s₁ := by
    unfold bcR
    have h1 : bcExp (0 + 1) = fibcOne 0 := by
      rw [← bc_exp_eq (bc_one_fin 0), fibc_phys_one]; simp
    have h0 : bcExp 0 = fun _ => 0 := by
      have := bc_exp_eq (w := fun _ => 0) ⟨fun _ => by norm_num, fun _ => by simp, by simp⟩
      rwa [show fibPhys (fun _ => 0) = 0 by simp [fibPhys]] at this
    rw [h1, h0, bc_iso_zero, sub_zero]
  by_cases hs₁ : D ∣ s₁
  · -- insert the ones of `w` successively
    have key : ∀ T : Finset ℤ, D ∣ blockIso m F (bcRestr w T) ∨
        ∃ x₁ : ℝ, FibRing x₁ ∧ 0 ≤ x₁ ∧ ¬ D ∣ bcR m F x₁ - bcR m F 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        left; rw [show bcRestr w ∅ = fun _ => 0 by funext i; simp [bcRestr], bc_iso_zero]
        exact dvd_zero _
      | insert i T hiT ih =>
        rcases ih with ih | ih
        · by_cases hnew : D ∣ blockIso m F (bcRestr w (insert i T))
          · exact Or.inl hnew
          · right
            have hwi : w i = 1 := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw.1 i) with h | h
              · exfalso; apply hnew
                have : bcRestr w (insert i T) = bcRestr w T := by
                  funext j; unfold bcRestr
                  by_cases hj : j = i
                  · subst hj; simp [h, hiT]
                  · simp [hj]
                rwa [this]
              · exact h
            set v := bcRestr w T
            have hvf := bc_restr_fin hw T
            have hvi : v i = 0 := by simp [v, bcRestr, hiT]
            have hvi1 : v (i + 1) = 0 := by
              simp only [v, bcRestr]; split_ifs
              · have := hw.2.1 i; have := hw.1 (i + 1); omega
              · rfl
            have hvi0 : v (i - 1) = 0 := by
              simp only [v, bcRestr]; split_ifs
              · have := hw.2.1 (i - 1); rw [sub_add_cancel] at this
                have := hw.1 (i - 1); omega
              · rfl
            have heq : bcRestr w (insert i T) = v + fibcOne i := by
              funext j; simp only [v, bcRestr, Pi.add_apply, fibcOne, mem_insert]
              by_cases hj : j = i
              · subst hj; simp [hiT, hwi]
              · simp [hj]
            refine ⟨fibPhys (fun j => v (j + i)), bc_ring_phys ?_, bc_phys_nonneg _, ?_⟩
            · refine ⟨fun j => hvf.1 _, fun j => ?_, ?_⟩
              · have := hvf.2.1 (j + i); rwa [show j + i + 1 = j + 1 + i by ring] at this
              · exact (hvf.2.2.preimage (fun a _ b _ h => by simpa using h)).subset
                  fun j hj => hj
            · rw [bc_score_insert m F hvf hvi hvi1 hvi0, hR0, ← heq]
              intro hdiv
              exact hnew (by
                have := dvd_add (dvd_add hdiv ih) hs₁
                convert this using 1; ring)
        · exact Or.inr ih
    rcases key hw.2.2.toFinset with h | ⟨x₁, h1, h2, h3⟩
    · exfalso; apply hwD
      have : bcRestr w hw.2.2.toFinset = w := by
        funext j; unfold bcRestr; split_ifs with hj
        · rfl
        · simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, not_not] at hj
          exact hj.symm
      rwa [this] at h
    · exact ⟨x₁, 0, h1, h2, bc_ring_zero, le_rfl, h3⟩
  · -- the single one: `[-1] ↦ [1]` and `[] ↦ [0]`
    refine ⟨0, φ ^ (-1 : ℤ), bc_ring_zero, le_rfl, bc_ring_zpow _, by positivity, ?_⟩
    have hRm : bcR m F (φ ^ (-1 : ℤ)) = 0 := by
      unfold bcR
      have h1 : φ ^ (-1 : ℤ) + 1 = φ ^ (1 : ℤ) := by
        rw [zpow_neg_one, zpow_one, Real.inv_goldenRatio]
        unfold Real.goldenRatio Real.goldenConj; ring
      rw [h1, ← fibc_phys_one, ← fibc_phys_one, bc_exp_eq (bc_one_fin _),
        bc_exp_eq (bc_one_fin _)]
      have e1 := bc_iso_shift m F (fibcOne 1) 1
      have e2 := bc_iso_shift m F (fibcOne (-1)) (-1)
      rw [bc_one_shift] at e1 e2
      norm_num at e1 e2
      rw [← e1, ← e2, sub_self]
    rw [hR0, hRm, sub_zero]; exact hs₁

/-! ### The discrete intermediate value step -/

lemma bc_ivt_nat {D : ℤ} (f : ℕ → ℤ) :
    ∀ n, ¬ D ∣ f n - f 0 → ∃ j < n, ¬ D ∣ f (j + 1) - f j := by
  intro n
  induction n with
  | zero => intro h; exact absurd (by simp) h
  | succ n ih =>
    intro h
    by_cases h1 : D ∣ f (n + 1) - f n
    · obtain ⟨j, hj, hj'⟩ := ih (fun h2 => h (by
        have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this))
      exact ⟨j, by omega, hj'⟩
    · exact ⟨n, by omega, h1⟩

lemma bc_fibB_eventually (a b : ℤ) (hx : 0 < (a : ℝ) + b * φ) :
    ∃ L₁ : ℕ, ∀ L, L₁ ≤ L → 0 < fibB L a b := by
  set x : ℝ := a + b * φ
  set xb : ℝ := a + b * ψ
  have hψ : |ψ| < 1 := by rw [fib_abs_psi]; exact fib_r_lt_one
  obtain ⟨L₁, hL₁⟩ := exists_pow_lt_of_lt_one (div_pos hx (show (0 : ℝ) < |xb| + 1 by
    positivity)) hψ
  refine ⟨L₁, fun L hL => ?_⟩
  have hb := (fibLocB_holds L a b).1
  have hfv : fibVal a b = x := rfl
  have hfc : fibConj a b = xb := rfl
  rw [hfv, hfc] at hb
  have h1 : |ψ| ^ L ≤ |ψ| ^ L₁ := pow_le_pow_of_le_one (abs_nonneg _) hψ.le hL
  have h2 : |ψ ^ L * xb| < x := by
    rw [abs_mul, abs_pow]
    have := (lt_div_iff₀ (show (0 : ℝ) < |xb| + 1 by positivity)).mp (h1.trans_lt hL₁)
    nlinarith [abs_nonneg xb, pow_nonneg (abs_nonneg ψ) L]
  have h3 : x ≤ φ ^ L * x := by
    have : 1 ≤ φ ^ L := one_le_pow₀ Real.one_lt_goldenRatio.le
    nlinarith
  have h4 : (0 : ℝ) < fibB L a b := by
    rw [hb]; exact div_pos (by linarith [le_abs_self (ψ ^ L * xb)]) (by positivity)
  exact_mod_cast h4

/-- Paper: cllt:blockcube (deviation: discrete intermediate value step). For all large `L`
there are `y ∈ ℤ[φ]`, `y ≥ 0`, and `L' ∈ {L, L+1}` with `R(y + φ^{-L'}) ≢ R(y) (mod D)`. -/
theorem bc_ivt {m : ℕ} {F : (Fin m → ℕ) → ℤ} {D : ℤ} {x₁ x₂ : ℝ} (h1 : FibRing x₁) (h1' : 0 ≤ x₁)
    (h2 : FibRing x₂) (h2' : 0 ≤ x₂) (hD : ¬ D ∣ bcR m F x₁ - bcR m F x₂) (L₀ : ℕ) :
    ∃ L : ℕ, L₀ ≤ L ∧ ∃ y : ℝ, FibRing y ∧ 0 ≤ y ∧
      ¬ D ∣ bcR m F (y + φ ^ (-(L : ℤ))) - bcR m F y := by
  -- order the endpoints
  wlog hlt : x₁ < x₂ generalizing x₁ x₂
  · rcases (not_lt.mp hlt).lt_or_eq with h | h
    · exact this h2 h2' h1 h1' (fun hd => hD (by
        have := dvd_neg.mpr hd; rwa [neg_sub] at this)) h
    · exact absurd (by rw [h, sub_self]; exact dvd_zero D) hD
  obtain ⟨a, b, hab⟩ : FibRing (x₂ - x₁) := by
    obtain ⟨a₁, b₁, e1⟩ := h1; obtain ⟨a₂, b₂, e2⟩ := h2
    exact ⟨a₂ - a₁, b₂ - b₁, by rw [e1, e2]; push_cast; ring⟩
  have hpos : 0 < (a : ℝ) + b * φ := by rw [← hab]; linarith
  obtain ⟨L₁, hL₁⟩ := bc_fibB_eventually a b hpos
  set L := max L₀ L₁
  have hs := hL₁ (L + 1) (by omega)
  have ht := hL₁ L (by omega)
  set s : ℕ := (fibB (L + 1) a b).toNat
  set t : ℕ := (fibB L a b).toNat
  have hs' : (s : ℝ) = fibB (L + 1) a b := by exact_mod_cast Int.toNat_of_nonneg hs.le
  have ht' : (t : ℝ) = fibB L a b := by exact_mod_cast Int.toNat_of_nonneg ht.le
  -- `x₂ - x₁ = s φ^{-L} + t φ^{-L-1}`
  have hδ : x₂ - x₁ = s * φ ^ (-(L : ℤ)) + t * φ ^ (-(L : ℤ) - 1) := by
    have e : φ ^ (L + 1) * (x₂ - x₁) = s * φ + t := by
      rw [hab, hs', ht']; unfold fibB; push_cast
      have e1 := fibc_phi_pow (L + 1)
      have e2 := fibc_phi_pow (L + 2)
      rw [show L + 1 + 1 = L + 2 by ring] at e1
      rw [show L + 2 + 1 = L + 3 by ring] at e2
      have f3 : (Nat.fib (L + 3) : ℝ) = Nat.fib (L + 1) + Nat.fib (L + 2) := by
        rw [show L + 3 = (L + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring
      have f2 : (Nat.fib (L + 2) : ℝ) = Nat.fib L + Nat.fib (L + 1) := by
        rw [Nat.fib_add_two]; push_cast; ring
      have hp : φ ^ (L + 2) = φ ^ (L + 1) * φ := pow_succ _ _
      rw [show L + 1 + 1 = L + 2 by ring]
      linear_combination (a : ℝ) * (e1 + f2) + (b : ℝ) * (e2 - hp + f3)
    have hz : φ ^ (-(L : ℤ)) = φ * φ ^ (-(L : ℤ) - 1) := by
      rw [← zpow_one_add₀ Real.goldenRatio_ne_zero]; ring_nf
    have hpow : φ ^ (L + 1) * φ ^ (-(L : ℤ) - 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ Real.goldenRatio_ne_zero]; push_cast; ring_nf; simp
    calc x₂ - x₁ = (φ ^ (L + 1) * φ ^ (-(L : ℤ) - 1)) * (x₂ - x₁) := by rw [hpow, one_mul]
      _ = (s * φ + t) * φ ^ (-(L : ℤ) - 1) := by rw [mul_comm (φ ^ (L + 1)), mul_assoc, e]; ring
      _ = _ := by rw [hz]; ring
  -- the path
  set g : ℕ → ℝ := fun j => if j ≤ s then x₁ + j * φ ^ (-(L : ℤ)) else
    x₁ + s * φ ^ (-(L : ℤ)) + ((j - s : ℕ) : ℝ) * φ ^ (-(L : ℤ) - 1) with hg
  have hg0 : g 0 = x₁ := by simp [hg]
  have hgn : g (s + t) = x₂ := by
    by_cases ht0 : t = 0
    · have : (t : ℝ) = 0 := by exact_mod_cast ht0
      simp only [hg, ht0, add_zero, le_refl, ite_true]
      rw [show x₂ = x₁ + (x₂ - x₁) by ring, hδ, this]; ring
    · simp only [hg, show ¬ s + t ≤ s by omega, ite_false, show s + t - s = t by omega]
      rw [show x₂ = x₁ + (x₂ - x₁) by ring, hδ]; ring
  have hring : ∀ j, FibRing (g j) := fun j => by
    simp only [hg]; split_ifs
    · exact bc_ring_add h1 (bc_ring_nat_mul (bc_ring_zpow (-(L : ℤ))) j)
    · exact bc_ring_add (bc_ring_add h1 (bc_ring_nat_mul (bc_ring_zpow _) s))
        (bc_ring_nat_mul (bc_ring_zpow (-(L : ℤ) - 1)) (j - s))
  have hnn : ∀ j, 0 ≤ g j := fun j => by
    simp only [hg]; split_ifs <;> positivity
  have hstep : ∀ j, g (j + 1) = g j + φ ^ (-(L : ℤ)) ∨ g (j + 1) = g j + φ ^ (-((L + 1 : ℕ) : ℤ)) := by
    intro j
    by_cases hj : j + 1 ≤ s
    · left; simp only [hg, hj, show j ≤ s by omega, ite_true]; push_cast; ring
    · right
      have e : (-((L + 1 : ℕ) : ℤ)) = -(L : ℤ) - 1 := by push_cast; ring
      rw [e]
      by_cases hj' : j ≤ s
      · have hjs : (j : ℝ) = s := by exact_mod_cast (show j = s by omega)
        simp only [hg, hj, hj', ite_true, ite_false, show j + 1 - s = 1 by omega, hjs]
        push_cast; ring
      · simp only [hg, hj, hj', ite_false, show j + 1 - s = (j - s) + 1 by omega]; push_cast; ring
  obtain ⟨j, _, hj⟩ := bc_ivt_nat (D := D) (fun j => bcR m F (g j)) (s + t)
    (by rw [hg0, hgn]; intro h; exact hD (by have := dvd_neg.mpr h; rwa [neg_sub] at this))
  rcases hstep j with e | e
  · exact ⟨L, le_max_left _ _, g j, hring j, hnn j, by rw [← e]; exact hj⟩
  · exact ⟨L + 1, by omega, g j, hring j, hnn j, by rw [← e]; exact hj⟩

/-! ### The defect words -/

/-- Paper: cllt:blockcube. Defect data at depth `L` with defect `d`: finite legal words
`e₀, e₁, e₂, e₃` with `val e₁ = val e₀ + φ^{-L}`, `val e₂ = val e₀ + 1`, `val e₃ = val e₁ + 1` and
`d = (S(e₃) - S(e₁)) - (S(e₂) - S(e₀))`. -/
def BcDefectData (m : ℕ) (F : (Fin m → ℕ) → ℤ) (L : ℕ) (d : ℤ) : Prop :=
  ∃ e : Fin 4 → ℤ → ℕ, (∀ i, FibFinWord (e i)) ∧
    fibPhys (e 1) = fibPhys (e 0) + φ ^ (-(L : ℤ)) ∧ fibPhys (e 2) = fibPhys (e 0) + 1 ∧
    fibPhys (e 3) = fibPhys (e 1) + 1 ∧
    d = (blockIso m F (e 3) - blockIso m F (e 1)) - (blockIso m F (e 2) - blockIso m F (e 0))

/-- Paper: cllt:blockcube, "Integer defects". -/
theorem bc_defect {m : ℕ} {F : (Fin m → ℕ) → ℤ} (hspan : BlockSpan m F) {D : ℤ}
    (hD : ¬ IsUnit D) (L₀ : ℕ) :
    ∃ L : ℕ, L₀ ≤ L ∧ ∃ d : ℤ, ¬ D ∣ d ∧ BcDefectData m F L d := by
  obtain ⟨x₁, x₂, h1, h1', h2, h2', hx⟩ := bc_claim hspan hD
  obtain ⟨L, hL, y, hy, hy0, hR⟩ := bc_ivt h1 h1' h2 h2' hx L₀
  set f := φ ^ (-(L : ℤ))
  have hf : FibRing f := bc_ring_zpow _
  have hf0 : 0 ≤ f := by positivity
  have s0 := bc_exp_spec hy hy0
  have s1 := bc_exp_spec (bc_ring_add hy hf) (by positivity)
  have s2 := bc_exp_spec (bc_ring_add hy bc_ring_one) (by positivity)
  have s3 := bc_exp_spec (bc_ring_add (bc_ring_add hy hf) bc_ring_one) (by positivity)
  refine ⟨L, hL, _, hR, ![bcExp y, bcExp (y + f), bcExp (y + 1), bcExp (y + f + 1)],
    fun i => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact s0.1
    · exact s1.1
    · exact s2.1
    · exact s3.1
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
    rw [s1.2, s0.2]
  · simp [s2.2, s0.2]
  · simp [s3.2, s1.2]
  · simp [bcR]

end GelfondSarnak.LocalLaws
