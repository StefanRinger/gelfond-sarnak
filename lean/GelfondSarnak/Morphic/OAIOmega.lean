import GelfondSarnak.Morphic.OAIResidue

/-!
# The residue space `Ω = ∏_{p∈S} ℤ/pℤ` and conditional averages

OAI, Section 10: "We use the uniform probability space `ℤ/Q_Bℤ`"; Sections 14–16 split its
residue coordinates into the fixed coordinates `n_F` and the remaining ones and average them in
turn ("the triangle inequality bounds the absolute full expectation by
`E_F R_d |E_{S∖F} K_d ∏_j 1_Y(n+b_j)|`"). This file sets up that product structure.

* `OmegaB B = ∀ p : S, Fin p` and `resVec B n = (n mod p)_{p∈S}`;
* `resVec_eq_iff`: two integers have the same residues iff they agree modulo `Q_B`;
* `resAvg_eq_avgΩ`: `E f = E_Ω (f ∘ lift)` (Chinese remainder theorem);
* `mergeΩ F x y`: the point with the coordinates of `x` in `F` and of `y` elsewhere;
* `avgΩ_mul_eq_avgΩ_merge` (Fubini): if `R` depends only on the coordinates in `F`, then
  `E[R G] = E_x[R(x) E_y G(merge x y)]`; hence `abs_avgΩ_mul_le`;
* `avgΩ_prod`: the coordinates are independent, `E ∏_p ψ_p(x_p) = ∏_p p⁻¹ ∑_a ψ_p(a)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators

/-- The residue space `Ω = ∏_{p∈S} ℤ/pℤ`, coordinates as `Fin p`. -/
abbrev OmegaB (B : ℝ) := ∀ p : bandSet B, Fin (p : ℕ)

theorem bandSet_coe_pos {B : ℝ} (p : bandSet B) : 0 < (p : ℕ) := (bandSet_prime p.2).pos

theorem bandSet_coe_pos_int {B : ℝ} (p : bandSet B) : (0 : ℤ) < ((p : ℕ) : ℤ) := by
  exact_mod_cast bandSet_coe_pos p

/-- The residue of an integer modulo `q > 0` as an element of `Fin q`. -/
def resFin (q : ℕ) (hq : 0 < q) (n : ℤ) : Fin q :=
  ⟨(n % (q : ℤ)).toNat, by
    have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have h1 := Int.emod_nonneg n hq'.ne'
    have h2 := Int.emod_lt_of_pos n hq'
    omega⟩

theorem resFin_val (q : ℕ) (hq : 0 < q) (n : ℤ) :
    ((resFin q hq n : ℕ) : ℤ) = n % (q : ℤ) := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have h1 := Int.emod_nonneg n hq'.ne'
  simp only [resFin]
  omega

theorem resFin_eq_iff (q : ℕ) (hq : 0 < q) (n n' : ℤ) :
    resFin q hq n = resFin q hq n' ↔ (q : ℤ) ∣ n - n' := by
  rw [Fin.ext_iff, ← Int.natCast_inj, resFin_val, resFin_val, ← Int.ModEq,
    Int.modEq_iff_dvd]
  constructor
  · intro h; rw [← dvd_neg, neg_sub]; exact h
  · intro h; rw [← dvd_neg, neg_sub]; exact h

/-- `q ∣ n + c` iff the residue of `n` is that of `−c`. -/
theorem dvd_add_iff_resFin (q : ℕ) (hq : 0 < q) (n c : ℤ) :
    (q : ℤ) ∣ n + c ↔ resFin q hq n = resFin q hq (-c) := by
  rw [resFin_eq_iff, sub_neg_eq_add]

/-- The residue vector `(n mod p)_{p∈S}`. -/
def resVec (B : ℝ) (n : ℤ) : OmegaB B := fun p => resFin p (bandSet_coe_pos p) n

theorem card_omegaB (B : ℝ) : Fintype.card (OmegaB B) = oaiQ B := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  unfold oaiQ
  exact Finset.prod_coe_sort (bandSet B) (fun p => p)

theorem dvd_oaiQ_iff (B : ℝ) (z : ℤ) :
    (oaiQ B : ℤ) ∣ z ↔ ∀ p ∈ bandSet B, (p : ℤ) ∣ z := by
  constructor
  · intro h p hp
    exact (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun q => q) hp)).trans h
  · intro h
    unfold oaiQ
    push_cast
    refine Finset.prod_dvd_of_coprime ?_ h
    intro p hp q hq hpq
    have hp' := bandSet_prime hp
    have hq' := bandSet_prime hq
    exact Int.isCoprime_iff_gcd_eq_one.2 (by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes hp' hq').2 hpq)

theorem resVec_eq_iff (B : ℝ) (n n' : ℤ) :
    resVec B n = resVec B n' ↔ (oaiQ B : ℤ) ∣ n - n' := by
  rw [dvd_oaiQ_iff]
  constructor
  · intro h p hp
    have := congrFun h ⟨p, hp⟩
    exact (resFin_eq_iff _ _ n n').1 this
  · intro h
    funext p
    exact (resFin_eq_iff _ _ n n').2 (h p p.2)

theorem resVec_injOn (B : ℝ) :
    Set.InjOn (fun n : ℕ => resVec B (n : ℤ)) (Finset.range (oaiQ B) : Set ℕ) := by
  intro n hn n' hn' h
  simp only [Finset.coe_range, Set.mem_Iio] at hn hn'
  have := (resVec_eq_iff B n n').1 h
  obtain ⟨k, hk⟩ := this
  have hQ : (0 : ℤ) < oaiQ B := by exact_mod_cast oaiQ_pos B
  have h1 : (n : ℤ) < oaiQ B := by exact_mod_cast hn
  have h2 : (n' : ℤ) < oaiQ B := by exact_mod_cast hn'
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hk' | hk' | hk'
    · have : (oaiQ B : ℤ) * k ≤ -(oaiQ B : ℤ) := by nlinarith
      omega
    · exact hk'
    · have : (oaiQ B : ℤ) ≤ (oaiQ B : ℤ) * k := by nlinarith
      omega
  subst hk0
  omega

theorem resVec_bijOn (B : ℝ) :
    ∀ x : OmegaB B, ∃ n ∈ Finset.range (oaiQ B), resVec B (n : ℤ) = x := by
  have hinj := resVec_injOn B
  have himg : (Finset.range (oaiQ B)).image (fun n : ℕ => resVec B (n : ℤ)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_omegaB]
  intro x
  have : x ∈ (Finset.range (oaiQ B)).image (fun n : ℕ => resVec B (n : ℤ)) := by
    rw [himg]; exact Finset.mem_univ x
  simpa using this

/-- The lift of a residue vector to `[0, Q_B)`. -/
def liftΩ (B : ℝ) (x : OmegaB B) : ℤ := ((resVec_bijOn B x).choose : ℕ)

theorem resVec_liftΩ (B : ℝ) (x : OmegaB B) : resVec B (liftΩ B x) = x :=
  (resVec_bijOn B x).choose_spec.2

theorem liftΩ_mem (B : ℝ) (x : OmegaB B) : (resVec_bijOn B x).choose < oaiQ B :=
  Finset.mem_range.1 (resVec_bijOn B x).choose_spec.1

theorem liftΩ_resVec (B : ℝ) {n : ℕ} (hn : n < oaiQ B) : liftΩ B (resVec B n) = n := by
  have := resVec_injOn B (Finset.mem_coe.2 (Finset.mem_range.2 (liftΩ_mem B (resVec B n))))
    (Finset.mem_coe.2 (Finset.mem_range.2 hn)) (resVec_liftΩ B (resVec B n))
  simp only [liftΩ]
  exact_mod_cast this

/-- The uniform average on `Ω`. -/
def avgΩ (B : ℝ) (G : OmegaB B → ℝ) : ℝ := (Fintype.card (OmegaB B) : ℝ)⁻¹ * ∑ x, G x

/-- `E f = E_Ω (f ∘ lift)`. -/
theorem resAvg_eq_avgΩ (B : ℝ) (f : ℤ → ℝ) :
    resAvg B f = avgΩ B (fun x => f (liftΩ B x)) := by
  unfold resAvg avgΩ
  rw [card_omegaB]
  congr 1
  symm
  refine Finset.sum_nbij' (fun x => (resVec_bijOn B x).choose) (fun n => resVec B (n : ℤ))
    ?_ ?_ ?_ ?_ ?_
  · intro x _; exact (resVec_bijOn B x).choose_spec.1
  · intro n _; exact Finset.mem_univ _
  · intro x _; exact (resVec_bijOn B x).choose_spec.2
  · intro n hn
    have := liftΩ_resVec B (Finset.mem_range.1 hn)
    simp only [liftΩ] at this
    exact_mod_cast this
  · intro x _; rfl

theorem avgΩ_mono (B : ℝ) {G H : OmegaB B → ℝ} (h : ∀ x, G x ≤ H x) : avgΩ B G ≤ avgΩ B H := by
  unfold avgΩ
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem avgΩ_nonneg (B : ℝ) {G : OmegaB B → ℝ} (h : ∀ x, 0 ≤ G x) : 0 ≤ avgΩ B G := by
  unfold avgΩ
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h x)

theorem avgΩ_add (B : ℝ) (G H : OmegaB B → ℝ) :
    avgΩ B (fun x => G x + H x) = avgΩ B G + avgΩ B H := by
  unfold avgΩ; rw [Finset.sum_add_distrib]; ring

theorem avgΩ_sum (B : ℝ) {ι : Type*} (s : Finset ι) (G : ι → OmegaB B → ℝ) :
    avgΩ B (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, avgΩ B (G i) := by
  unfold avgΩ; rw [Finset.sum_comm, Finset.mul_sum]

theorem avgΩ_const_mul (B : ℝ) (c : ℝ) (G : OmegaB B → ℝ) :
    avgΩ B (fun x => c * G x) = c * avgΩ B G := by
  unfold avgΩ; rw [← Finset.mul_sum]; ring

theorem avgΩ_const (B : ℝ) (c : ℝ) : avgΩ B (fun _ => c) = c := by
  unfold avgΩ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (OmegaB B) : ℝ) ≠ 0 := by
    rw [card_omegaB]; exact_mod_cast (oaiQ_pos B).ne'
  field_simp

theorem abs_avgΩ_le (B : ℝ) (G : OmegaB B → ℝ) : |avgΩ B G| ≤ avgΩ B (fun x => |G x|) := by
  unfold avgΩ
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-! ### Merging coordinates and Fubini -/

/-- The point with the coordinates of `x` at the primes of `F` and of `y` elsewhere. -/
def mergeΩ {B : ℝ} (F : Finset ℕ) (x y : OmegaB B) : OmegaB B :=
  fun p => if (p : ℕ) ∈ F then x p else y p

/-- `G` depends only on the coordinates at the primes of `F`. -/
def DependsOn {B : ℝ} (F : Finset ℕ) (G : OmegaB B → ℝ) : Prop :=
  ∀ x y : OmegaB B, (∀ p : bandSet B, (p : ℕ) ∈ F → x p = y p) → G x = G y

theorem mergeΩ_agree {B : ℝ} (F : Finset ℕ) (x y : OmegaB B) :
    ∀ p : bandSet B, (p : ℕ) ∈ F → mergeΩ F x y p = x p := by
  intro p hp; simp [mergeΩ, hp]

theorem mergeΩ_agree_compl {B : ℝ} (F : Finset ℕ) (x y : OmegaB B) :
    ∀ p : bandSet B, (p : ℕ) ∉ F → mergeΩ F x y p = y p := by
  intro p hp; simp [mergeΩ, hp]

/-- The swap `(x, y) ↦ (merge x y, merge y x)` is an involution of `Ω × Ω`. -/
theorem mergeΩ_swap_invol {B : ℝ} (F : Finset ℕ) :
    Function.Involutive (fun xy : OmegaB B × OmegaB B => (mergeΩ F xy.1 xy.2, mergeΩ F xy.2 xy.1)) := by
  rintro ⟨x, y⟩
  ext p
  · by_cases hp : (p : ℕ) ∈ F <;> simp [mergeΩ, hp]
  · by_cases hp : (p : ℕ) ∈ F <;> simp [mergeΩ, hp]

/-- Fubini: `∑_x ∑_y R(x) G(merge x y) = |Ω| ∑_u R(u) G(u)` when `R` depends only on `F`. -/
theorem sum_sum_merge {B : ℝ} (F : Finset ℕ) {R : OmegaB B → ℝ} (hR : DependsOn F R)
    (G : OmegaB B → ℝ) :
    ∑ x, ∑ y, R x * G (mergeΩ F x y) =
      (Fintype.card (OmegaB B) : ℝ) * ∑ u, R u * G u := by
  have h1 : ∀ x y : OmegaB B, R x * G (mergeΩ F x y) =
      R (mergeΩ F x y) * G (mergeΩ F x y) := fun x y => by
    rw [hR x (mergeΩ F x y) fun p hp => (mergeΩ_agree F x y p hp).symm]
  simp_rw [h1]
  rw [← Fintype.sum_prod_type' (fun x y => R (mergeΩ F x y) * G (mergeΩ F x y))]
  set e := (mergeΩ_swap_invol (B := B) F).toPerm _
  have h2 := Equiv.sum_comp e (fun xy : OmegaB B × OmegaB B => R xy.1 * G xy.1)
  simp only [e, Function.Involutive.coe_toPerm] at h2
  rw [h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Fubini for averages: `E[R G] = E_x[R(x) E_y G(merge x y)]`. -/
theorem avgΩ_mul_eq_avgΩ_merge {B : ℝ} (F : Finset ℕ) {R : OmegaB B → ℝ} (hR : DependsOn F R)
    (G : OmegaB B → ℝ) :
    avgΩ B (fun u => R u * G u) =
      avgΩ B (fun x => R x * avgΩ B (fun y => G (mergeΩ F x y))) := by
  unfold avgΩ
  set c := (Fintype.card (OmegaB B) : ℝ) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef, card_omegaB]; exact_mod_cast (oaiQ_pos B).ne'
  have h3 : ∀ x, R x * (c⁻¹ * ∑ y, G (mergeΩ F x y)) =
      c⁻¹ * ∑ y, R x * G (mergeΩ F x y) := fun x => by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h4 : ∑ x, R x * (c⁻¹ * ∑ y, G (mergeΩ F x y)) =
      c⁻¹ * ∑ x, ∑ y, R x * G (mergeΩ F x y) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => h3 x
  rw [h4, sum_sum_merge F hR G, ← hcdef]
  field_simp

/-- The conditional triangle inequality `|E[R G]| ≤ E_x |R(x)| |E_y G(merge x y)|`. -/
theorem abs_avgΩ_mul_le {B : ℝ} (F : Finset ℕ) {R : OmegaB B → ℝ} (hR : DependsOn F R)
    (G : OmegaB B → ℝ) :
    |avgΩ B (fun u => R u * G u)| ≤
      avgΩ B (fun x => |R x| * |avgΩ B (fun y => G (mergeΩ F x y))|) := by
  rw [avgΩ_mul_eq_avgΩ_merge F hR G]
  refine (abs_avgΩ_le B _).trans (avgΩ_mono B fun x => ?_)
  rw [abs_mul]

/-- Positive integrands: `E G = E_x E_y G(merge x y)`. -/
theorem avgΩ_eq_avgΩ_merge {B : ℝ} (F : Finset ℕ) (G : OmegaB B → ℝ) :
    avgΩ B G = avgΩ B (fun x => avgΩ B (fun y => G (mergeΩ F x y))) := by
  have := avgΩ_mul_eq_avgΩ_merge F (R := fun _ => 1) (fun _ _ _ => rfl) G
  simpa using this

/-! ### Independence of the coordinates -/

/-- `E ∏_p ψ_p(x_p) = ∏_p p⁻¹ ∑_{a} ψ_p(a)`. -/
theorem avgΩ_prod (B : ℝ) (ψ : ∀ p : bandSet B, Fin (p : ℕ) → ℝ) :
    avgΩ B (fun x => ∏ p, ψ p (x p)) = ∏ p : bandSet B, ((p : ℕ) : ℝ)⁻¹ * ∑ a, ψ p a := by
  unfold avgΩ
  rw [← Fintype.prod_sum, Finset.prod_mul_distrib, Fintype.card_pi]
  congr 1
  push_cast
  rw [Finset.prod_inv_distrib]
  simp

end

end GelfondSarnak.Morphic
