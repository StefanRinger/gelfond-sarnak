import GelfondSarnak.LocalLaws.MixedLargeSZeck
import GelfondSarnak.PisotNumeration.COstSGt
import GelfondSarnak.Foundation.Digits
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Ordinary digit windows in case Z

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`: "Put `Q_a = q_a^{W_a}`
with `W_a` the floor of `log_{q_a} Q`. … In the ordinary bases use windows `[(u−1)W_a, uW_a)`
for `u ≥ 1`, starting at digit zero. A window's endpoint scale is `Q_a^u`. … Case Z. Take
`H_a = ⌈log_{Q_a} N⌉` … `D_0 = ∏_a Q_a^{H_a}`. … The exact readout at endpoint `Q_a^u` is
`e(α_{aj} s_{q_a}(⌊Q_a {v/Q_a^u}⌋))` for input `v`", and Section `cllt:mixed-tests`: "At each
ordinary base `q_a` all lower windows are independent of `t`, since `Q_a^{H_a}` divides `D_0` and
`B_0(P_ij(z+dt) − P_ij(z))` is an integer multiple of `d`."

* `mixedsOW`, `mixedsOQ`, `mixedsOH`, `mixedsOM`, `mixedsD0`: `W_a`, `Q_a`, `H_a`, the number of
  windows `M_a = ⌈L_* log_{Q_a} N⌉` and `D_0`;
* `mixedsOV`, `mixedsORead`: the upper coordinate `(v/Q_a^u, 0)` and its exact readout, a grid
  function of denominator `Q_a` (`mixedsORead_grid`, `mixedsORead_eq`);
* `mixedsOLow`: the digit sum of the lower windows; `mixedsOLow_shift`: invariance under shifts
  by multiples of `Q_a^{H_a}`;
* `mixeds_ordZ_split`: `s_q(v)` = lower windows + upper windows for `0 ≤ v < Q_a^{M_a}`;
* `mixeds_datum_shift`: the datum polynomial changes by a multiple of `D_0` along `z ↦ z + dt`,
  `d = B_p D_0 u`;
* `mixeds_integerValued`: a polynomial integral at the positive integers is integral at all
  natural numbers (the `(s+1)`-st forward difference vanishes).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ## Integrality -/

/-- An integer-valued polynomial at the positive integers takes integer values at all natural
numbers: the `(s+1)`-st forward difference at `0` vanishes. -/
theorem mixeds_integerValued {P : Polynomial ℚ} (hP : IntValuedPos P) : IntegerValued P := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · choose m hm using fun k : ℕ => hP (k + 1) (by omega)
    have h := congr_fun (Polynomial.fwdDiff_iter_degree_add_one_eq_zero P) (0 : ℚ)
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ'] at h
    set d := P.natDegree with hd
    have hk : ∀ k ∈ range (d + 1), (((-1 : ℤ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℤ)) •
        P.eval ((0 : ℚ) + (k + 1 : ℕ) • (1 : ℚ))) =
        (((-1 : ℤ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℤ) * m k : ℤ) : ℚ) := by
      intro k _
      rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add]
      have hmk := hm k
      push_cast at hmk ⊢
      rw [hmk]
    rw [Finset.sum_congr rfl hk] at h
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_smul, zero_add,
      Pi.zero_apply] at h
    rw [zsmul_eq_mul] at h
    refine ⟨-((-1 : ℤ) ^ (d + 1) * ∑ k ∈ range (d + 1),
      (-1 : ℤ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℤ) * m k), ?_⟩
    have hsq : ((-1 : ℚ) ^ (d + 1)) * ((-1 : ℚ) ^ (d + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    have h' : ((-1 : ℚ) ^ (d + 1)) * P.eval 0 =
        -(((∑ k ∈ range (d + 1), (-1 : ℤ) ^ (d + 1 - (k + 1)) *
          ((d + 1).choose (k + 1) : ℤ) * m k : ℤ)) : ℚ) := by
      push_cast at h ⊢
      linarith
    push_cast at h' ⊢
    calc P.eval 0 = ((-1 : ℚ) ^ (d + 1)) * (((-1 : ℚ) ^ (d + 1)) * P.eval 0) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = _ := by rw [h']; ring
  · exact hP n hn

/-! ## The ordinary block parameters -/

/-- `W_a = ⌊log_q Q⌋`, `Q = N^ε`. -/
def mixedsOW (q : ℕ) (ε N : ℝ) : ℕ := ⌊Real.logb q (costlQ ε N)⌋₊

/-- `Q_a = q^{W_a}`. -/
def mixedsOQ (q : ℕ) (ε N : ℝ) : ℕ := q ^ mixedsOW q ε N

/-- `H_a = ⌈log_{Q_a} N⌉`, the number of lower windows. -/
def mixedsOH (q : ℕ) (ε N : ℝ) : ℕ := ⌈Real.logb (mixedsOQ q ε N) N⌉₊

/-- `M_a = ⌈L_* log_{Q_a} N⌉`, the number of all windows. -/
def mixedsOM (q : ℕ) (Lstar ε N : ℝ) : ℕ := ⌈Lstar * Real.logb (mixedsOQ q ε N) N⌉₊

/-- `D_0 = ∏_a Q_a^{H_a}`. -/
def mixedsD0 {r : ℕ} (q : Fin r → ℕ) (ε N : ℝ) : ℕ :=
  ∏ a, mixedsOQ (q a) ε N ^ mixedsOH (q a) ε N

theorem mixedsD0_pos {r : ℕ} {q : Fin r → ℕ} (hq : ∀ a, 2 ≤ q a) (ε N : ℝ) :
    1 ≤ mixedsD0 q ε N := by
  unfold mixedsD0
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
  unfold mixedsOQ
  have := hq a
  positivity

/-- `Q_a^{H_a}` divides `D_0`. -/
theorem mixeds_dvd_D0 {r : ℕ} (q : Fin r → ℕ) (ε N : ℝ) (a : Fin r) :
    mixedsOQ (q a) ε N ^ mixedsOH (q a) ε N ∣ mixedsD0 q ε N :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ a)

/-! ## The upper coordinates and their exact readout -/

/-- The upper coordinate `𝒫_{a,u}(v) = (v/Q^u, 0)` as the vector `(Q^{-u}, 0)`. -/
def mixedsOV (Q u : ℕ) : Fin 2 → ℝ := fun m => if m = 0 then ((Q : ℝ) ^ u)⁻¹ else 0

/-- The exact readout `s_q(⌊Q {p_0}⌋)` of a point `p` of the torus at an ordinary upper
coordinate (`⌊Q p_0⌋ mod Q`). -/
def mixedsORead (q Q : ℕ) (p : Fin 2 → ℝ) : ℕ :=
  digitSum q ((⌊(Q : ℝ) * p 0⌋ % (Q : ℤ)).toNat)

/-- The readout character is a grid function of denominator `Q`. -/
theorem mixedsORead_grid (q Q : ℕ) (c : ℝ) :
    CUpGridFunction 2 Q (fun p => GelfondSarnak.e (c * mixedsORead q Q p)) := by
  intro y y' h
  have h0 := h 0
  simp only [mixedsORead]
  rw [show ⌊(Q : ℝ) * y 0⌋ % (Q : ℤ) = ⌊(Q : ℝ) * y' 0⌋ % (Q : ℤ) from h0]

theorem mixedsORead_norm (q Q : ℕ) (c : ℝ) (p : Fin 2 → ℝ) :
    ‖GelfondSarnak.e (c * mixedsORead q Q p)‖ ≤ 1 := by
  rw [GelfondSarnak.norm_e]

/-- The exact readout: at the coordinate `V (Q^{-(h+1)}, 0)` of an integer `V` the readout is the
digit sum of the block of `V` at zero-based height `h` (the window `u = h + 1`). -/
theorem mixedsORead_eq (q Q : ℕ) (hQ : 0 < Q) (V : ℤ) (h : ℕ) :
    mixedsORead q Q (fun m => (V : ℝ) * mixedsOV Q (h + 1) m) =
      digitSum q (integerBlock Q h V) := by
  unfold mixedsORead integerBlock
  congr 2
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpow : (0 : ℝ) < (Q : ℝ) ^ h := pow_pos hQr h
  have e1 : (Q : ℝ) * ((V : ℝ) * mixedsOV Q (h + 1) 0) = (V : ℝ) / ((Q ^ h : ℕ) : ℝ) := by
    simp only [mixedsOV, ite_true]
    push_cast
    field_simp
    ring
  have e2 : (V : ℝ) / ((Q ^ h : ℕ) : ℝ) = (((V : ℚ) / ((Q ^ h : ℕ) : ℚ) : ℚ) : ℝ) := by
    push_cast; rfl
  rw [e1, e2, Rat.floor_cast, Rat.floor_intCast_div_natCast]
  push_cast
  rfl

/-! ## The lower windows -/

/-- The digit sum of the lower windows `[0, H W)` of the integer part of an input: the base-`q`
digit sum of the Euclidean remainder modulo `Q^H`. -/
def mixedsOLow (q Q H : ℕ) (v : ℝ) : ℕ := digitSum q (integerRemainder Q H ⌊v⌋)

/-- The lower windows are invariant under shifts by multiples of `Q^H`. -/
theorem mixedsOLow_shift (q Q H : ℕ) (v : ℝ) (k : ℤ) (hk : (Q : ℤ) ^ H ∣ k) :
    mixedsOLow q Q H (v + k) = mixedsOLow q Q H v := by
  unfold mixedsOLow integerRemainder
  rw [Int.floor_add_intCast]
  obtain ⟨c, rfl⟩ := hk
  rw [Int.add_mul_emod_self_left]

/-- The base-`q` digit sum of `0 ≤ V < Q^M`, `Q = q^b`, splits into the lower windows `[0, H)`
and the upper windows `H ≤ h < M` (zero-based block heights). -/
theorem mixeds_ordZ_split {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) {H M : ℕ} (hHM : H ≤ M) (V : ℤ)
    (h0 : 0 ≤ V) (hV : V < ((q ^ b : ℕ) : ℤ) ^ M) :
    (ordZ q V : ℝ) = (digitSum q (integerRemainder (q ^ b) H V) : ℝ) +
      ∑ k ∈ range (M - H), (digitSum q (integerBlock (q ^ b) (H + k) V) : ℝ) := by
  have hall := weightedDigitSum_integerRemainder_blocks hq hb (fun d => (d : ℝ)) (by simp) M V
  have hlow := weightedDigitSum_integerRemainder_blocks hq hb (fun d => (d : ℝ)) (by simp) H V
  simp only [weightedDigitSum_cast] at hall hlow
  have hrem : integerRemainder (q ^ b) M V = V.toNat := by
    unfold integerRemainder
    rw [Int.emod_eq_of_lt h0 (by exact_mod_cast hV)]
  rw [hrem] at hall
  unfold ordZ
  rw [hall, hlow, ← Finset.sum_range_add_sum_Ico _ hHM, Finset.sum_Ico_eq_sum_range]

/-! ## The datum polynomial along the inner progression -/

/-- `B_p R(A + B_p c) − B_p R(A)` is a multiple of `B_p c`: the polynomial `R = (∑ a_l x^l)/B_p`
changes by an integer multiple of `c`. -/
theorem mixeds_polyR_diff (s : ℕ) (cf : ℕ → ℤ) {Bp : ℕ} (hBp : Bp ≠ 0) (A c : ℤ) :
    ∃ K : ℤ, csmp2PolyR s cf Bp ((A : ℝ) + (Bp : ℝ) * c) - csmp2PolyR s cf Bp A = c * K := by
  have hdvd : ∀ l : ℕ, ∃ k : ℤ, (A + (Bp : ℤ) * c) ^ l - A ^ l = (Bp : ℤ) * c * k := by
    intro l
    have := sub_dvd_pow_sub_pow (A + (Bp : ℤ) * c) A l
    rw [add_sub_cancel_left] at this
    exact this
  choose k hk using hdvd
  refine ⟨∑ l ∈ range (s + 1), cf l * k l, ?_⟩
  have hB : (Bp : ℝ) ≠ 0 := by exact_mod_cast hBp
  unfold csmp2PolyR
  rw [← sub_div, ← Finset.sum_sub_distrib, div_eq_iff hB]
  have e1 : ∀ l ∈ range (s + 1), (cf l : ℝ) * ((A : ℝ) + (Bp : ℝ) * c) ^ l - (cf l : ℝ) * (A : ℝ) ^ l =
      (cf l : ℝ) * ((Bp : ℝ) * c * k l) := by
    intro l _
    have := congrArg (fun z : ℤ => (z : ℝ)) (hk l)
    push_cast at this
    rw [← mul_sub, this]
  rw [Finset.sum_congr rfl e1]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Paper: `cllt:mixed-tests`, "`B_0(P_ij(z+dt) − P_ij(z))` is an integer multiple of `d`": along
`z ↦ z + B_p D₀ u t` the datum polynomial `P(m(y+z)+j) + b` changes by `D₀` times an integer. -/
theorem mixeds_datum_shift (s : ℕ) (cf : ℕ → ℤ) {Bp : ℕ} (hBp : Bp ≠ 0) (m : ℤ) (j b : ℕ)
    (y : ℤ) (D₀ u : ℕ) (z t : ℤ) :
    ∃ K : ℤ, (csmp2PolyX s cf Bp m j b y).eval ((z : ℝ) + ((Bp * (D₀ * u) : ℕ) : ℝ) * t) =
      (csmp2PolyX s cf Bp m j b y).eval (z : ℝ) + (((D₀ : ℤ) * K : ℤ) : ℝ) := by
  obtain ⟨K, hK⟩ := mixeds_polyR_diff s cf hBp (m * (y + z) + j) (m * (D₀ * u) * t)
  refine ⟨m * u * t * K, ?_⟩
  rw [csmp2PolyX_eval, csmp2PolyX_eval]
  have e1 : (m : ℝ) * ((y : ℝ) + ((z : ℝ) + ((Bp * (D₀ * u) : ℕ) : ℝ) * t)) + j =
      (((m * (y + z) + j : ℤ)) : ℝ) + (Bp : ℝ) * ((m * (D₀ * u) * t : ℤ) : ℝ) := by
    push_cast; ring
  have e2 : (m : ℝ) * ((y : ℝ) + (z : ℝ)) + j = (((m * (y + z) + j : ℤ)) : ℝ) := by
    push_cast; ring
  rw [e1, e2]
  have : csmp2PolyR s cf Bp ((((m * (y + z) + j : ℤ)) : ℝ) + (Bp : ℝ) * ((m * (D₀ * u) * t : ℤ) : ℝ))
      = csmp2PolyR s cf Bp (((m * (y + z) + j : ℤ)) : ℝ) + ((m * (D₀ * u) * t : ℤ) : ℝ) * K := by
    linarith
  rw [this]
  push_cast
  ring

end GelfondSarnak.LocalLaws
