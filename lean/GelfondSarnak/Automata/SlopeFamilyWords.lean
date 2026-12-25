import GelfondSarnak.Automata.SlopeBlockGap
import GelfondSarnak.Automata.SlopeResidue
import GelfondSarnak.Automata.SlopeCuts
import Mathlib.Data.Nat.ModEq

/-!
# The literal words of one comparison family (two slopes)

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Actual block inputs and common
outgoing data": "Take the integers `ν_0 = v q^{b-R} + ⌊(A + Z u)/c⌋`, `ν_i = ⌊P_i/c⌋` […] At a
slope-`d` label, write `⌊(A+Zu)/c⌋ = ⌊(A+Zk)/c⌋ + Z (u-k)/c`. Its second term is an integer
multiple of `Z`."

Here the leading input is `ν_0 = v q^{b-R} + ⌈(A + Z k)/c⌉ + Z ⌊u/c⌋` with `u ≡ k (mod c)`, which
is the paper's choice with the lower point `A` rounded up to the next admissible integer. The
reference word is then literally the low word, the control word, one zero and the high digits of
`c v`; the other label carries the reset word in its top digits (choice of `v`) and the reset just
below the cut (choice of `k`), with a common lower value for both controls.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Uniqueness of quotient and remainder. -/
theorem div_mod_of_eq {N B t r : ℕ} (hB : 0 < B) (h : N = B * t + r) (hr : r < B) :
    N / B = t ∧ N % B = r :=
  (Nat.div_mod_unique hB).mpr ⟨by rw [h]; ring, hr⟩

/-- Paper: b:two-slopes. A variation below `q^{b-R}` changes neither the outgoing carry
nor the high digits. -/
theorem split_high {q : ℕ} (hq : 0 < q) {b R : ℕ} (hR : R ≤ b) (y Y : ℕ)
    (hY : Y < q ^ (b - R)) :
    (y * q ^ (b - R) + Y) / q ^ b = y / q ^ R ∧
      (y * q ^ (b - R) + Y) % q ^ b = (y % q ^ R) * q ^ (b - R) + Y := by
  have hb : q ^ b = q ^ R * q ^ (b - R) := by rw [← pow_add]; congr 1; omega
  have h1 : y % q ^ R + 1 ≤ q ^ R := Nat.mod_lt _ (pow_pos hq R)
  apply div_mod_of_eq (pow_pos hq b)
  · have h2 := Nat.mod_add_div y (q ^ R)
    rw [hb]
    conv_lhs => rw [← h2]
    ring
  · rw [hb]
    calc (y % q ^ R) * q ^ (b - R) + Y < (y % q ^ R) * q ^ (b - R) + q ^ (b - R) := by omega
      _ = (y % q ^ R + 1) * q ^ (b - R) := by ring
      _ ≤ q ^ R * q ^ (b - R) := Nat.mul_le_mul_right _ h1

/-- Paper: b:two-slopes ("Finally choose `v`"). If the top `ℓ + 1` digits of
`β + y q^{b-ℓ-1}` are `w₀` followed by a zero, a variation below `q^{b-ℓ-1}` changes neither the
outgoing carry nor the top `ℓ` digits, and causes no wrap-around. -/
theorem split_other {q : ℕ} (hq : 2 ≤ q) {b ℓ : ℕ} (hb : ℓ + 1 ≤ b) (β y w₀ Y : ℕ)
    (hw₀ : w₀ < q ^ ℓ) (hy : (β / q ^ (b - (ℓ + 1)) + y) % q ^ (ℓ + 1) = w₀ * q)
    (hY : Y < q ^ (b - (ℓ + 1))) :
    (β + y * q ^ (b - (ℓ + 1)) + Y) / q ^ b = (β + y * q ^ (b - (ℓ + 1))) / q ^ b ∧
    (β + y * q ^ (b - (ℓ + 1)) + Y) % q ^ b = (β + y * q ^ (b - (ℓ + 1))) % q ^ b + Y ∧
    (β + y * q ^ (b - (ℓ + 1)) + Y) / q ^ (b - ℓ) % q ^ ℓ = w₀ := by
  have hq0 : 0 < q := by omega
  obtain ⟨D, hDdef⟩ : ∃ D, D = q ^ (b - (ℓ + 1)) := ⟨_, rfl⟩
  rw [← hDdef] at hy hY ⊢
  have hD : 0 < D := by rw [hDdef]; exact pow_pos hq0 _
  have hb' : q ^ b = q ^ (ℓ + 1) * D := by rw [hDdef, ← pow_add]; congr 1; omega
  have hbl : q ^ (b - ℓ) = D * q := by rw [hDdef, ← pow_succ]; congr 1; omega
  obtain ⟨t, htdef⟩ : ∃ t, t = (β / D + y) / q ^ (ℓ + 1) := ⟨_, rfl⟩
  have hβ := Nat.mod_add_div β D
  have hs2 := Nat.mod_add_div (β / D + y) (q ^ (ℓ + 1))
  rw [hy, ← htdef] at hs2
  have hβl := Nat.mod_lt β hD
  have e1 : β + y * D = q ^ b * t + (w₀ * q * D + β % D) := by
    have e2 : β + y * D = (β / D + y) * D + β % D := by
      conv_lhs => rw [← hβ]
      ring
    rw [e2, ← hs2, hb']
    ring
  have hw1 : (w₀ + 1) * q ≤ q ^ (ℓ + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right q hw₀
  have hlt0 : β % D + Y < q * D := by
    have : 2 * D ≤ q * D := Nat.mul_le_mul_right D hq
    omega
  have hlt : w₀ * q * D + (β % D + Y) < q ^ b := by
    rw [hb']
    calc w₀ * q * D + (β % D + Y) < w₀ * q * D + q * D := by omega
      _ = (w₀ + 1) * q * D := by ring
      _ ≤ q ^ (ℓ + 1) * D := Nat.mul_le_mul_right D hw1
  have hlt' : w₀ * q * D + β % D < q ^ b := by omega
  have hN := div_mod_of_eq (pow_pos hq0 b) (show β + y * D + Y = q ^ b * t + (w₀ * q * D + (β % D + Y))
    by rw [e1]; ring) hlt
  have hH := div_mod_of_eq (pow_pos hq0 b) e1 hlt'
  refine ⟨by rw [hN.1, hH.1], by rw [hN.2, hH.2]; ring, ?_⟩
  have h3 : β + y * D + Y = q ^ (b - ℓ) * (q ^ ℓ * t + w₀) + (β % D + Y) := by
    rw [e1, hbl, hb', pow_succ]
    ring
  have h4 := div_mod_of_eq (pow_pos hq0 _) h3 (by rw [hbl, mul_comm]; exact hlt0)
  rw [h4.1]
  exact (div_mod_of_eq (pow_pos hq0 ℓ) rfl hw₀).2

/-- The reduction modulo the cut `q^ell` ignores the high part. -/
theorem other_mod_cut {q : ℕ} (hq : 0 < q) {b ℓ ell : ℕ} (hellb : ell ≤ b - (ℓ + 1)) (hlb : ℓ + 1 ≤ b)
    (β y E : ℕ) :
    ((β + y * q ^ (b - (ℓ + 1))) % q ^ b + E) % q ^ ell = (β + E) % q ^ ell := by
  have hdvd1 : q ^ ell ∣ q ^ b := pow_dvd_pow q (by omega)
  have hdvd2 : q ^ ell ∣ q ^ (b - (ℓ + 1)) := pow_dvd_pow q hellb
  have h1 : (β + y * q ^ (b - (ℓ + 1))) % q ^ b ≡ β + y * q ^ (b - (ℓ + 1)) [MOD q ^ ell] :=
    (Nat.mod_modEq _ _).of_dvd hdvd1
  have h2 : y * q ^ (b - (ℓ + 1)) ≡ 0 [MOD q ^ ell] :=
    (Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_left hdvd2 y)
  have h3 : β + y * q ^ (b - (ℓ + 1)) ≡ β + 0 [MOD q ^ ell] := Nat.ModEq.add_left β h2
  rw [add_zero] at h3
  exact Nat.ModEq.add_right E (h1.trans h3)

/-- Paper: b:two-slopes (test (2)). A value at position `w₀ q^{ell-ℓ} + ρ` modulo the cut
has the low remainder `ρ` and the digit block `w₀` just below the cut. -/
theorem window_digits {q : ℕ} (hq : 0 < q) {ℓ ell : ℕ} (hle : ℓ ≤ ell) (V w₀ ρ : ℕ)
    (hV : V % q ^ ell = w₀ * q ^ (ell - ℓ) + ρ) (hρ : ρ < q ^ (ell - ℓ)) (hw₀ : w₀ < q ^ ℓ) :
    V % q ^ (ell - ℓ) = ρ ∧ V / q ^ (ell - ℓ) % q ^ ℓ = w₀ := by
  have hZ : q ^ ell = q ^ (ell - ℓ) * q ^ ℓ := by rw [← pow_add]; congr 1; omega
  have hdvd : q ^ (ell - ℓ) ∣ q ^ ell := pow_dvd_pow q (by omega)
  constructor
  · rw [← Nat.mod_mod_of_dvd V hdvd, hV]
    exact (div_mod_of_eq (pow_pos hq _) (by ring) hρ).2
  · rw [← Nat.mod_mul_right_div_self, ← hZ, hV]
    exact (div_mod_of_eq (pow_pos hq _) (by ring) hρ).1

/-- The top block of a fixed word with prescribed top digits. -/
theorem top_word {q : ℕ} (hq : 2 ≤ q) {b : ℕ} (z : List (Fin q)) (hzb : z.length ≤ b) (N : ℕ)
    (htop : N / q ^ (b - z.length) % q ^ z.length = lsdWordValue z) :
    fixedLSDWord (q := q) (by omega) b N =
      fixedLSDWord (by omega) (b - z.length) N ++ z := by
  have h := fixedLSDWord_split hq (b - z.length) z.length N
  rw [show b - z.length + z.length = b by omega] at h
  rw [h]
  congr 1
  rw [fixedLSDWord_congr (by omega) z.length (N / q ^ (b - z.length)) (lsdWordValue z)]
  · exact fixedLSDWord_eq_of_exact_value hq z.length _ z rfl rfl
  · rw [htop, Nat.mod_eq_of_lt (lsdWordValue_lt hq z)]

/-- The reset block read as a digit block. -/
theorem digitBlock_of_value {q : ℕ} (hq : 2 ≤ q) (z : List (Fin q)) :
    finFunctionFinEquiv.symm (⟨lsdWordValue z, lsdWordValue_lt hq z⟩ : Fin (q ^ z.length)) = z.get := by
  apply List.ofFn_injective
  rw [List.ofFn_get]
  have h := fixedLSDWord_eq_of_exact_value hq z.length (lsdWordValue z) z rfl rfl
  have h2 : (⟨lsdWordValue z, lsdWordValue_lt hq z⟩ : Fin (q ^ z.length)) =
      ⟨lsdWordValue z % q ^ z.length, Nat.mod_lt _ (by have := lsdWordValue_lt hq z; omega)⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (lsdWordValue_lt hq z)).symm
  rw [h2]
  exact h

/-- A digit block equal to the reset word does not avoid it. -/
theorem not_avoidsReset_self {q r : ℕ} (z : DigitBlock q r) : ¬ AvoidsReset z z := by
  intro h
  exact h 0 (by omega) (by funext i; simp)

/-- One comparison family of the two-slope construction: the low length, the two control words
(including their residue loops) of one common length, the lower base point and the increments of
the active (`false`) and the flat (`true`) choice. -/
structure SlopeFamily (q a : ℕ) where
  ell : ℕ
  len : ℕ
  ctrl : Bool → List (Fin q)
  ctrl_length : ∀ s, (ctrl s).length = len
  A : ℕ
  inc : Bool → Fin a → ℕ

namespace SlopeFamily

variable {q a : ℕ} (φ : SlopeFamily q a)

/-- The value of a control word. -/
def u (s : Bool) : ℕ := lsdWordValue (φ.ctrl s)

/-- The ceiling `⌈(A + q^ell k)/c⌉`. -/
def e₀ (c k : ℕ) : ℕ := (φ.A + q ^ φ.ell * k + (c - 1)) / c

/-- The leading input `ν_0 = v D + ⌈(A + Z k)/c⌉ + Z ⌊u/c⌋`. -/
def lead (c k D v : ℕ) (s : Bool) : ℕ := v * D + φ.e₀ c k + q ^ φ.ell * (φ.u s / c)

/-- The lower value of the reference label at a vertex with incoming carry `r`. -/
def low (c k : ℕ) (f : Bool) (I : CubeVertex a) (r : ℕ) : ℕ :=
  (c * φ.e₀ c k - q ^ φ.ell * k) + c * ∑ i ∈ I, φ.inc f i + r

theorem e₀_bounds {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    φ.A + q ^ φ.ell * k ≤ c * φ.e₀ c k ∧ c * φ.e₀ c k < φ.A + q ^ φ.ell * k + c := by
  obtain ⟨e, he⟩ : ∃ e, e = φ.e₀ c k := ⟨_, rfl⟩
  have h1 : c * φ.e₀ c k + (φ.A + q ^ φ.ell * k + (c - 1)) % c = φ.A + q ^ φ.ell * k + (c - 1) :=
    Nat.div_add_mod _ c
  have h2 := Nat.mod_lt (φ.A + q ^ φ.ell * k + (c - 1)) (show 0 < c by omega)
  rw [← he] at h1 ⊢
  constructor <;> omega

/-- Paper: b:two-slopes. The reference total of a block input is `c v D + Z u` plus the
lower value. -/
theorem main_total {c : ℕ} (hc : 1 ≤ c) (k D v : ℕ) (s f : Bool) (r : ℕ) (I : CubeVertex a)
    (hk : φ.u s % c = k) :
    slopeTotal c (φ.lead c k D v s) (φ.inc f) 0 r I =
      (c * v) * D + q ^ φ.ell * φ.u s + φ.low c k f I r := by
  have hb := (φ.e₀_bounds hc k).1
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_left _ _) hb)
  have hu := Nat.div_add_mod (φ.u s) c
  rw [hk] at hu
  unfold low lead slopeTotal
  rw [ht, Nat.add_sub_cancel_left]
  have key : c * (v * D + φ.e₀ c k + q ^ φ.ell * (φ.u s / c) + ∑ i ∈ I, φ.inc f i) + 0 + r =
      c * φ.e₀ c k + (c * v * D + q ^ φ.ell * (c * (φ.u s / c)) + c * ∑ i ∈ I, φ.inc f i + r) := by
    ring
  rw [key, ht]
  conv_rhs => rw [← hu]
  ring

/-- Paper: b:two-slopes. The total of the other label: `β + d v D`, then the common
lower part, the active increments with the carry, and a multiple of the cut. -/
theorem other_total (c d k D v β : ℕ) (s f : Bool) (r : ℕ) (I : CubeVertex a) :
    slopeTotal d (φ.lead c k D v s) (φ.inc f) β r I =
      β + (d * v) * D + (d * φ.e₀ c k + (d * ∑ i ∈ I, φ.inc f i + r) +
        q ^ φ.ell * (d * (φ.u s / c))) := by
  unfold lead slopeTotal
  ring

/-- Paper: b:two-slopes. The reference word: low word, control word, one zero digit and
the high digits of `B = c v`. -/
theorem main_word (hq : 2 ≤ q) {b R : ℕ} (hb : φ.ell + φ.len + 1 + R = b) (B n' : ℕ)
    (ctrl' : List (Fin q)) (hlen' : ctrl'.length = φ.len) (hn' : n' < q ^ φ.ell) :
    fixedLSDWord (q := q) (by omega) b (B * q ^ (b - R) + (q ^ φ.ell * lsdWordValue ctrl' + n')) =
      fixedLSDWord (by omega) φ.ell n' ++
        (ctrl' ++ (⟨0, by omega⟩ :: fixedLSDWord (by omega) R (B % q ^ R))) := by
  have hq0 : 0 < q := by omega
  have hbR : b - R = φ.ell + φ.len + 1 := by omega
  have hval := lsdWordValue_lt hq ctrl'
  rw [hlen'] at hval
  have hY : q ^ φ.ell * lsdWordValue ctrl' + n' < q ^ (b - R) := by
    rw [hbR]
    calc q ^ φ.ell * lsdWordValue ctrl' + n' < q ^ φ.ell * lsdWordValue ctrl' + q ^ φ.ell := by omega
      _ = q ^ φ.ell * (lsdWordValue ctrl' + 1) := by ring
      _ ≤ q ^ φ.ell * q ^ φ.len := Nat.mul_le_mul_left _ hval
      _ ≤ q ^ φ.ell * q ^ φ.len * q := Nat.le_mul_of_pos_right _ hq0
      _ = q ^ (φ.ell + φ.len + 1) := by rw [pow_add, pow_add, pow_one]
  have hsplit := split_high hq0 (show R ≤ b by omega) B _ hY
  apply fixedLSDWord_eq_of_length_value hq
  · simp only [List.length_append, List.length_cons, fixedLSDWord_length, hlen']
    omega
  · rw [hsplit.2, lsdWordValue_append, lsdWordValue_append, lsdWordValue_cons,
      fixedLSDWord_value_of_lt (by omega) φ.ell n' hn',
      fixedLSDWord_value_of_lt (by omega) R _ (Nat.mod_lt _ (pow_pos hq0 R)), fixedLSDWord_length,
      hlen', hbR]
    simp only [Fin.val_mk, zero_add]
    ring

/-- Paper: b:two-slopes. The outgoing carry of the reference label is `⌊c v / q^R⌋`. -/
theorem main_quotient (hq : 2 ≤ q) {b R : ℕ} (hb : φ.ell + φ.len + 1 + R = b) (B n' : ℕ)
    (ctrl' : List (Fin q)) (hlen' : ctrl'.length = φ.len) (hn' : n' < q ^ φ.ell) :
    (B * q ^ (b - R) + (q ^ φ.ell * lsdWordValue ctrl' + n')) / q ^ b = B / q ^ R := by
  have hq0 : 0 < q := by omega
  have hbR : b - R = φ.ell + φ.len + 1 := by omega
  have hval := lsdWordValue_lt hq ctrl'
  rw [hlen'] at hval
  have hY : q ^ φ.ell * lsdWordValue ctrl' + n' < q ^ (b - R) := by
    rw [hbR]
    calc q ^ φ.ell * lsdWordValue ctrl' + n' < q ^ φ.ell * lsdWordValue ctrl' + q ^ φ.ell := by omega
      _ = q ^ φ.ell * (lsdWordValue ctrl' + 1) := by ring
      _ ≤ q ^ φ.ell * q ^ φ.len := Nat.mul_le_mul_left _ hval
      _ ≤ q ^ φ.ell * q ^ φ.len * q := Nat.le_mul_of_pos_right _ hq0
      _ = q ^ (φ.ell + φ.len + 1) := by rw [pow_add, pow_add, pow_one]
  exact (split_high hq0 (show R ≤ b by omega) B _ hY).1

end SlopeFamily

end

end GelfondSarnak.Automata
