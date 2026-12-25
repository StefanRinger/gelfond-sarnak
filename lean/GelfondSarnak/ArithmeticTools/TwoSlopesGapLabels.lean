import GelfondSarnak.ArithmeticTools.TwoSlopesDecay
import GelfondSarnak.Automata.SlopeBlockGapProof
import GelfondSarnak.Automata.ProtectedOutgoing

/-!
# Protected labels of two slopes

Paper, proof of Lemma `b:two-slopes`, paragraphs "Preparing the cuts" and "Actual block inputs
and common outgoing data": "At a nonreference slope-`c` label, the part below the cut is unchanged
between the two controls since their contributions are multiples of `Z`. Test (1) and the margin
[…] ensure that the image and the carry into that control are the same throughout the family. At a
slope-`d` label […] Test (2) and `d/c ≤ 1` yield the identical conclusion there […] In each case
taking the left quotient of the two controls cancels the lower permutations exactly. […] Dividing by
its flat counterpart cancels the other labels completely." and "For every label […] require that
`D + e v q^{b-R}` have a reset in its highest `L` block digits and be at distance at least
`2ε q^{b-L}` from the next boundary of those digits."

The block total of a nonreference label of slope `e` and block offset `D` is
`D + e v q^{b-R} + W + Z m_s + x(f, I)`: a common part `W` below the cut `Z = q^ell`, the control
contribution `Z m_s` and the lower variation `x`. Under the top test (on the top digits
`y = ⌊D/q^{b-R}⌋ + e v mod q^R`) and the middle test (on `D + W` at the cut `Z₀ = q^{ell-L}`) the
outgoing image and carry are common to all choices and the flat comparison of the label is
trivial (`tsForeign_protected`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

/-! ### Segments -/

/-- Adding a small amount inside one cell leaves the segment above the cell unchanged. -/
theorem integerSegment_add_of_lt {cut radix : ℕ} (hcut : 0 < cut) (hradix : 0 < radix) (n off : ℕ)
    (h : n % cut + off < cut) :
    integerSegment cut radix hradix (n + off) = integerSegment cut radix hradix n := by
  apply Fin.ext
  change ((n + off) / cut) % radix = (n / cut) % radix
  congr 1
  have h1 := Nat.div_add_mod n cut
  have h2 : n + off = cut * (n / cut) + (n % cut + off) := by omega
  rw [h2, Nat.mul_add_div hcut, Nat.div_eq_of_lt h, Nat.add_zero]

/-- Congruent numbers modulo the segment block have the same segment. -/
theorem integerSegment_congr {cut radix : ℕ} (hradix : 0 < radix) (n n' : ℕ)
    (h : n % (radix * cut) = n' % (radix * cut)) :
    integerSegment cut radix hradix n = integerSegment cut radix hradix n' := by
  rw [← integerSegment_mod cut radix hradix n, h, integerSegment_mod]

/-! ### The top digits -/

/-- Paper, proof of `b:two-slopes`: the block total of a label splits at the top `R` digits:
`N = κ q^b + (y q^{b-R} + D_lo + var)` with `y = (⌊D/q^{b-R}⌋ + e v) mod q^R`. -/
theorem tsTop_split {q : ℕ} {b R : ℕ} (hRb : R ≤ b) (D e v var : ℕ) :
    D + e * v * q ^ (b - R) + var =
      (D / q ^ (b - R) + e * v) / q ^ R * q ^ b +
        ((D / q ^ (b - R) + e * v) % q ^ R * q ^ (b - R) + (D % q ^ (b - R) + var)) := by
  have hb : q ^ b = q ^ R * q ^ (b - R) := by rw [← pow_add, Nat.add_sub_of_le hRb]
  have h1 := Nat.div_add_mod D (q ^ (b - R))
  have h2 := Nat.div_add_mod (D / q ^ (b - R) + e * v) (q ^ R)
  have e1 : D + e * v * q ^ (b - R) + var =
      (D / q ^ (b - R) + e * v) * q ^ (b - R) + (D % q ^ (b - R) + var) := by
    conv_lhs => rw [← h1]
    ring
  rw [e1]
  conv_lhs => rw [← h2]
  rw [hb]
  ring

/-- The top test bounds the lower part of the split. -/
theorem tsTop_lower_lt {q : ℕ} (hq : 0 < q) {b R L : ℕ} (hLR : L ≤ R) (hRb : R ≤ b) (y Dlo var : ℕ)
    (hy : y < q ^ R) (htest : y % q ^ (R - L) + 1 < q ^ (R - L))
    (hDlo : Dlo < q ^ (b - R)) (hvar : var < q ^ (b - R)) :
    (y * q ^ (b - R) + Dlo) % q ^ (b - L) + var < q ^ (b - L) ∧
      y * q ^ (b - R) + Dlo + var < q ^ b := by
  have hbL : q ^ (b - L) = q ^ (R - L) * q ^ (b - R) := by
    rw [← pow_add]; congr 1; omega
  have hb : q ^ b = q ^ L * q ^ (b - L) := by rw [← pow_add]; congr 1; omega
  have hR : q ^ R = q ^ L * q ^ (R - L) := by rw [← pow_add]; congr 1; omega
  have hcut : 0 < q ^ (R - L) := pow_pos hq _
  have hQ : 0 < q ^ (b - R) := pow_pos hq _
  have hy1 := Nat.div_add_mod y (q ^ (R - L))
  have hytop : y / q ^ (R - L) < q ^ L := by
    apply (Nat.div_lt_iff_lt_mul hcut).mpr
    rw [← hR]
    exact hy
  have hlow : y % q ^ (R - L) * q ^ (b - R) + Dlo < q ^ (b - L) := by
    rw [hbL]
    nlinarith
  have hmod : (y * q ^ (b - R) + Dlo) % q ^ (b - L) = y % q ^ (R - L) * q ^ (b - R) + Dlo := by
    have e : y * q ^ (b - R) + Dlo =
        y % q ^ (R - L) * q ^ (b - R) + Dlo + q ^ (b - L) * (y / q ^ (R - L)) := by
      rw [hbL]
      nlinarith [hy1]
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  constructor
  · rw [hmod, hbL]
    nlinarith
  · rw [hb, hbL]
    have h3 : (y / q ^ (R - L) + 1) * (q ^ (R - L) * q ^ (b - R)) ≤
        q ^ L * (q ^ (R - L) * q ^ (b - R)) := Nat.mul_le_mul_right _ hytop
    nlinarith

/-! ### The top and middle tests -/

/-- The top test of a label: a reset in the top `L` of the top `R` digits and a margin of one
unit below the top cell. -/
def TSTopGood {q r : ℕ} (z : DigitBlock q r) (hq : 0 < q) (R L : ℕ) (y : ℕ) : Prop :=
  ¬ AvoidsReset z
      (finFunctionFinEquiv.symm (integerSegment (q ^ (R - L)) (q ^ L) (pow_pos hq L) y)) ∧
    y % q ^ (R - L) + 1 < q ^ (R - L)

/-- The middle test of a label: a reset in the `L` digits below the cut `q^ell` and a margin
`xmax` below the cell `q^{ell-L}`. -/
def TSMidGood {q r : ℕ} (z : DigitBlock q r) (hq : 0 < q) (ell L xmax : ℕ) (n : ℕ) : Prop :=
  ¬ AvoidsReset z
      (finFunctionFinEquiv.symm (integerSegment (q ^ (ell - L)) (q ^ L) (pow_pos hq L) n)) ∧
    n % q ^ (ell - L) + xmax < q ^ (ell - L)

/-- A middle test with margin `mgn` at `n` gives the middle test with margin `xmax` at every
number congruent to `n + off` modulo the cut, when `off + xmax ≤ mgn`. -/
theorem TSMidGood.shift {q r : ℕ} {z : DigitBlock q r} {hq : 0 < q} {ell L mgn : ℕ} {n : ℕ}
    (h : TSMidGood z hq ell L mgn n) (hL : L ≤ ell) (off xmax : ℕ) (hoff : off + xmax ≤ mgn)
    (W : ℕ) (hW : W % q ^ ell = (n + off) % q ^ ell) : TSMidGood z hq ell L xmax W := by
  have hZ₀ : 0 < q ^ (ell - L) := pow_pos hq _
  have hZ : q ^ L * q ^ (ell - L) = q ^ ell := by rw [← pow_add]; congr 1; omega
  have hlt : n % q ^ (ell - L) + off < q ^ (ell - L) := by have := h.2; omega
  have hseg : integerSegment (q ^ (ell - L)) (q ^ L) (pow_pos hq L) W =
      integerSegment (q ^ (ell - L)) (q ^ L) (pow_pos hq L) n := by
    rw [integerSegment_congr (pow_pos hq L) W (n + off) (by rw [hZ]; exact hW)]
    exact integerSegment_add_of_lt hZ₀ _ n off hlt
  have hdvd : q ^ (ell - L) ∣ q ^ ell := pow_dvd_pow q (by omega)
  have hmod : W % q ^ (ell - L) = n % q ^ (ell - L) + off := by
    rw [← Nat.mod_mod_of_dvd W hdvd, hW, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hlt), Nat.mod_eq_of_lt hlt]
  refine ⟨by rw [hseg]; exact h.1, ?_⟩
  rw [hmod]
  have := h.2
  omega

/-! ### Protected labels -/

section Protected

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S}
  (F : ResetFrame M)

/-- Paper, proof of `b:two-slopes`, "Actual block inputs and common outgoing data": a
nonreference label whose block totals are `D + e v q^{b-R} + W + Z m_s + x(f, I)` with the top and
middle tests leaves every choice at one image with one carry, and its flat comparison is
trivial. -/
theorem tsForeign_protected (hq : 2 ≤ q) {a : ℕ} (b R L ell : ℕ) (hLR : L ≤ R) (hRb : R ≤ b)
    (hLell : L ≤ ell) (hell : ell ≤ b - R) (D : ℕ) (e v W xmax : ℕ)
    (htop : TSTopGood F.resetDigits (by omega) R L ((D / q ^ (b - R) + e * v) % q ^ R))
    (hmid : TSMidGood F.resetDigits (by omega) ell L xmax (D + W))
    (m : Bool → ℕ) (x : Bool → CubeVertex a → ℕ) (hx : ∀ f I, x f I ≤ xmax)
    (hvar : ∀ s f I, W + q ^ ell * m s + x f I < q ^ (b - R))
    (total : Bool → Bool → CubeVertex a → ℕ)
    (htotal : ∀ f s I, total f s I = D + e * v * q ^ (b - R) + (W + q ^ ell * m s + x f I)) :
    (∃ V : ResetFrame.Image (M := M), ∀ f s I (U : ResetFrame.Image (M := M)),
        F.act U (fixedLSDWord (by omega) b (total f s I)) = V) ∧
      (∀ f s I, total f s I / q ^ b = (D / q ^ (b - R) + e * v) / q ^ R) ∧
      (∀ incoming : CubeVertex a → ResetFrame.Image (M := M),
        (F.wordChoice incoming (fun I => fixedLSDWord (by omega) b (total false true I)) *
            (F.wordChoice incoming (fun I => fixedLSDWord (by omega) b (total false false I)))⁻¹) *
          (F.wordChoice incoming (fun I => fixedLSDWord (by omega) b (total true true I)) *
            (F.wordChoice incoming (fun I => fixedLSDWord (by omega) b (total true false I)))⁻¹)⁻¹ =
          1) := by
  have hq0 : 0 < q := by omega
  set y := (D / q ^ (b - R) + e * v) % q ^ R with hydef
  set Dlo := D % q ^ (b - R) with hDlodef
  have hy : y < q ^ R := Nat.mod_lt _ (pow_pos hq0 R)
  have hDlo : Dlo < q ^ (b - R) := Nat.mod_lt _ (pow_pos hq0 _)
  have hsplit (f s I) : total f s I =
      (D / q ^ (b - R) + e * v) / q ^ R * q ^ b +
        (y * q ^ (b - R) + Dlo + (W + q ^ ell * m s + x f I)) := by
    rw [htotal, tsTop_split hRb]
    ring
  have hlow (f s I) := tsTop_lower_lt hq0 hLR hRb y Dlo (W + q ^ ell * m s + x f I) hy htop.2 hDlo
    (hvar s f I)
  have hmodb (f s I) : total f s I % q ^ b = y * q ^ (b - R) + Dlo + (W + q ^ ell * m s + x f I) := by
    rw [hsplit, Nat.mul_comm _ (q ^ b), Nat.mul_add_mod, Nat.mod_eq_of_lt (hlow f s I).2]
  have hdivb (f s I) : total f s I / q ^ b = (D / q ^ (b - R) + e * v) / q ^ R := by
    rw [hsplit, Nat.mul_comm _ (q ^ b), Nat.mul_add_div (pow_pos hq0 b),
      Nat.div_eq_of_lt (hlow f s I).2, Nat.add_zero]
  refine ⟨?_, hdivb, ?_⟩
  · -- the common outgoing image
    have hbL : b - L + L = b := by omega
    have hseg : integerSegment (q ^ (b - L)) (q ^ L) (pow_pos hq0 L) (y * q ^ (b - R) + Dlo) =
        integerSegment (q ^ (R - L)) (q ^ L) (pow_pos hq0 L) y := by
      apply Fin.ext
      change ((y * q ^ (b - R) + Dlo) / q ^ (b - L)) % q ^ L = (y / q ^ (R - L)) % q ^ L
      have hbLe : q ^ (b - L) = q ^ (R - L) * q ^ (b - R) := by
        rw [← pow_add]; congr 1; omega
      have hdiv : (y * q ^ (b - R) + Dlo) / q ^ (b - R) = y := by
        rw [Nat.mul_comm, Nat.mul_add_div (pow_pos hq0 _), Nat.div_eq_of_lt hDlo, Nat.add_zero]
      rw [hbLe, Nat.mul_comm (q ^ (R - L)), ← Nat.div_div_eq_div_mul, hdiv]
    obtain ⟨V, hV⟩ := F.protected_choices_common_outgoing hq
      (fun c : Bool × Bool × CubeVertex a => fixedLSDWord hq0 b (total c.1 c.2.1 c.2.2))
      (b - L) L (y * q ^ (b - R) + Dlo)
      (fun c => W + q ^ ell * m c.2.1 + x c.1 c.2.2)
      (fun c => by rw [fixedLSDWord_length, hbL])
      (fun c => by rw [fixedLSDWord_value, hmodb])
      (by
        rw [hbL]
        have h := (hlow false false ∅).2
        omega)
      (fun c => (hlow c.1 c.2.1 c.2.2).1)
      (by rw [hseg]; exact htop.1)
    exact ⟨V, fun f s I U => (hV (f, s, I) U).1⟩
  · -- the flat comparison
    intro incoming
    have hell' : ell - L + L = ell := by omega
    have hZ : q ^ ell = q ^ (ell - L) * q ^ L := by rw [← pow_add, hell']
    have hZdvd : q ^ ell ∣ q ^ (b - R) := pow_dvd_pow q hell
    have hcong : (y * q ^ (b - R) + Dlo + W) % q ^ ell = (D + W) % q ^ ell := by
      obtain ⟨t, ht⟩ := hZdvd
      have hD1 := Nat.div_add_mod D (q ^ (b - R))
      rw [ht] at hD1 ⊢
      have e1 : y * (q ^ ell * t) + Dlo + W = (Dlo + W) + q ^ ell * (y * t) := by ring
      have e2 : D + W = (Dlo + W) + q ^ ell * (t * (D / (q ^ ell * t))) := by
        rw [hDlodef, ht]; nlinarith [hD1]
      rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    have hcong₀ : (y * q ^ (b - R) + Dlo + W) % q ^ (ell - L) = (D + W) % q ^ (ell - L) := by
      have hdvd : q ^ (ell - L) ∣ q ^ ell := pow_dvd_pow q (by omega)
      rw [← Nat.mod_mod_of_dvd _ hdvd, hcong, Nat.mod_mod_of_dvd _ hdvd]
    have hsegmid : integerSegment (q ^ (ell - L)) (q ^ L) (pow_pos hq0 L)
        (y * q ^ (b - R) + Dlo + W) =
        integerSegment (q ^ (ell - L)) (q ^ L) (pow_pos hq0 L) (D + W) := by
      apply integerSegment_congr
      rw [show q ^ L * q ^ (ell - L) = q ^ ell by rw [← pow_add]; congr 1; omega]
      exact hcong
    apply F.protected_choices_flat_one hq (∅ : CubeVertex a) incoming
      (fun c : Bool × Bool => fun I => fixedLSDWord hq0 b (total c.1 c.2 I)) (fun f s => (f, s))
      (ell - L) L b (y * q ^ (b - R) + Dlo + W) x m (by omega)
      (fun f s I => fixedLSDWord_length _ _ _)
      (fun f s I => by
        rw [fixedLSDWord_value, hmodb, ← pow_add, hell']
        ring)
      (fun f I => by
        rw [hcong₀]
        have := hx f I
        have := hmid.2
        omega)
      (by rw [hsegmid]; exact hmid.1)


/-- Paper, proof of `b:two-slopes`: under the top test, all choices (of all families) whose block
totals are `D + e v q^{b-R} + var` with `var < q^{b-R}` leave a label at one common image with one
common carry ("all highest `L` digits and outgoing carries at each label are independent of the
family, the control and the lower choice"). -/
theorem tsForeign_outgoing (hq : 2 ≤ q) {C : Type*} (b R L : ℕ) (hLR : L ≤ R) (hRb : R ≤ b)
    (D e v : ℕ)
    (htop : TSTopGood F.resetDigits (by omega) R L ((D / q ^ (b - R) + e * v) % q ^ R))
    (var : C → ℕ) (hvar : ∀ c, var c < q ^ (b - R)) (total : C → ℕ)
    (htotal : ∀ c, total c = D + e * v * q ^ (b - R) + var c) :
    (∃ V : ResetFrame.Image (M := M), ∀ c (U : ResetFrame.Image (M := M)),
        F.act U (fixedLSDWord (by omega) b (total c)) = V) ∧
      (∀ c, total c / q ^ b = (D / q ^ (b - R) + e * v) / q ^ R) := by
  have hq0 : 0 < q := by omega
  set y := (D / q ^ (b - R) + e * v) % q ^ R with hydef
  set Dlo := D % q ^ (b - R) with hDlodef
  have hy : y < q ^ R := Nat.mod_lt _ (pow_pos hq0 R)
  have hDlo : Dlo < q ^ (b - R) := Nat.mod_lt _ (pow_pos hq0 _)
  have hsplit (c : C) : total c =
      (D / q ^ (b - R) + e * v) / q ^ R * q ^ b + (y * q ^ (b - R) + Dlo + var c) := by
    rw [htotal, tsTop_split hRb]
    ring
  have hlow (c : C) := tsTop_lower_lt hq0 hLR hRb y Dlo (var c) hy htop.2 hDlo (hvar c)
  have hmodb (c : C) : total c % q ^ b = y * q ^ (b - R) + Dlo + var c := by
    rw [hsplit, Nat.mul_comm _ (q ^ b), Nat.mul_add_mod, Nat.mod_eq_of_lt (hlow c).2]
  have hdivb (c : C) : total c / q ^ b = (D / q ^ (b - R) + e * v) / q ^ R := by
    rw [hsplit, Nat.mul_comm _ (q ^ b), Nat.mul_add_div (pow_pos hq0 b),
      Nat.div_eq_of_lt (hlow c).2, Nat.add_zero]
  refine ⟨?_, hdivb⟩
  have hbL : b - L + L = b := by omega
  have hseg : integerSegment (q ^ (b - L)) (q ^ L) (pow_pos hq0 L) (y * q ^ (b - R) + Dlo) =
      integerSegment (q ^ (R - L)) (q ^ L) (pow_pos hq0 L) y := by
    apply Fin.ext
    change ((y * q ^ (b - R) + Dlo) / q ^ (b - L)) % q ^ L = (y / q ^ (R - L)) % q ^ L
    have hbLe : q ^ (b - L) = q ^ (R - L) * q ^ (b - R) := by
      rw [← pow_add]; congr 1; omega
    have hdiv : (y * q ^ (b - R) + Dlo) / q ^ (b - R) = y := by
      rw [Nat.mul_comm, Nat.mul_add_div (pow_pos hq0 _), Nat.div_eq_of_lt hDlo, Nat.add_zero]
    rw [hbLe, Nat.mul_comm (q ^ (R - L)), ← Nat.div_div_eq_div_mul, hdiv]
  have hbase : y * q ^ (b - R) + Dlo < q ^ (b - L + L) := by
    rw [hbL]
    have h := (tsTop_lower_lt hq0 hLR hRb y Dlo 0 hy htop.2 hDlo (pow_pos hq0 _)).2
    omega
  obtain ⟨V, hV⟩ := F.protected_choices_common_outgoing hq
    (fun c : C => fixedLSDWord hq0 b (total c)) (b - L) L (y * q ^ (b - R) + Dlo) var
    (fun c => by rw [fixedLSDWord_length, hbL])
    (fun c => by rw [fixedLSDWord_value, hmodb])
    hbase
    (fun c => (hlow c).1)
    (by rw [hseg]; exact htop.1)
  exact ⟨V, fun c U => (hV c U).1⟩

end Protected

end GelfondSarnak.ArithmeticTools
