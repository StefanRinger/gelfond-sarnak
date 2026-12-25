import GelfondSarnak.Automata.TwoSlopeCube
import GelfondSarnak.Automata.FramedWordComposition

/-!
# Slope totals and carries for `b:two-slopes`

Paper, Appendix B, proof of Lemma `b:two-slopes`: "the low word at a vertex `I` and a label of
slope `e ∈ {c, d}` and integer offset `D` is read from `e(u₀ + ∑_{i∈I}u_i) + D + r_I mod Q`,
`0 ≤ r_I ≤ C₀`, `C₀ = (a+2)c`. […] It persists in every block of radix `R`."

Slope-`e` counterparts of `carryTotal`, `carryRemainder`, `carryQuotient` (`Carry/States.lean`):

* `slopeTotal e x₀ x d r ω = e(x₀ + ∑_{i∈ω}x_i) + d + r`;
* `slopeQuotient_le`: with inputs below `R`, offset below `R` and incoming carry at
  most `(a+2)e`, the outgoing carry is again at most `(a+2)e`;
* `slopeTotal_join`: low block remainder plus `R` times the upper total with the
  outgoing carry;
* `fixedLSDWord_slopeTotal_join`: the word of the joined input is the low word followed
  by the carry-adjusted upper word.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped BigOperators

/-- The integer presented to the vertex `ω` of a label of slope `e`. -/
def slopeTotal {a : ℕ} (e x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ) (ω : CubeVertex a) : ℕ :=
  e * (x₀ + ∑ i ∈ ω, x i) + d + r

/-- The emitted block of a label of slope `e`. -/
def slopeRemainder {a : ℕ} (R e x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ) (ω : CubeVertex a) : ℕ :=
  slopeTotal e x₀ x d r ω % R

/-- The outgoing carry of a label of slope `e`. -/
def slopeQuotient {a : ℕ} (R e x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ) (ω : CubeVertex a) : ℕ :=
  slopeTotal e x₀ x d r ω / R

/-- The carry bound `C₀ = (a+2)e`. -/
def slopeCarryBound (a e : ℕ) : ℕ := (a + 2) * e

theorem slopeTotal_one {a : ℕ} (x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ) (ω : CubeVertex a) :
    slopeTotal 1 x₀ x d r ω = carryTotal x₀ x d r ω := by
  unfold slopeTotal carryTotal
  ring

theorem slopeRemainder_lt {a R : ℕ} (hR : 0 < R) (e x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ)
    (ω : CubeVertex a) : slopeRemainder R e x₀ x d r ω < R :=
  Nat.mod_lt _ hR

theorem slopeRemainder_add_mul_slopeQuotient {a : ℕ} (R e x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ)
    (ω : CubeVertex a) :
    slopeRemainder R e x₀ x d r ω + R * slopeQuotient R e x₀ x d r ω = slopeTotal e x₀ x d r ω :=
  Nat.mod_add_div _ _

/-- Paper, proof of `b:two-slopes`: "It persists in every block of radix `R`". With inputs and
offset below `R` and incoming carry at most `(a+2)e`, the outgoing carry is at most `(a+2)e`. -/
theorem slopeQuotient_le {a R : ℕ} (hR : 0 < R) {e x₀ : ℕ} {x : Fin a → ℕ} {d r : ℕ}
    (hx₀ : x₀ < R) (hx : ∀ i, x i < R) (hd : d < R) (hr : r ≤ slopeCarryBound a e)
    (ω : CubeVertex a) : slopeQuotient R e x₀ x d r ω ≤ slopeCarryBound a e := by
  have hsum : (∑ i, x i) + a ≤ a * R := by
    have hh : (∑ i : Fin a, (x i + 1)) ≤ ∑ _i : Fin a, R :=
      Finset.sum_le_sum fun i _ => Nat.succ_le_of_lt (hx i)
    simpa [Finset.sum_add_distrib] using hh
  have hsub : (∑ i ∈ ω, x i) ≤ ∑ i, x i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ω) (by intros; exact Nat.zero_le _)
  have hin : x₀ + ∑ i ∈ ω, x i + (a + 1) ≤ (a + 1) * R := by nlinarith
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hR).2
  unfold slopeTotal
  unfold slopeCarryBound at hr ⊢
  have h1 : e * (x₀ + ∑ i ∈ ω, x i) + e * (a + 1) ≤ e * ((a + 1) * R) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left e hin
  nlinarith

/-- The finite carry type of a label of slope `e`. -/
abbrev SlopeCarry (a e : ℕ) := Fin (slopeCarryBound a e + 1)

/-- The outgoing carry as an element of the finite carry type. -/
def slopeStep {a R : ℕ} (hR : 0 < R) (e : ℕ) (u : CarryInput a R) (d : Fin R)
    (r : SlopeCarry a e) (ω : CubeVertex a) : SlopeCarry a e :=
  ⟨slopeQuotient R e u.1.val (fun i => (u.2 i).val) d.val r.val ω,
    Nat.lt_succ_of_le (slopeQuotient_le hR u.1.isLt (fun i => (u.2 i).isLt) d.isLt
      (Nat.le_of_lt_succ r.isLt) ω)⟩

@[simp] theorem slopeStep_val {a R : ℕ} (hR : 0 < R) (e : ℕ) (u : CarryInput a R) (d : Fin R)
    (r : SlopeCarry a e) (ω : CubeVertex a) :
    (slopeStep hR e u d r ω).val = slopeQuotient R e u.1.val (fun i => (u.2 i).val) d.val r.val ω :=
  rfl

/-- Paper, proof of `b:two-slopes`: the joined input of a low block (radix `R`) and an upper
block presents the low remainder plus `R` times the upper total with the outgoing carry. -/
theorem slopeTotal_join {a R T : ℕ} (hR : 0 < R) (e : ℕ) (u : CarryInput a R)
    (v : CarryInput a T) (d : Fin R) (D : Fin T) (r : ℕ) (ω : CubeVertex a) :
    slopeTotal e (joinCarryInput hR u v).1.val (fun i => ((joinCarryInput hR u v).2 i).val)
      ((finLowHighEquiv R T hR).symm (d, D)).val r ω =
      slopeRemainder R e u.1.val (fun i => (u.2 i).val) d.val r ω +
        R * slopeTotal e v.1.val (fun i => (v.2 i).val) D.val
          (slopeQuotient R e u.1.val (fun i => (u.2 i).val) d.val r ω) ω := by
  have hlow := slopeRemainder_add_mul_slopeQuotient R e u.1.val (fun i => (u.2 i).val) d.val r ω
  change slopeTotal e (u.1.val + R * v.1.val) (fun i => (u.2 i).val + R * (v.2 i).val)
    (d.val + R * D.val) r ω = _
  simp only [slopeTotal, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  nlinarith

/-- Paper, proof of `b:two-slopes`: the word of the joined input is the low block word followed
by the carry-adjusted upper word, for every slope. -/
theorem fixedLSDWord_slopeTotal_join {q a : ℕ} (hq : 2 ≤ q) (l k e : ℕ)
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) (d : Fin (q ^ l)) (D : Fin (q ^ k))
    (r : ℕ) (ω : CubeVertex a) :
    fixedLSDWord (q := q) (by omega) (l + k)
      (slopeTotal e (joinCarryInput (pow_pos (by omega : 0 < q) l) u v).1.val
        (fun i => ((joinCarryInput (pow_pos (by omega : 0 < q) l) u v).2 i).val)
        ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (d, D)).val r ω) =
      fixedLSDWord (q := q) (by omega) l
          (slopeRemainder (q ^ l) e u.1.val (fun i => (u.2 i).val) d.val r ω) ++
        fixedLSDWord (q := q) (by omega) k
          (slopeTotal e v.1.val (fun i => (v.2 i).val) D.val
            (slopeQuotient (q ^ l) e u.1.val (fun i => (u.2 i).val) d.val r ω) ω) := by
  rw [slopeTotal_join (pow_pos (by omega : 0 < q) l)]
  exact fixedLSDWord_add_mul hq l k _ _
    (slopeRemainder_lt (pow_pos (by omega : 0 < q) l) e _ _ _ _ ω)

end GelfondSarnak.Automata
