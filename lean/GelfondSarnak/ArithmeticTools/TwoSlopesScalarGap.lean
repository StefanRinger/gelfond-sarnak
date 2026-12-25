import GelfondSarnak.ArithmeticTools.TwoSlopesScalarBridge

/-!
# The scalar carry family

Paper, proof of Lemma `b:two-slopes`, scalar case: "For scalar characters the proof needs only
the carry family. Use no reset tests, retaining the same safety margins […] Use controls
`[0]_2, [j]_2` followed by equal-length residue corrections […] Their scalar phases cancel on
division by the flat comparison. All nonreference contributions cancel by the same margin tests.
At the full vertex the quotient (or its conjugate) is `e(w(j+1)-w(j)-w(1))` with `w(q)=w(1)`.
Choose the active digit `j`; this quotient is different from one."

The two block inputs of the carry family are `ν_s = (v q^{ℓ+len+1} + ⌈(A + q^ℓ k)/c⌉ +
q^ℓ ⌊U_s/c⌋, a+3, …, a+3)` with `A = q^ℓ - c(a+3)a` and control values `U_s ≡ k (mod c)`
(`U_1 = j + q²N_1`, `U_0 = q²N_0`: the controls `[j]_2`, `[0]_2` followed by a residue correction).
The reference label reads `U_s` at position `ℓ` at every vertex except the full one, where the
carry `c·a(a+3)` of the increments adds one. Every foreign label (slope `e ≤ c`, offset `D`) reads
a low part independent of `s` and a high part independent of the vertex as soon as its middle
margin holds; its outgoing carry is independent of `s` as soon as its top test holds. Hence the
outgoing carries agree and the difference of the phases is `±(Δ(U_1) - Δ(U_0))` with
`Δ(U) = W(U+1) - W(U)`, which is `±` the carry increment `w(j+1) - w(j) - w(1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

/-! ### Arithmetic of the block totals -/

theorem ts_mod_div_split {B₁ B₂ x H : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hx : x < B₁) :
    (x + B₁ * H) / (B₁ * B₂) = H / B₂ ∧ (x + B₁ * H) % (B₁ * B₂) = x + B₁ * (H % B₂) := by
  apply div_mod_of_eq (Nat.mul_pos hB₁ hB₂)
  · calc x + B₁ * H = x + B₁ * (B₂ * (H / B₂) + H % B₂) := by rw [Nat.div_add_mod]
      _ = B₁ * B₂ * (H / B₂) + (x + B₁ * (H % B₂)) := by ring
  · have h1 : H % B₂ + 1 ≤ B₂ := Nat.mod_lt _ hB₂
    have h2 := Nat.mul_le_mul_left B₁ h1
    rw [mul_add, mul_one] at h2
    omega

/-- A total `y + q^ℓ(u + q^m z)` with `y < q^ℓ`, `u < q^m` emits the digits of `y`, `u` and
`z mod q^R` in a block of `ℓ + m + R` digits, with outgoing carry `⌊z/q^R⌋`. -/
theorem ts_three_split {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (hw : w 0 = 0) {ell m R b : ℕ}
    (hb : b = ell + m + R) {T y u z : ℕ} (hT : T = y + q ^ ell * (u + q ^ m * z))
    (hy : y < q ^ ell) (hu : u < q ^ m) :
    T / q ^ b = z / q ^ R ∧
      weightedDigitSum q w (T % q ^ b) = weightedDigitSum q w y + weightedDigitSum q w u +
        weightedDigitSum q w (z % q ^ R) := by
  have hq0 : 0 < q := by omega
  have hbpow : q ^ b = q ^ ell * (q ^ m * q ^ R) := by rw [hb, pow_add, pow_add, mul_assoc]
  obtain ⟨h1, h2⟩ := ts_mod_div_split (pow_pos hq0 ell)
    (Nat.mul_pos (pow_pos hq0 m) (pow_pos hq0 R)) (H := u + q ^ m * z) hy
  obtain ⟨h3, h4⟩ := ts_mod_div_split (pow_pos hq0 m) (pow_pos hq0 R) (H := z) hu
  rw [hbpow, hT]
  refine ⟨h1.trans h3, ?_⟩
  rw [h2, h4, weightedDigitSum_add_pow_mul hq w hw ell y _ hy,
    weightedDigitSum_add_pow_mul hq w hw m u _ hu]
  ring

/-- A total `y + q^ℓ H` with `y < q^ℓ` emits the digits of `y` and of `H mod q^M` in a block of
`ℓ + M` digits, with outgoing carry `⌊H/q^M⌋`. -/
theorem ts_two_split {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (hw : w 0 = 0) {ell M b : ℕ}
    (hb : b = ell + M) {T y H : ℕ} (hT : T = y + q ^ ell * H) (hy : y < q ^ ell) :
    T / q ^ b = H / q ^ M ∧
      weightedDigitSum q w (T % q ^ b) = weightedDigitSum q w y +
        weightedDigitSum q w (H % q ^ M) := by
  have hq0 : 0 < q := by omega
  have hbpow : q ^ b = q ^ ell * q ^ M := by rw [hb, pow_add]
  obtain ⟨h1, h2⟩ := ts_mod_div_split (pow_pos hq0 ell) (pow_pos hq0 M) (H := H) hy
  rw [hbpow, hT]
  refine ⟨h1, ?_⟩
  rw [h2, weightedDigitSum_add_pow_mul hq w hw ell y _ hy]

/-- The reference total of a carry-family input at a vertex. -/
theorem ts_scalar_main_total {c a Z Y k h A e₀ M U v r card : ℕ}
    (he₀ : c * e₀ = A + Z * k + h) (hM : c * M + k = U) :
    c * ((v * (Z * Y) + e₀ + Z * M) + card * (a + 3)) + 0 + r =
      (A + h + c * card * (a + 3) + r) + Z * (U + Y * (c * v)) := by
  calc c * ((v * (Z * Y) + e₀ + Z * M) + card * (a + 3)) + 0 + r
      = c * v * Z * Y + c * e₀ + Z * (c * M) + c * card * (a + 3) + r := by ring
    _ = c * v * Z * Y + (A + Z * k + h) + Z * (c * M) + c * card * (a + 3) + r := by rw [he₀]
    _ = (A + h + c * card * (a + 3) + r) + Z * ((c * M + k) + Y * (c * v)) := by ring
    _ = _ := by rw [hM]

/-- The foreign total of a carry-family input at a vertex. -/
theorem ts_scalar_foreign_total {e Z Y e₀ M v D r card inc : ℕ} :
    e * ((v * (Z * Y) + e₀ + Z * M) + card * inc) + D + r =
      ((D + e * e₀) % Z + e * card * inc + r) + Z * (Y * (e * v) + e * M + (D + e * e₀) / Z) := by
  have hn := Nat.div_add_mod (D + e * e₀) Z
  generalize (D + e * e₀) / Z = G at hn ⊢
  generalize (D + e * e₀) % Z = m at hn ⊢
  calc e * ((v * (Z * Y) + e₀ + Z * M) + card * inc) + D + r
      = e * v * Z * Y + (D + e * e₀) + Z * (e * M) + e * card * inc + r := by ring
    _ = e * v * Z * Y + (Z * G + m) + Z * (e * M) + e * card * inc + r := by rw [hn]
    _ = _ := by ring

/-- Paper, proof of `b:two-slopes`, the top test: a summand `t < q^m` below a passing top digit
does not change the outgoing carry. -/
theorem ts_scalar_top_carry {Y QR G e v t : ℕ} (hY : 0 < Y) (hQR : 0 < QR) (ht : t < Y)
    (htop : (G / Y + e * v) % QR + 1 < QR) :
    (Y * (e * v) + t + G) / (Y * QR) = (G / Y + e * v) / QR := by
  have hG := Nat.div_add_mod G Y
  have hGm := Nat.mod_lt G hY
  have h1 : Y * (e * v) + t + G = Y * (G / Y + e * v) + (t + G % Y) := by
    rw [mul_add]
    omega
  have h3 : (t + G % Y) / Y ≤ 1 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hY]
    omega
  rw [← Nat.div_div_eq_div_mul, h1, Nat.mul_add_div hY]
  generalize G / Y + e * v = N at htop ⊢
  generalize (t + G % Y) / Y = δ at h3 ⊢
  have hN := Nat.div_add_mod N QR
  apply (div_mod_of_eq hQR (t := N / QR) (r := N % QR + δ) _ (by omega)).1
  omega

/-- The weight of a control value `j + q²N` grows by `w(j+1) - w(j)` (with `w(q) = w(1)`) when one
is added. -/
theorem ts_weight_increment {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (hw : w 0 = 0) {j : ℕ}
    (hj : j < q) (N : ℕ) :
    weightedDigitSum q w (j + q ^ 2 * N + 1) - weightedDigitSum q w (j + q ^ 2 * N) =
      extendedWeight q w (j + 1) - w j := by
  have hq2 : q < q ^ 2 := by nlinarith
  have e1 : j + q ^ 2 * N + 1 = (j + 1) + q ^ 2 * N := by ring
  rw [e1, weightedDigitSum_add_pow_mul hq w hw 2 (j + 1) N (by omega),
    weightedDigitSum_add_pow_mul hq w hw 2 j N (by omega), weightedDigitSum_of_lt w hw hj]
  rcases Nat.lt_or_ge (j + 1) q with hlt | hge
  · rw [weightedDigitSum_of_lt w hw hlt, extendedWeight_of_lt w hlt]
    ring
  · have hjq : j + 1 = q := by omega
    have h := weightedDigitSum_add_pow_mul hq w hw 1 0 1 (by rw [pow_one]; omega)
    rw [zero_add, pow_one, mul_one, weightedDigitSum_zero,
      weightedDigitSum_of_lt w hw (by omega : 1 < q), zero_add] at h
    rw [hjq, extendedWeight_at_base, h]
    ring

/-- The alternating sum over the cube of a constant plus a contribution at the full vertex. -/
theorem ts_alternating_sum {a : ℕ} (ha : 1 ≤ a) (K Δ : ℝ) :
    ∑ ω : Finset (Fin a), (-1 : ℝ) ^ ω.card * (K + if ω = Finset.univ then Δ else 0) =
      (-1 : ℝ) ^ a * Δ := by
  have hzero : ∑ ω : Finset (Fin a), (-1 : ℝ) ^ ω.card = 0 := by
    have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
    rw [← Finset.powerset_univ]
    have h := congrArg (Int.cast : ℤ → ℝ)
      (Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.univ_nonempty (α := Fin a)))
    push_cast at h
    exact h
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, zero_add,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.card_univ,
    Fintype.card_fin]

/-- A control value `j + q²N` in every residue class modulo `c` prime to `q`, with `N < c`. -/
theorem ts_exists_residue_word {q c : ℕ} (hc : 1 < c) (hqc : Nat.Coprime q c) (j k : ℕ)
    (hk : k < c) : ∃ N, N < c ∧ (j + q ^ 2 * N) % c = k := by
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Nat.Coprime.pow_left 2 hqc) hc
  have hm' : q ^ 2 * m ≡ 1 [MOD c] := by
    unfold Nat.ModEq
    rw [hm.2, Nat.mod_eq_of_lt hc]
  have hj : j + 1 ≤ c * (j + 1) := Nat.le_mul_of_pos_left _ (by omega)
  let t := k + c * (j + 1) - j
  refine ⟨(m * t) % c, Nat.mod_lt _ (by omega), ?_⟩
  have h : j + q ^ 2 * ((m * t) % c) ≡ k [MOD c] := by
    calc j + q ^ 2 * ((m * t) % c) ≡ j + 1 * t [MOD c] := by
          apply Nat.ModEq.add_left j
          calc q ^ 2 * ((m * t) % c) ≡ q ^ 2 * (m * t) [MOD c] :=
                Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
            _ = (q ^ 2 * m) * t := by ring
            _ ≡ 1 * t [MOD c] := Nat.ModEq.mul_right t hm'
      _ = k + c * (j + 1) := by simp only [t]; omega
      _ ≡ k [MOD c] := by
          unfold Nat.ModEq
          rw [Nat.add_mul_mod_self_left]
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt hk]

/-! ### The labels at one vertex -/

theorem ts_slopeTotal_const {a : ℕ} (e x₀ inc d r : ℕ) (x : Fin a → ℕ) (hx : ∀ i, x i = inc)
    (ω : CubeVertex a) : slopeTotal e x₀ x d r ω = e * (x₀ + ω.card * inc) + d + r := by
  unfold slopeTotal
  rw [Finset.sum_congr rfl (fun i _ => hx i), Finset.sum_const, smul_eq_mul]

/-- Paper, proof of `b:two-slopes`, scalar carry family: the reference label at one vertex. -/
theorem ts_scalar_main_vertex {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (hw : w 0 = 0) {a c : ℕ}
    {ell len R b : ℕ} (hb : b = ell + (len + 1) + R)
    {k h A e₀ U v x₀ r : ℕ} (hA : A + c * (a + 3) * a = q ^ ell)
    (he₀ : c * e₀ = A + q ^ ell * k + h) (hh : h < c) (hroom : c + slopeCarryBound a c < q ^ ell)
    (hU : c * (U / c) + k = U) (hUlt : U < q ^ len)
    (hx₀ : x₀ = v * (q ^ ell * q ^ (len + 1)) + e₀ + q ^ ell * (U / c))
    (x : Fin a → ℕ) (hx : ∀ i, x i = a + 3) (hr : r ≤ slopeCarryBound a c)
    (ω : CubeVertex a) :
    slopeTotal c x₀ x 0 r ω / q ^ b = c * v / q ^ R ∧
      weightedDigitSum q w (slopeTotal c x₀ x 0 r ω % q ^ b) =
        weightedDigitSum q w
            (if ω = Finset.univ then h + r else A + h + c * ω.card * (a + 3) + r) +
          weightedDigitSum q w (U + if ω = Finset.univ then 1 else 0) +
          weightedDigitSum q w (c * v % q ^ R) := by
  have hq0 : 0 < q := by omega
  have hid := ts_scalar_main_total (c := c) (a := a) (Z := q ^ ell) (Y := q ^ (len + 1)) (v := v)
    (r := r) (card := ω.card) he₀ hU
  rw [← hx₀] at hid
  rw [ts_slopeTotal_const c x₀ (a + 3) 0 r x hx ω]
  have hlen : q ^ len < q ^ (len + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hC : slopeCarryBound a c = (a + 2) * c := rfl
  by_cases hω : ω = Finset.univ
  · have hcard : ω.card = a := by rw [hω, Finset.card_univ, Fintype.card_fin]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hω), ite_eq_left_of_eq_true _ _ (eq_true hω)]
    have hT : c * (x₀ + ω.card * (a + 3)) + 0 + r =
        (h + r) + q ^ ell * ((U + 1) + q ^ (len + 1) * (c * v)) := by
      rw [hid, hcard, ← hA]
      ring
    exact ts_three_split hq w hw hb hT (by omega) (by omega)
  · have hcard : ω.card + 1 ≤ a := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hω)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hω), ite_eq_right_of_eq_false _ _ (eq_false hω), add_zero]
    have h1 : c * ω.card * (a + 3) + c * (a + 3) ≤ c * (a + 3) * a := by
      have := Nat.mul_le_mul_left (c * (a + 3)) hcard
      nlinarith
    have h2 : c * (a + 3) = (a + 2) * c + c := by ring
    exact ts_three_split hq w hw hb hid (by omega) (by omega)

/-- Paper, proof of `b:two-slopes`, scalar carry family: a foreign label at one vertex. Its low
part does not depend on the control value, its high part not on the vertex, and its outgoing
carry depends on neither. -/
theorem ts_scalar_foreign_vertex {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (hw : w 0 = 0) {a c e : ℕ}
    (hec : e ≤ c) {ell len R b : ℕ} (hb : b = ell + (len + 1) + R)
    {e₀ U v x₀ D r : ℕ} (hUlt : U < q ^ len)
    (hx₀ : x₀ = v * (q ^ ell * q ^ (len + 1)) + e₀ + q ^ ell * (U / c))
    (x : Fin a → ℕ) (hx : ∀ i, x i = a + 3) (hr : r ≤ slopeCarryBound a c)
    (hmargin : (D + e * e₀) % q ^ ell + (c * (a + 3) * a + slopeCarryBound a c) < q ^ ell)
    (htop : ((D + e * e₀) / q ^ ell / q ^ (len + 1) + e * v) % q ^ R + 1 < q ^ R)
    (ω : CubeVertex a) :
    slopeTotal e x₀ x D r ω / q ^ b =
        ((D + e * e₀) / q ^ ell / q ^ (len + 1) + e * v) / q ^ R ∧
      weightedDigitSum q w (slopeTotal e x₀ x D r ω % q ^ b) =
        weightedDigitSum q w ((D + e * e₀) % q ^ ell + e * ω.card * (a + 3) + r) +
          weightedDigitSum q w ((q ^ (len + 1) * (e * v) + e * (U / c) + (D + e * e₀) / q ^ ell) %
            q ^ ((len + 1) + R)) := by
  have hq0 : 0 < q := by omega
  have hid := ts_scalar_foreign_total (e := e) (Z := q ^ ell) (Y := q ^ (len + 1)) (e₀ := e₀)
    (M := U / c) (v := v) (D := D) (r := r) (card := ω.card) (inc := a + 3)
  rw [← hx₀] at hid
  rw [ts_slopeTotal_const e x₀ (a + 3) D r x hx ω]
  have hcard : ω.card ≤ a := by
    have := Finset.card_le_univ ω
    rwa [Fintype.card_fin] at this
  have hz : e * ω.card * (a + 3) ≤ c * (a + 3) * a := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hec hcard) (le_refl (a + 3))
    nlinarith
  have hb' : b = ell + ((len + 1) + R) := by omega
  obtain ⟨hdiv, hweight⟩ := ts_two_split hq w hw hb' hid (by omega)
  refine ⟨?_, hweight⟩
  rw [hdiv, pow_add q (len + 1) R]
  have hlen : q ^ len < q ^ (len + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have ht : e * (U / c) < q ^ (len + 1) := by
    have h1 : e * (U / c) ≤ c * (U / c) := Nat.mul_le_mul_right _ hec
    have h2 : c * (U / c) ≤ U := Nat.mul_div_le U c
    omega
  exact ts_scalar_top_carry (pow_pos hq0 _) (pow_pos hq0 _) ht htop

end GelfondSarnak.ArithmeticTools
