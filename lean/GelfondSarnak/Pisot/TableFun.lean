import GelfondSarnak.Pisot.Represent
import GelfondSarnak.Pisot.QuotientLift
import GelfondSarnak.Pisot.ResetBox
import GelfondSarnak.Pisot.GridCount

/-!
# The table function on the joint torus (Appendix E, "We detail the approximation of `V(n)`")

On the scaled torus point `y = p_h(x/D₀)` of a trial level `h`, the marker box is the test
`dZ(D₀y_k − P_k) < ε` (`boxTest`); on the box the lattice vector is `c = round(D₀y − P)`
(`boxVec`), the remainder is the affine chart `r = −β^{J₀}(phys(D₀y − c) + t)` (`chartRem`)
and the class is `Ξ(β^{J₀}(t − ∑ c_kβ^k))` (Lemma `c:quotient-lift`). The value of the orbit
table is then the local value `localVal` of `orbitTable_local`, a function of `r` and the class
only. This file collects the chart algebra: the remainder is `v − β^{J₀}phys(σ)` for the box
offset `σ` (`chartRem_eq`), it moves by at most `β^{J₀}D₀ρ∑β^k` under a shift by `ρ` modulo `1`
and the class does not move (`chart_shift`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The box test at the scaled point `y`: `dZ(D y_k − P_k) < ε` for every `k`. -/
def boxTest (D : ℕ) (P : Fin (dimP β) → ℝ) (ε : ℝ) (y : Fin (dimP β) → ℝ) : Prop :=
  ∀ k, dZ ((D : ℝ) * y k - P k) < ε

/-- The lattice vector of the box: `c = round(D y − P)`. -/
def boxVec (D : ℕ) (P : Fin (dimP β) → ℝ) (y : Fin (dimP β) → ℝ) : Fin (dimP β) → ℤ :=
  fun k => round ((D : ℝ) * y k - P k)

variable (β) in
/-- The chart remainder `r = −β^{J₀}(phys(D y − c) + t)`. -/
def chartRem (D : ℕ) (P : Fin (dimP β) → ℝ) (J₀ : ℕ) (t : ℝ) (y : Fin (dimP β) → ℝ) : ℝ :=
  -(β ^ J₀ * (phys β (fun k => (D : ℝ) * y k - boxVec D P y k) + t))

theorem phys_sub_fun (l m : Fin (dimP β) → ℝ) :
    phys β (fun k => l k - m k) = phys β l - phys β m := by
  unfold phys; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring

/-- On the box around `P = p(t + vβ^{−J₀})` the remainder is `v − β^{J₀} phys(σ)` with the
offset `σ = D y − P − c`. -/
theorem chartRem_eq (D : ℕ) {t v : ℝ} (J₀ : ℕ) (y : Fin (dimP β) → ℝ) :
    chartRem β D (physPoint β (-(t + v / β ^ J₀))) J₀ t y =
      v * (β ^ J₀ / β ^ J₀) - β ^ J₀ * phys β (fun k => (D : ℝ) * y k -
        physPoint β (-(t + v / β ^ J₀)) k - boxVec D (physPoint β (-(t + v / β ^ J₀))) y k) := by
  unfold chartRem
  set P := physPoint β (-(t + v / β ^ J₀))
  have e : (fun k => (D : ℝ) * y k - (boxVec D P y k : ℝ)) =
      fun k => ((D : ℝ) * y k - P k - boxVec D P y k) + P k := by
    funext k; ring
  rw [e]
  have hadd : phys β (fun k => ((D : ℝ) * y k - P k - boxVec D P y k) + P k) =
      phys β (fun k => (D : ℝ) * y k - P k - boxVec D P y k) + phys β P := by
    unfold phys; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hadd, phys_physPoint]
  ring

theorem abs_chartRem_sub_le (hβ : 1 < β) (D : ℕ) {t v ε : ℝ} (J₀ : ℕ) {y : Fin (dimP β) → ℝ}
    (hy : boxTest D (physPoint β (-(t + v / β ^ J₀))) ε y) :
    |chartRem β D (physPoint β (-(t + v / β ^ J₀))) J₀ t y - v| ≤
      β ^ J₀ * (ε * ∑ k : Fin (dimP β), β ^ (k : ℕ)) := by
  have hβ0 : 0 < β := by linarith
  have hpow : β ^ J₀ / β ^ J₀ = 1 := div_self (pow_pos hβ0 _).ne'
  rw [chartRem_eq, hpow, mul_one, sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_pos (pow_pos hβ0 _)]
  refine mul_le_mul_of_nonneg_left (abs_phys_le hβ0 fun k => (hy k).le) (pow_pos hβ0 _).le

/-- Shifting a point of the box by `δ + e` (`e` integral) inside the box shifts the lattice
vector by `D e`. -/
theorem boxVec_shift {D : ℕ} {P : Fin (dimP β) → ℝ} {ε ρ : ℝ} (hε : ε ≤ 1 / 4)
    (hρ : (D : ℝ) * ρ ≤ 1 / 4) {y y' : Fin (dimP β) → ℝ} (hy : boxTest D P ε y)
    (hy' : boxTest D P ε y') (hnear : ∀ k, dZ (y' k - y k) < ρ) (k : Fin (dimP β)) :
    boxVec D P y' k = boxVec D P y k + (D : ℤ) * round (y' k - y k) := by
  have h1 := hy k
  have h2 := hy' k
  have h3 := hnear k
  unfold dZ at h1 h2 h3
  unfold boxVec
  set e := round (y' k - y k)
  set c := round ((D : ℝ) * y k - P k)
  set c' := round ((D : ℝ) * y' k - P k)
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hδ : |(D : ℝ) * (y' k - y k - e)| ≤ D * ρ := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h3.le hD
  have hkey : ((c' - c - (D : ℤ) * e : ℤ) : ℝ) =
      ((D : ℝ) * (y' k - y k - e)) - ((D : ℝ) * y' k - P k - c') + ((D : ℝ) * y k - P k - c) := by
    push_cast; ring
  have habs : |((c' - c - (D : ℤ) * e : ℤ) : ℝ)| < 1 := by
    rw [hkey]
    have := abs_add_le ((D : ℝ) * (y' k - y k - e) - ((D : ℝ) * y' k - P k - c'))
      ((D : ℝ) * y k - P k - c)
    have := abs_sub ((D : ℝ) * (y' k - y k - e)) ((D : ℝ) * y' k - P k - c')
    linarith
  have : |c' - c - (D : ℤ) * e| < 1 := by exact_mod_cast habs
  have := Int.abs_lt_one_iff.mp this
  linarith

/-- The remainder moves by `−β^{J₀} phys(Dδ)` under the shift. -/
theorem chartRem_shift {D : ℕ} {P : Fin (dimP β) → ℝ} {ε ρ : ℝ} (hε : ε ≤ 1 / 4)
    (hρ : (D : ℝ) * ρ ≤ 1 / 4) (J₀ : ℕ) (t : ℝ) {y y' : Fin (dimP β) → ℝ}
    (hy : boxTest D P ε y) (hy' : boxTest D P ε y') (hnear : ∀ k, dZ (y' k - y k) < ρ) :
    chartRem β D P J₀ t y' = chartRem β D P J₀ t y -
      β ^ J₀ * phys β (fun k => (D : ℝ) * (y' k - y k - round (y' k - y k))) := by
  unfold chartRem
  have e : (fun k => (D : ℝ) * y' k - (boxVec D P y' k : ℝ)) =
      fun k => ((D : ℝ) * y k - (boxVec D P y k : ℝ)) +
        (D : ℝ) * (y' k - y k - round (y' k - y k)) := by
    funext k
    rw [boxVec_shift hε hρ hy hy' hnear k]
    push_cast; ring
  rw [e]
  have hadd : phys β (fun k => ((D : ℝ) * y k - (boxVec D P y k : ℝ)) +
      (D : ℝ) * (y' k - y k - round (y' k - y k))) = phys β (fun k => (D : ℝ) * y k -
        (boxVec D P y k : ℝ)) + phys β (fun k => (D : ℝ) * (y' k - y k - round (y' k - y k))) := by
    unfold phys; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hadd]; ring

theorem abs_chartRem_shift_le (hβ : 1 < β) {D : ℕ} {P : Fin (dimP β) → ℝ} {ε ρ : ℝ}
    (hε : ε ≤ 1 / 4) (hρ : (D : ℝ) * ρ ≤ 1 / 4) (J₀ : ℕ) (t : ℝ) {y y' : Fin (dimP β) → ℝ}
    (hy : boxTest D P ε y) (hy' : boxTest D P ε y') (hnear : ∀ k, dZ (y' k - y k) < ρ) :
    |chartRem β D P J₀ t y' - chartRem β D P J₀ t y| ≤
      β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)) := by
  have hβ0 : 0 < β := by linarith
  rw [chartRem_shift hε hρ J₀ t hy hy' hnear, sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_pos (pow_pos hβ0 _)]
  refine mul_le_mul_of_nonneg_left (abs_phys_le hβ0 fun k => ?_) (pow_pos hβ0 _).le
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hnear k).le (Nat.cast_nonneg D)

section Frame

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The class `Ξ(β^{J₀}(t − ∑ c_kβ^k))` of a lattice vector. -/
def chartXi (Fr : PisotFrame (lowFirst M) β) (J₀ : ℕ) (t : ℝ) (c : Fin (dimP β) → ℤ) : Fr.FQ :=
  Fr.xi (Nat.succ_pos _) (β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)))

/-- The class does not see shifts of the lattice vector by `D₀ ℤ^d`. -/
theorem chartXi_shift (hW : WeakFiniteness) (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β)
    (J₀ : ℕ) {t : ℝ} (ht : t ∈ ZInv β) (c e : Fin (dimP β) → ℤ) :
    chartXi Fr J₀ t (fun k => c k + (Fr.D0 (Nat.succ_pos _) : ℤ) * e k) = chartXi Fr J₀ t c := by
  unfold chartXi
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hβZ : β ∈ ZInv β := mem_zinv_self hP.1 hβ0
  have hY : β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∈ ZInv β := by
    refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβZ _) (Subalgebra.sub_mem _ ht ?_)
    exact adjoin_le_zinv hP (intSum_mem_adjoin c (fun k => (k : ℕ)))
  have hz := intSum_mem_adjoin (β := β) (fun k => -e k) (fun k => (k : ℕ) + J₀)
  have := Fr.xi_add_order hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) hY hz
  rw [← this]
  congr 1
  set D := Fr.D0 (Nat.succ_pos ⌊β⌋₊)
  have h1 : ∑ k, (((c k + (D : ℤ) * e k : ℤ)) : ℝ) * β ^ (k : ℕ) =
      ∑ k, (c k : ℝ) * β ^ (k : ℕ) + (D : ℝ) * ∑ k, (e k : ℝ) * β ^ (k : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have h2 : ∑ k, ((-e k : ℤ) : ℝ) * β ^ ((k : ℕ) + J₀) =
      -(β ^ J₀ * ∑ k, (e k : ℝ) * β ^ (k : ℕ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; rw [pow_add]; ring
  rw [h1, h2]
  ring

omit [Fact (IsIntegral ℤ β)] in
theorem xi_mul_pow (hW : WeakFiniteness) (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β)
    {x : ℝ} (hx : x ∈ ZInv β) (K : ℕ) :
    Fr.xi (Nat.succ_pos _) (β ^ K * x) =
      (Fr.A0 (Nat.succ_pos _) ^ K)⁻¹ * Fr.xi (Nat.succ_pos _) x * Fr.A0 (Nat.succ_pos _) ^ K := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hβZ : β ∈ ZInv β := mem_zinv_self hP.1 hβ0
  induction K with
  | zero => simp
  | succ K ih =>
    have hmem : β ^ K * x ∈ ZInv β := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβZ _) hx
    rw [pow_succ, mul_comm (β ^ K) β, mul_assoc,
      Fr.xi_mul_beta hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) hmem, ih]
    group

omit [Fact (IsIntegral ℤ β)] in
theorem norm_orbitVal_le (Fr : PisotFrame (lowFirst M) β) (U : Finset (S → S))
    {T : (S → S) → ℂ} {B : ℝ} (hT : ∀ x, ‖T x‖ ≤ B) (c : Fr.FQ) (y : Fr.V0) :
    ‖Fr.orbitVal U T c y‖ ≤ B := by
  classical
  unfold PisotFrame.orbitVal
  have hpos : (0 : ℝ) < (Fintype.card Fr.frameK : ℕ) := by exact_mod_cast Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hpos]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fr.frameK, ‖T (Fr.frameMap U ((k : Equiv.Perm Fr.V0)
        (((Quotient.out c : Fr.frameGroup) : Equiv.Perm Fr.V0) y)))‖
      ≤ ∑ _k : Fr.frameK, B := Finset.sum_le_sum fun k _ => hT _
    _ = (Fintype.card Fr.frameK : ℕ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fact (IsIntegral ℤ β)] in
theorem run_z_mem_local (Fr : PisotFrame (lowFirst M) β) (w : List (Dig β)) :
    (lowFirst M).run (w ++ Fr.z) id ∈ Fr.V0 := by
  rw [(lowFirst M).run_append]; exact Fr.run_z_mem _

/-- The local value of `orbitTable_local`: the orbit value at `U` of `A₀^{T+1−(m−K)} ξ` at the
state of the low part, with all words below `m` read from the remainder `r`. -/
def localVal (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ)
    (L : ℕ) (U : Finset (S → S)) (Th K m : ℕ) (r : ℝ) (ξ : Fr.FQ) : ℂ :=
  Fr.orbitVal U (tab fun j => toLetters β ((List.range L).map fun i =>
      dg β (r + I j / β ^ m) (m - L + i)))
    (Fr.A0 (Nat.succ_pos _) ^ (Th + 1 - (m - K)) * ξ)
    ⟨(lowFirst M).run (toLetters β ((List.range (m - K - Fr.z.length - L)).map fun i =>
        dg β r (m - 1 - (L + i))) ++ Fr.z) id, run_z_mem_local Fr _⟩

omit [Fact (IsIntegral ℤ β)] in
theorem norm_localVal_le (Fr : PisotFrame (lowFirst M) β) {H : ℕ} {tab : TermTable β S H}
    {B : ℝ} (hB : ∀ lw T, ‖tab lw T‖ ≤ B) (I : Fin H → ℕ) (L : ℕ) (U : Finset (S → S))
    (Th K m : ℕ) (r : ℝ) (ξ : Fr.FQ) : ‖localVal Fr tab I L U Th K m r ξ‖ ≤ B :=
  norm_orbitVal_le Fr U (fun x => hB _ x) _ _

omit [Fact (IsIntegral ℤ β)] in
/-- The local value only sees the first `m` digits of `r` and of its shifts. -/
theorem localVal_congr (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H)
    (I : Fin H → ℕ) {L : ℕ} (U : Finset (S → S)) (Th K : ℕ) {m : ℕ} (hLm : L ≤ m) {r r' : ℝ}
    (ξ : Fr.FQ) (h0 : ∀ l < m, dg β r' l = dg β r l)
    (hI : ∀ j, ∀ l < m, dg β (r' + I j / β ^ m) l = dg β (r + I j / β ^ m) l) :
    localVal Fr tab I L U Th K m r' ξ = localVal Fr tab I L U Th K m r ξ := by
  unfold localVal
  have e1 : (fun j => toLetters β ((List.range L).map fun i =>
      dg β (r' + I j / β ^ m) (m - L + i))) = fun j => toLetters β ((List.range L).map fun i =>
      dg β (r + I j / β ^ m) (m - L + i)) := by
    funext j
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact hI j _ (by omega)
  have e2 : (List.range (m - K - Fr.z.length - L)).map (fun i => dg β r' (m - 1 - (L + i))) =
      (List.range (m - K - Fr.z.length - L)).map (fun i => dg β r (m - 1 - (L + i))) := by
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact h0 _ (by omega)
  simp only [e1, e2]

/-- `orbitTable_local` in terms of the local value. -/
theorem orbitTable_eq_localVal (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) {H : ℕ}
    (tab : TermTable β S H) (I : Fin H → ℕ) (L u : ℕ)
    {K m R : ℕ} (hLm : L + K + Fr.z.length ≤ m) (hmR : m ≤ R)
    (hRtop : R + Fr.z.length ≤ max L (topPlace β (u : ℝ)) + Fintype.card (S → S))
    (hdig : ∀ j (hj : j < (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).length),
      dg β (rh β u m) j = (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).get ⟨j, hj⟩)
    (hz₂ : toLetters β (digitsLF β (u : ℝ) R Fr.z.length) = Fr.z)
    (hinc : ∀ j, rh β ((u + I j : ℕ) : ℝ) m = rh β u m + I j / β ^ m) :
    orbitTable Fr tab I L u = localVal Fr tab I L ((lowFirst M).image Fr.V0
      (toLetters β (digitsLF β (u : ℝ) (R + Fr.z.length)
        (termHeight β S u L + 1 - (R + Fr.z.length))))) (termHeight β S u L) K m (rh β u m)
      (Fr.xi (Nat.succ_pos _) (β ^ K * Yh β u m)) :=
  orbitTable_local hP Fr tab I L u hLm hmR hRtop hdig hz₂ hinc

/-- Paper, Appendix E ("We detail the approximation of `V(n)`") with Lemma `c:quotient-lift`:
if the scaled point `y = p_h(u/D₀)` passes the reset box at the trial level `h`, the orbit table
is the local value at `m = h − J₀` of the chart remainder and of the chart class of `y`. -/
theorem orbitTable_eq_chart (hW : WeakFiniteness) (hP : IsPisot β)
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ) (L u : ℕ)
    {K J₀ : ℕ} {t v ε : ℝ} (htZ : t ∈ ZInv β)
    (hrb : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v ∧
      ∀ j (hj : j < (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).length),
        dg β (rh β x (h - J₀)) j = (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).get ⟨j, hj⟩)
    {h R : ℕ} (hJh : J₀ ≤ h) (hLm : L + K + Fr.z.length ≤ h - J₀) (hmR : h - J₀ ≤ R)
    (hRtop : R + Fr.z.length ≤ max L (topPlace β (u : ℝ)) + Fintype.card (S → S))
    (hz₂ : toLetters β (digitsLF β (u : ℝ) R Fr.z.length) = Fr.z)
    (hIc : ∀ j, ∀ c ∈ caps β, 2 * v + I j / β ^ (h - J₀) ≤ c)
    (hbox : boxTest (Fr.D0 (Nat.succ_pos _)) (physPoint β (-(t + v / β ^ J₀))) ε
      (physPoint β (-((u : ℝ) / ((Fr.D0 (Nat.succ_pos _) : ℝ) * β ^ h))))) :
    orbitTable Fr tab I L u = localVal Fr tab I L ((lowFirst M).image Fr.V0
      (toLetters β (digitsLF β (u : ℝ) (R + Fr.z.length)
        (termHeight β S u L + 1 - (R + Fr.z.length))))) (termHeight β S u L) K (h - J₀)
      (chartRem β (Fr.D0 (Nat.succ_pos _)) (physPoint β (-(t + v / β ^ J₀))) J₀ t
        (physPoint β (-((u : ℝ) / ((Fr.D0 (Nat.succ_pos _) : ℝ) * β ^ h)))))
      ((Fr.A0 (Nat.succ_pos _) ^ K)⁻¹ * chartXi Fr J₀ t (boxVec (Fr.D0 (Nat.succ_pos _))
        (physPoint β (-(t + v / β ^ J₀)))
        (physPoint β (-((u : ℝ) / ((Fr.D0 (Nat.succ_pos _) : ℝ) * β ^ h))))) *
        Fr.A0 (Nat.succ_pos _) ^ K) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  set D := Fr.D0 (Nat.succ_pos ⌊β⌋₊) with hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Fr.D0_pos (Nat.succ_pos _)
  set P := physPoint β (-(t + v / β ^ J₀)) with hP'
  set y := physPoint β (-((u : ℝ) / ((D : ℝ) * β ^ h))) with hy
  set c := boxVec D P y with hc
  have hDy : ∀ k, (D : ℝ) * y k = physPoint β (-((u : ℝ) / β ^ h)) k := by
    intro k
    simp only [hy, physPoint]
    field_simp
  -- the box in the unscaled form
  have hboxc : ∀ k, |physPoint β (-((u : ℝ) / β ^ h)) k - P k - c k| < ε := by
    intro k
    rw [← hDy]
    exact hbox k
  obtain ⟨hY, hlo, hhi, hdig⟩ := hrb u hu h hJh c hboxc
  -- the quotient lift with `R = h` and `m = 0`
  have hmk : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v := fun x hx h hJh c hc =>
    ⟨(hrb x hx h hJh c hc).1, (hrb x hx h hJh c hc).2.1, (hrb x hx h hJh c hc).2.2.1⟩
  have hql := Fr.quotientLift hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) hmk hu hJh le_rfl 0 c
    (by
      intro k
      have e : ((D : ℝ) • Amul^[h - h] (y + fun k => (((0 : Fin (dimP β) → ℤ) k : ℤ) : ℝ))) k =
          (D : ℝ) * y k := by simp
      rw [e]
      exact hbox k)
  obtain ⟨hxi, hr, -, -⟩ := hql
  have hrc : rh β u (h - J₀) = chartRem β D P J₀ t y := by
    rw [hr]
    unfold chartRem
    have e : ((D : ℝ) • Amul^[h - h] (y + fun k => (((0 : Fin (dimP β) → ℤ) k : ℤ) : ℝ)) -
        fun k => (c k : ℝ)) = fun k => (D : ℝ) * y k - (boxVec D P y k : ℝ) := by
      funext k; simp [hc]
    rw [e]
  -- increments
  have hinc : ∀ j, rh β ((u + I j : ℕ) : ℝ) (h - J₀) = rh β u (h - J₀) + I j / β ^ (h - J₀) := by
    intro j
    have := rh_add hβ hu (Nat.cast_nonneg (I j)) (h - J₀) (by
      have hcap : capAfter β 1 (highDigits β u (h - J₀)) ∈ caps β :=
        ⟨_, legal_highDigits hβ hu _, rfl⟩
      have := hIc j _ hcap
      linarith)
    rw [← this]; push_cast; rfl
  rw [orbitTable_eq_localVal hP Fr tab I L u hLm hmR hRtop hdig hz₂ hinc, hrc]
  congr 1
  rw [xi_mul_pow hW hP Fr (adjoin_le_zinv hP (Yh_mem u _)) K, hxi]
  rfl

open Classical in
/-- The table function on the joint torus of the trial levels `lev`: the local value at the
first trial whose box is passed, `0` if there is none. -/
def tableFun (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ)
    (L D : ℕ) (P : Fin (dimP β) → ℝ) (ε : ℝ) (J₀ : ℕ) (t : ℝ) (K : ℕ) {T : ℕ}
    (lev : Fin T → ℕ) (U : Finset (S → S)) (Th : ℕ) (Y : Fin T × Fin (dimP β) → ℝ) : ℂ :=
  if h : ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).Nonempty then
    localVal Fr tab I L U Th K (lev (((Finset.univ : Finset (Fin T)).filter
        fun i => boxTest D P ε (fun k => Y (i, k))).min' h) - J₀)
      (chartRem β D P J₀ t (fun k => Y ((((Finset.univ : Finset (Fin T)).filter
        fun i => boxTest D P ε (fun k => Y (i, k))).min' h), k)))
      ((Fr.A0 (Nat.succ_pos _) ^ K)⁻¹ * chartXi Fr J₀ t (boxVec D P (fun k =>
        Y ((((Finset.univ : Finset (Fin T)).filter
          fun i => boxTest D P ε (fun k => Y (i, k))).min' h), k))) * Fr.A0 (Nat.succ_pos _) ^ K)
  else 0

theorem norm_tableFun_le (Fr : PisotFrame (lowFirst M) β) {H : ℕ} {tab : TermTable β S H}
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ lw T, ‖tab lw T‖ ≤ B) (I : Fin H → ℕ) (L D : ℕ)
    (P : Fin (dimP β) → ℝ) (ε : ℝ) (J₀ : ℕ) (t : ℝ) (K : ℕ) {T : ℕ} (lev : Fin T → ℕ)
    (U : Finset (S → S)) (Th : ℕ) (Y : Fin T × Fin (dimP β) → ℝ) :
    ‖tableFun Fr tab I L D P ε J₀ t K lev U Th Y‖ ≤ B := by
  unfold tableFun
  split_ifs
  · exact norm_localVal_le Fr hB _ _ _ _ _ _ _ _
  · simpa using hB0

/-- At the first passed trial the table function is the local value there. -/
theorem tableFun_eq (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H)
    (I : Fin H → ℕ) (L D : ℕ) (P : Fin (dimP β) → ℝ) (ε : ℝ) (J₀ : ℕ) (t : ℝ) (K : ℕ) {T : ℕ}
    (lev : Fin T → ℕ) (U : Finset (S → S)) (Th : ℕ) (Y : Fin T × Fin (dimP β) → ℝ) (i : Fin T)
    (hi : boxTest D P ε (fun k => Y (i, k)))
    (hfirst : ∀ i' < i, ¬ boxTest D P ε (fun k => Y (i', k))) :
    tableFun Fr tab I L D P ε J₀ t K lev U Th Y =
      localVal Fr tab I L U Th K (lev i - J₀) (chartRem β D P J₀ t (fun k => Y (i, k)))
        ((Fr.A0 (Nat.succ_pos _) ^ K)⁻¹ * chartXi Fr J₀ t (boxVec D P (fun k => Y (i, k))) *
          Fr.A0 (Nat.succ_pos _) ^ K) := by
  classical
  have hne : ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hmemi : i ∈ (Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  have hmin : ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).min' hne = i := by
    refine le_antisymm (Finset.min'_le _ _ hmemi) ?_
    by_contra hlt
    push_neg at hlt
    have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    exact hfirst _ hlt hm.2
  unfold tableFun
  rw [dif_pos hne]
  simp only [hmin]

/-- Greedy digits are stable on a neighbourhood that keeps away from the cuts. -/
theorem digits_stable {J : ℕ} {C : Finset ℝ}
    (hC : ∀ s s' : ℝ, 0 ≤ s → s < 1 → 0 ≤ s' → s' < 1 → (∀ q ∈ C, q ∉ Set.uIcc s s') →
      ∀ k < J, dg β s' k = dg β s k)
    {r δ : ℝ} (hr0 : δ ≤ r) (hr1 : r + δ < 1) (hcut : ∀ q ∈ C, δ < |q - r|) {r' : ℝ}
    (hr' : |r' - r| ≤ δ) : ∀ k < J, dg β r' k = dg β r k := by
  rw [abs_le] at hr'
  refine hC r r' (by linarith) (by linarith) (by linarith) (by linarith) fun q hq hqm => ?_
  have := hcut q hq
  rw [Set.mem_uIcc] at hqm
  rw [lt_abs] at this
  rcases hqm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases this with h | h <;> linarith
  · rcases this with h | h <;> linarith

/-- Paper, Appendix E, Lemma `d:low-boundary` (local constancy): if every coordinate of `Y`
is at distance `≥ D₀ρ` from the box boundaries and the digits of the chart remainder (and of its
shifts) are stable at distance `β^{J₀}D₀ρ∑β^k` for every passed trial, then the table function is
constant on the `ρ`-neighbourhood of `Y` modulo `1`. -/
theorem tableFun_locally_const (hW : WeakFiniteness) (hP : IsPisot β)
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ) (L : ℕ)
    (P : Fin (dimP β) → ℝ) {ε : ℝ} (hε : ε ≤ 1 / 4) (J₀ : ℕ) {t : ℝ} (htZ : t ∈ ZInv β) (K : ℕ)
    {T : ℕ} (lev : Fin T → ℕ) (hLm : ∀ i, L ≤ lev i - J₀) (U : Finset (S → S)) (Th : ℕ)
    {ρ : ℝ} (hρD : (Fr.D0 (Nat.succ_pos _) : ℝ) * ρ ≤ 1 / 4)
    {Y : Fin T × Fin (dimP β) → ℝ}
    (hmargin : ∀ i k, (Fr.D0 (Nat.succ_pos _) : ℝ) * ρ ≤
      |dZ ((Fr.D0 (Nat.succ_pos _) : ℝ) * Y (i, k) - P k) - ε|)
    (hstab : ∀ i, boxTest (Fr.D0 (Nat.succ_pos _)) P ε (fun k => Y (i, k)) → ∀ r' : ℝ,
      |r' - chartRem β (Fr.D0 (Nat.succ_pos _)) P J₀ t (fun k => Y (i, k))| ≤
        β ^ J₀ * ((Fr.D0 (Nat.succ_pos _) : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)) →
      (∀ l < lev i - J₀, dg β r' l =
        dg β (chartRem β (Fr.D0 (Nat.succ_pos _)) P J₀ t (fun k => Y (i, k))) l) ∧
      ∀ j, ∀ l < lev i - J₀, dg β (r' + I j / β ^ (lev i - J₀)) l =
        dg β (chartRem β (Fr.D0 (Nat.succ_pos _)) P J₀ t (fun k => Y (i, k)) +
          I j / β ^ (lev i - J₀)) l)
    {Y' : Fin T × Fin (dimP β) → ℝ} (hnear : ∀ x, dZ (Y' x - Y x) < ρ) :
    tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _)) P ε J₀ t K lev U Th Y' =
      tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _)) P ε J₀ t K lev U Th Y := by
  classical
  have hβ : 1 < β := hP.2.1
  set D := Fr.D0 (Nat.succ_pos ⌊β⌋₊) with hD
  -- the same trials pass
  have hsame : ∀ i, boxTest D P ε (fun k => Y' (i, k)) ↔ boxTest D P ε (fun k => Y (i, k)) := by
    intro i
    have hk : ∀ k, (dZ ((D : ℝ) * Y' (i, k) - P k) < ε ↔ dZ ((D : ℝ) * Y (i, k) - P k) < ε) := by
      intro k
      have h1 := abs_dZ_sub_dZ_le ((D : ℝ) * Y' (i, k) - P k) ((D : ℝ) * Y (i, k) - P k)
      rw [show (D : ℝ) * Y' (i, k) - P k - ((D : ℝ) * Y (i, k) - P k) =
        (D : ℝ) * (Y' (i, k) - Y (i, k)) by ring] at h1
      have h2 := dZ_natMul_le D (Y' (i, k) - Y (i, k))
      have h3 := mul_lt_mul_of_pos_left (hnear (i, k)) (show (0 : ℝ) < D by
        exact_mod_cast Fr.D0_pos (Nat.succ_pos _))
      have h4 := hmargin i k
      rw [abs_le] at h1
      rw [le_abs] at h4
      constructor <;> intro h <;> rcases h4 with h4 | h4 <;> linarith
    exact ⟨fun h k => (hk k).1 (h k), fun h k => (hk k).2 (h k)⟩
  have hfilt : ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y' (i, k))) = ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))) :=
    Finset.filter_congr fun i _ => hsame i
  by_cases hne : ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).Nonempty
  · set i := ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).min' hne with hi
    have hmem := Finset.min'_mem _ hne
    rw [← hi, Finset.mem_filter] at hmem
    have hfirst : ∀ i' < i, ¬ boxTest D P ε (fun k => Y (i', k)) := by
      intro i' hi' hb
      have hmem' : i' ∈ (Finset.univ : Finset (Fin T)).filter
          fun i => boxTest D P ε (fun k => Y (i, k)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
      have := Finset.min'_le _ i' hmem'
      rw [← hi] at this
      exact absurd hi' (not_lt.2 this)
    have hY'i : boxTest D P ε (fun k => Y' (i, k)) := (hsame i).2 hmem.2
    rw [tableFun_eq Fr tab I L D P ε J₀ t K lev U Th Y i hmem.2 hfirst,
      tableFun_eq Fr tab I L D P ε J₀ t K lev U Th Y' i hY'i
        (fun i' hi' hb => hfirst i' hi' ((hsame i').1 hb))]
    have hnear_i : ∀ k, dZ (Y' (i, k) - Y (i, k)) < ρ := fun k => hnear (i, k)
    -- the class
    have hvec : boxVec D P (fun k => Y' (i, k)) =
        fun k => boxVec D P (fun k => Y (i, k)) k + (D : ℤ) * round (Y' (i, k) - Y (i, k)) :=
      funext fun k => boxVec_shift hε hρD hmem.2 hY'i hnear_i k
    rw [hvec, chartXi_shift hW hP Fr J₀ htZ]
    -- the remainder
    have hr := abs_chartRem_shift_le hβ hε hρD J₀ t hmem.2 hY'i hnear_i
    obtain ⟨h0, hI⟩ := hstab i hmem.2 _ hr
    exact localVal_congr Fr tab I U Th K (hLm i) _ h0 hI
  · have hne' : ¬ ((Finset.univ : Finset (Fin T)).filter
        fun i => boxTest D P ε (fun k => Y' (i, k))).Nonempty := by rwa [hfilt]
    unfold tableFun
    rw [dif_neg hne, dif_neg hne']

end Frame

end

end GelfondSarnak.Pisot
