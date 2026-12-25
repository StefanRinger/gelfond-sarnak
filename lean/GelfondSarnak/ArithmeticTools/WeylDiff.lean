import GelfondSarnak.ArithmeticTools.Statements
import GelfondSarnak.GRH.PolynomialSignedGeometric
import GelfondSarnak.GRH.PolynomialProductGrid
import GelfondSarnak.Power.IntegerIntervalPieces
import GelfondSarnak.GRH.PolynomialAverageWeyl

/-!
# Weyl differencing on one interval

Paper: Lemma `a:classical-weyl-log` (`appendices/tools.tex`), first step of the proof:
"apply Cauchy--Schwarz and the identity obtained by expanding a square `g-1` times, extending the
summand by zero outside its interval. After fixing the nonzero differences `h_1,…,h_{g-1}`, the
last phase is linear with slope `g! α h_1 ⋯ h_{g-1}`. A geometric sum of length at most `X` has
modulus at most `V_X` of this slope."

The full signed differencing of `GRH.signed_rectangle_iteration` is applied to a rectangle with
one row (`GRH.signedIntervalContext 0 start 1 L`) and the zero-extended phase `e(f(n))`; all
`g - 1` differences are column differences with the complete displacement set `(-L, L)`. Each
history is realized by actual draws (`GRH.signed_history_draw_realization`); the cut cube is
the uncut cube on the surviving window (`GRH.drawCube_cutoff_eq`), whose phase is linear
(`drawCube_polynomial`, `drawPolynomial_linear`). The signed-history average of the resulting
kernels is the signed product box (`GRH.signed_history_kernel_sum_normalized`).

The result `weyl_differencing_divisor_bound` is the paper's inequality
`|S|^{2^{g-1}} ≪_g L^{2^{g-1}-g}(L^{g-1} + ∑_{m ≤ L^{g-1}} d_{g-1}(m) V_L(g! α m))`, in normalized
form.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open scoped BigOperators ComplexConjugate
open GelfondSarnak.GRH Polynomial

/-- Paper: `a:classical-weyl-log`. "A geometric sum of length at most `X` has modulus at most
`V_X` of this slope", on every finite order-connected set of integers. -/
theorem int_linear_sum_le_capped_kernel (W : Finset ℤ) (hW : Set.OrdConnected (W : Set ℤ))
    (height α β : ℝ) (hcard : (W.card : ℝ) ≤ height) :
    ‖∑ n ∈ W, e (α * (n : ℝ) + β)‖ ≤ linearMinorKernel height α := by
  classical
  by_cases hempty : W = ∅
  · subst hempty
    simp only [Finset.sum_empty, norm_zero]
    exact linearMinorKernel_nonneg (by simpa using hcard) α
  have hne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  set a := W.min' hne with ha
  let N : Finset ℕ := W.image (fun n => (n - a).toNat)
  have hinj : Set.InjOn (fun n : ℤ => (n - a).toNat) (W : Set ℤ) := by
    intro x hx y hy hxy
    have hx' := Finset.min'_le W x hx
    have hy' := Finset.min'_le W y hy
    simp only at hxy
    omega
  have hcast (n : ℤ) (hn : n ∈ W) : (((n - a).toNat : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := by
    have hle := Finset.min'_le W n hn
    have h : ((n - a).toNat : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    exact h'
  have hsum : ∑ n ∈ W, e (α * (n : ℝ) + β) =
      ∑ m ∈ N, e (α * (m : ℝ) + (α * (a : ℝ) + β)) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hcast n hn]
    congr 1
    ring
  have hN : Set.OrdConnected (N : Set ℕ) := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    simp only [N, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy ⊢
    obtain ⟨nx, hnx, rfl⟩ := hx
    obtain ⟨ny, hny, rfl⟩ := hy
    have hax := Finset.min'_le W nx hnx
    have hay := Finset.min'_le W ny hny
    refine ⟨a + (z : ℤ), ?_, by omega⟩
    have hz1 := hz.1
    have hz2 := hz.2
    exact hW.out hnx hny ⟨by omega, by omega⟩
  have hNcard : (N.card : ℝ) ≤ height := by
    rw [Finset.card_image_of_injOn hinj]
    exact hcard
  rw [hsum]
  exact linear_sum_le_capped_kernel N hN height α _ hNcard

/-- The surviving window of an actual cube inside an integer set. -/
def cubeWindow {B order : ℕ} (draw : DrawSamples B order) (columns : Finset ℤ) : Finset ℤ := by
  classical
  exact columns.filter
    (fun n => ∀ vertex : Finset (Fin order), n + cubeVertexShift draw vertex ∈ columns)

/-- Paper: `a:classical-weyl-log`. The surviving window of an interval is an interval. -/
theorem cubeWindow_ordConnected {B order : ℕ} (draw : DrawSamples B order)
    (columns : Finset ℤ) (hcolumns : Set.OrdConnected (columns : Set ℤ)) :
    Set.OrdConnected (cubeWindow draw columns : Set ℤ) := by
  classical
  refine ⟨fun x hx y hy z hz => ?_⟩
  simp only [cubeWindow, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy ⊢
  refine ⟨hcolumns.out hx.1 hy.1 hz, fun vertex => ?_⟩
  exact hcolumns.out (hx.2 vertex) (hy.2 vertex)
    ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The one-row rectangle carrying the interval `{start, …, start + L − 1}`. -/
def weylContext (start : ℤ) (length : ℕ) (hlength : 0 < length) : SignedDifferenceContext :=
  signedIntervalContext 0 start 1 length one_pos hlength

/-- The phase `e(f(n))`, extended by zero outside the row `0` and the interval. -/
def weylKernel (start : ℤ) (length : ℕ) (f : Polynomial ℝ) : ℤ → ℤ → ℂ := by
  classical
  exact fun row column =>
    if row = 0 ∧ column ∈ Finset.Ico start (start + (length : ℤ)) then
      e (f.eval (column : ℝ)) else 0

theorem weylContext_rows (start : ℤ) (length : ℕ) (hlength : 0 < length) :
    (weylContext start length hlength).rows = {0} := by
  ext row
  simp only [weylContext, signedIntervalContext, Finset.mem_Ico, Finset.mem_singleton]
  omega

theorem weylContext_columns (start : ℤ) (length : ℕ) (hlength : 0 < length) :
    (weylContext start length hlength).columns = Finset.Ico start (start + (length : ℤ)) := rfl

theorem weylContext_columns_card (start : ℤ) (length : ℕ) (hlength : 0 < length) :
    (weylContext start length hlength).columns.card = length :=
  signed_interval_card start length

theorem weylKernel_supported (start : ℤ) (length : ℕ) (hlength : 0 < length)
    (f : Polynomial ℝ) : (weylContext start length hlength).Supported (weylKernel start length f) := by
  classical
  intro row column houtside
  rw [weylContext_rows, weylContext_columns] at houtside
  unfold weylKernel
  rw [ite_eq_right_iff.mpr]
  rintro ⟨hrow, hcolumn⟩
  rcases houtside with h | h
  · exact (h (Finset.mem_singleton.mpr hrow)).elim
  · exact (h hcolumn).elim

/-- The normalized mean of the one-row rectangle is the normalized interval sum. -/
theorem norm_weylMean (start : ℤ) (length : ℕ) (hlength : 0 < length) (f : Polynomial ℝ) :
    ‖signedRectangleMean (weylContext start length hlength) (weylKernel start length f)‖ =
      ‖intervalSum start length (fun n => e (f.eval (n : ℝ)))‖ / (length : ℝ) := by
  classical
  rw [norm_signedRectangleMean, weylContext_rows, weylContext_columns_card,
    Finset.sum_singleton, weylContext_columns]
  have hsum : (∑ column ∈ Finset.Ico start (start + (length : ℤ)),
      weylKernel start length f 0 column) =
      ∑ column ∈ Finset.Ico start (start + (length : ℤ)), e (f.eval (column : ℝ)) := by
    apply Finset.sum_congr rfl
    intro column hcolumn
    simp only [weylKernel, hcolumn, and_self, ite_true]
  rw [hsum, PowerTransfer.integer_original_sum_eq_intervalSum]
  simp only [Finset.card_singleton, Nat.cast_one, one_mul]
  rw [div_eq_inv_mul]

/-- The column-only schedule of `k` differences. -/
abbrev weylAxes (k : ℕ) : List SignedDifferenceAxis := List.replicate k .column

theorem weylContext_full_shifts (start : ℤ) (length : ℕ) (hlength : 0 < length)
    (axis : SignedDifferenceAxis) :
    (weylContext start length hlength).shifts axis =
      Finset.Ioo (-((weylContext start length hlength).width axis : ℤ))
        ((weylContext start length hlength).width axis : ℤ) :=
  signedIntervalContext_full_shifts 0 start 1 length one_pos hlength axis

/-- Paper: `a:classical-weyl-log`. For every actual displacement history, the mean of the
cut cube is at most `V_L(g! α ∏ |h_i|) / L` (`g = k + 1`). Zero increments are retained in the
kernel. -/
theorem weyl_history_geometric (start : ℤ) (length : ℕ) (hlength : 0 < length) (k : ℕ)
    (f : Polynomial ℝ) (hf : f.natDegree ≤ k + 1)
    (history : SignedDifferenceHistory (weylAxes k))
    (hhistory : history ∈ signedHistoryFinset (weylContext start length hlength) (weylAxes k)) :
    ‖signedRectangleMean (weylContext start length hlength)
        (signedHistoryKernel (weylAxes k) history (weylKernel start length f))‖ ≤
      linearMinorKernel (length : ℝ)
        (((k + 1).factorial : ℝ) * f.coeff (k + 1) *
          ∏ i : Fin (weylAxes k).length,
            ((signedHistoryVector (weylAxes k) history i).natAbs : ℝ)) / (length : ℝ) := by
  classical
  set context := weylContext start length hlength with hcontext
  have hfull := weylContext_full_shifts start length hlength
  have hexists := signed_history_draw_realization context hfull (weylAxes k) history hhistory
  have hcounts := signed_counts_replicate_column k
  rw [hcounts.1, hcounts.2] at hexists
  obtain ⟨rowDraw, columnDraw, hkernel, hproduct⟩ := hexists
  simp only [Fin.prod_univ_zero, one_mul] at hproduct
  set columns := Finset.Ico start (start + (length : ℤ)) with hcolumns_def
  have hcolumns : Set.OrdConnected (columns : Set ℤ) :=
    PowerTransfer.integer_original_ordConnected start length
  -- the linear phase of the uncut cube
  set slope : ℝ := (-1 : ℝ) ^ k * ((k + 1).factorial : ℝ) * f.coeff (k + 1) *
    ∏ i : Fin k, (drawVector columnDraw i : ℝ) with hslope
  set β : ℝ := (drawPolynomial columnDraw f).coeff 0
  have hphase (n : ℤ) : drawCube columnDraw (fun z => e (f.eval (z : ℝ))) n =
      e (slope * (n : ℝ) + β) := by
    rw [drawCube_polynomial]
    have heval := congrArg (fun p : Polynomial ℝ => p.eval (n : ℝ))
      (drawPolynomial_linear columnDraw f hf)
    simp only [eval_add, eval_mul, eval_C, eval_X] at heval
    rw [heval]
  -- the row sum
  have hrow0 : (∑ column ∈ context.columns,
        signedHistoryKernel (weylAxes k) history (weylKernel start length f) 0 column) =
      ∑ column ∈ cubeWindow columnDraw columns, e (slope * (column : ℝ) + β) := by
    change (∑ column ∈ Finset.Ico start (start + (length : ℤ)), _) = _
    have hpoint (column : ℤ) :
        signedHistoryKernel (weylAxes k) history (weylKernel start length f) 0 column =
          drawCube columnDraw (fun n => if n ∈ columns then e (f.eval (n : ℝ)) else 0) column := by
      rw [hkernel]
      congr 1
      funext n
      change weylKernel start length f 0 n = _
      simp only [weylKernel, true_and, columns]
    simp_rw [hpoint, drawCube_cutoff_eq, hphase]
    rw [cubeWindow, Finset.sum_filter]
  have hwindow := cubeWindow_ordConnected columnDraw columns hcolumns
  have hwindowCard : ((cubeWindow columnDraw columns).card : ℝ) ≤ (length : ℝ) := by
    have h := Finset.card_le_card (Finset.filter_subset
      (fun n => ∀ vertex : Finset (Fin k), n + cubeVertexShift columnDraw vertex ∈ columns) columns)
    rw [hcolumns_def, signed_interval_card] at h
    exact_mod_cast h
  have hgeom := int_linear_sum_le_capped_kernel (cubeWindow columnDraw columns) hwindow
    (length : ℝ) slope β hwindowCard
  have hkernelEq : linearMinorKernel (length : ℝ) slope =
      linearMinorKernel (length : ℝ)
        (((k + 1).factorial : ℝ) * f.coeff (k + 1) *
          ∏ i : Fin (weylAxes k).length,
            ((signedHistoryVector (weylAxes k) history i).natAbs : ℝ)) := by
    have hcircle := circleNorm_signed_product (((k + 1).factorial : ℝ) * f.coeff (k + 1))
      (drawVector columnDraw)
    simp only [linearMinorKernel]
    rw [hslope, ← hproduct]
    simpa only [mul_assoc] using congrArg (truncatedReciprocal (length : ℝ)) hcircle
  have hrows : context.rows = {0} := weylContext_rows start length hlength
  have hcard : context.columns.card = length := weylContext_columns_card start length hlength
  rw [norm_signedRectangleMean, hrows, Finset.sum_singleton, hcard, hrow0]
  simp only [Finset.card_singleton, Nat.cast_one, one_mul]
  rw [← hkernelEq, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hgeom (by positivity)

/-- Paper: `a:classical-weyl-log`, the differencing inequality
`|S|^p ≪_g X^{p-g}(X^{g-1} + ∑_{m ≤ M} r_g(m) V_X(m α))` (`p = 2^{g-1}`, here with `g = k + 1`,
`L` the length of the interval, and the signed count `r_g` replaced by the signed product box):
for `L ≥ 1` and `natDegree f ≤ k + 1`,
`(|S|/L)^{2^k} ≤ C_k (2^{k-1} k / L + 2^k (L^k · L)^{-1} ∑_{p ≤ L^k} d_k(p) V_L((k+1)! α p))`,
`α = coeff (k+1)`, `C_k = GRH.signedIterationConstant k`. The first term collects the
histories with a zero difference. -/
theorem weyl_differencing_divisor_bound (start : ℤ) (length : ℕ) (hlength : 0 < length)
    (k : ℕ) (f : Polynomial ℝ) (hf : f.natDegree ≤ k + 1) :
    (‖intervalSum start length (fun n => e (f.eval (n : ℝ)))‖ / (length : ℝ)) ^ (2 ^ k) ≤
      signedIterationConstant k *
        ((2 : ℝ) ^ (k - 1) * (k : ℝ) / (length : ℝ) +
          (2 : ℝ) ^ k *
            ((∑ product ∈ Finset.Icc 1 (length ^ k),
                (Arithmetic.divisorCount k product : ℝ) *
                  linearMinorKernel (length : ℝ)
                    ((((k + 1).factorial : ℝ) * f.coeff (k + 1)) * (product : ℝ))) /
              (((length ^ k : ℕ) : ℝ) * (length : ℝ)))) := by
  classical
  set context := weylContext start length hlength with hcontext
  set axes := weylAxes k with haxes
  set alpha : ℝ := ((k + 1).factorial : ℝ) * f.coeff (k + 1) with halpha
  have hL : (0 : ℝ) < length := by exact_mod_cast hlength
  have hfull := weylContext_full_shifts start length hlength
  have hiteration := signed_rectangle_iteration context axes (weylKernel start length f)
    (weylKernel_supported start length hlength f)
  rw [norm_weylMean] at hiteration
  have hgeometric := signedHistoryAverage_mono_on context axes _ _ (fun history hhistory =>
    weyl_history_geometric start length hlength k f hf history hhistory)
  have hgeometric' :
      signedHistoryAverage context axes (fun history =>
        ‖signedRectangleMean context (signedHistoryKernel axes history
          (weylKernel start length f))‖) ≤
      (length : ℝ)⁻¹ * signedHistoryAverage context axes (fun history =>
        linearMinorKernel (length : ℝ)
          (alpha * ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ))) := by
    simpa only [div_eq_mul_inv, mul_comm _ (length : ℝ)⁻¹, signedHistoryAverage_mul] using
      hgeometric
  have hgrid := signed_history_kernel_sum_normalized context hfull axes (length : ℝ) alpha hL.le
  have hcounts := signed_counts_replicate_column k
  have hrowsCard : context.rows.card = 1 := by
    rw [hcontext, weylContext_rows, Finset.card_singleton]
  have hcolumnsCard : context.columns.card = length := weylContext_columns_card start length hlength
  have hprod : (∏ i : Fin axes.length, signedHistoryWidths context axes i) = length ^ k := by
    rw [← signedHistoryWidthProduct_eq_prod, signedHistoryWidthProduct_eq_counts, haxes,
      hcounts.1, hcounts.2, hrowsCard, hcolumnsCard, pow_zero, one_mul]
  have hzero : (∑ i : Fin axes.length, (signedHistoryWidths context axes i : ℝ)⁻¹) =
      (k : ℝ) / (length : ℝ) := by
    rw [signedHistory_reciprocal_widths, haxes, hcounts.1, hcounts.2, hcolumnsCard]
    simp
  rw [hprod, hzero] at hgrid
  have hlen : axes.length = k := List.length_replicate
  have hconst := (signedIterationConstant_pos axes.length).le
  have key : (‖intervalSum start length (fun n => e (f.eval (n : ℝ)))‖ / (length : ℝ)) ^
        (2 ^ axes.length) ≤
      signedIterationConstant axes.length *
        ((length : ℝ)⁻¹ * ((2 : ℝ) ^ (axes.length - 1) * (length : ℝ) * ((k : ℝ) / (length : ℝ)) +
          (2 : ℝ) ^ axes.length *
            ((∑ product ∈ Finset.Icc 1 (length ^ k),
                (Arithmetic.divisorCount axes.length product : ℝ) *
                  linearMinorKernel (length : ℝ) (alpha * (product : ℝ))) /
              ((length ^ k : ℕ) : ℝ)))) := by
    refine hiteration.trans (mul_le_mul_of_nonneg_left (hgeometric'.trans ?_) hconst)
    exact mul_le_mul_of_nonneg_left hgrid (by positivity)
  rw [hlen] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  have hLk : (0 : ℝ) < ((length ^ k : ℕ) : ℝ) := by positivity
  field_simp

end GelfondSarnak.ArithmeticTools
