import GelfondSarnak.PisotNumeration.CTermMarkC1

/-!
# Runs of a vector of floors along a monotone sequence

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
"Both `I` and the cell index are floors of `v_n·u` (`u` fixed small vectors) along the monotone
sequence `v_n`: so `δ` is constant on few intervals of `n`." Along a monotone sequence `x(n)`
on `[n₀, n₁)` the vector `(⌊x(n)u_k⌋)_k` is constant on at most
`∑_k (|u_k|(x(n₁−1) − x(n₀)) + 1) + 1` consecutive intervals (`cxftu_floor_runs`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- The sign-adjusted floor `±⌊x u⌋`, monotone in `x`. -/
def cxftuSF (u x : ℝ) : ℤ := if 0 ≤ u then ⌊x * u⌋ else -⌊x * u⌋

theorem cxftu_sf_mono {u x x' : ℝ} (h : x ≤ x') : cxftuSF u x ≤ cxftuSF u x' := by
  unfold cxftuSF
  split_ifs with hu
  · exact Int.floor_le_floor (mul_le_mul_of_nonneg_right h hu)
  · push Not at hu
    exact neg_le_neg (Int.floor_le_floor (mul_le_mul_of_nonpos_right h hu.le))

theorem cxftu_sf_inj {u x x' : ℝ} (h : cxftuSF u x = cxftuSF u x') : ⌊x * u⌋ = ⌊x' * u⌋ := by
  unfold cxftuSF at h
  split_ifs at h
  · exact h
  · omega

theorem cxftu_sf_diff {u x x' : ℝ} (h : x ≤ x') :
    ((cxftuSF u x' - cxftuSF u x : ℤ) : ℝ) ≤ |u| * (x' - x) + 1 := by
  unfold cxftuSF
  split_ifs with hu
  · have a := Int.floor_le (x' * u)
    have b := Int.lt_floor_add_one (x * u)
    rw [abs_of_nonneg hu]
    push_cast
    nlinarith
  · push Not at hu
    have a := Int.lt_floor_add_one (x' * u)
    have b := Int.floor_le (x * u)
    rw [abs_of_neg hu]
    push_cast
    nlinarith

/-- Paper: c:full-automata (quantitative evaluation): a vector of floors along a monotone
sequence is constant on few consecutive intervals. -/
theorem cxftu_floor_runs {d : ℕ} (x : ℕ → ℝ) (u : Fin d → ℝ) {n0 n1 : ℕ} (h01 : n0 < n1)
    (hmono : ∀ n n', n0 ≤ n → n ≤ n' → n' < n1 → x n ≤ x n') :
    ∃ (m : ℕ) (a : ℕ → ℕ), (m : ℝ) ≤ ∑ k, (|u k| * (x (n1 - 1) - x n0) + 1) + 1 ∧
      Monotone a ∧ a 0 = n0 ∧ n1 ≤ a m ∧
      ∀ i < m, ∀ n ∈ Ico (a i) (a (i + 1)), ∀ n' ∈ Ico (a i) (a (i + 1)),
        (fun k => ⌊x n * u k⌋) = fun k => ⌊x n' * u k⌋ := by
  classical
  set f : ℕ → (Fin d → ℤ) := fun n k => ⌊x n * u k⌋ with hf
  have hconv : ∀ a b c, n0 ≤ a → a ≤ b → b ≤ c → c < n1 → f a = f c → f b = f a := by
    intro a b c ha hab hbc hc hac
    funext k
    have h1 := cxftu_sf_mono (u := u k) (hmono a b ha hab (by omega))
    have h2 := cxftu_sf_mono (u := u k) (hmono b c (by omega) hbc hc)
    have h3 : cxftuSF (u k) (x a) = cxftuSF (u k) (x c) := by
      have := congrFun hac k
      unfold cxftuSF
      simp only [hf] at this
      rw [this]
    exact cxftu_sf_inj (show cxftuSF (u k) (x b) = cxftuSF (u k) (x a) by omega)
  obtain ⟨m, a, hm, ha, ha0, ham, hconst⟩ := cterm_convex_runs f h01 hconv
  refine ⟨m, a, ?_, ha, ha0, ham, hconst⟩
  -- the number of values
  set g : ℕ → ℤ := fun n => ∑ k, cxftuSF (u k) (x n) with hg
  set φ : (Fin d → ℤ) → ℤ := fun F => ∑ k, (if 0 ≤ u k then F k else -F k) with hφ
  have hφf : ∀ n, φ (f n) = g n := fun n => by
    simp only [hφ, hg, hf, cxftuSF]
  have hinj : Set.InjOn φ ((Ico n0 n1).image f : Set (Fin d → ℤ)) := by
    intro F hF F' hF' hFF
    simp only [coe_image, Set.mem_image, mem_coe, mem_Ico] at hF hF'
    obtain ⟨n, hn, rfl⟩ := hF
    obtain ⟨n', hn', rfl⟩ := hF'
    rw [hφf, hφf] at hFF
    -- each summand is monotone, so equal sums force equal summands
    have key : ∀ p q, n0 ≤ p → p ≤ q → q < n1 → g p = g q → f p = f q := by
      intro p q hp hpq hq hgq
      have hle : ∀ k ∈ (univ : Finset (Fin d)),
          cxftuSF (u k) (x p) ≤ cxftuSF (u k) (x q) := fun k _ =>
        cxftu_sf_mono (hmono p q hp hpq hq)
      have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hgq
      funext k
      exact cxftu_sf_inj (heq k (mem_univ k))
    rcases le_total n n' with h | h
    · exact key n n' hn.1 h hn'.2 hFF
    · exact (key n' n hn'.1 h hn.2 hFF.symm).symm
  have hcard : ((Ico n0 n1).image f).card = (((Ico n0 n1).image f).image φ).card :=
    (card_image_of_injOn hinj).symm
  have hsub : ((Ico n0 n1).image f).image φ ⊆ Icc (g n0) (g (n1 - 1)) := by
    intro z hz
    simp only [mem_image, mem_Ico] at hz
    obtain ⟨F, ⟨n, hn, rfl⟩, rfl⟩ := hz
    rw [hφf, mem_Icc]
    constructor
    · exact Finset.sum_le_sum fun k _ => cxftu_sf_mono (hmono n0 n le_rfl hn.1 hn.2)
    · exact Finset.sum_le_sum fun k _ => cxftu_sf_mono (hmono n (n1 - 1) hn.1 (by omega)
        (by omega))
  have h1 := card_le_card hsub
  rw [Int.card_Icc, ← hcard] at h1
  have hg0 : g n0 ≤ g (n1 - 1) :=
    Finset.sum_le_sum fun k _ => cxftu_sf_mono (hmono n0 (n1 - 1) le_rfl (by omega) (by omega))
  have h2 : ((((Ico n0 n1).image f).card : ℕ) : ℝ) ≤ ((g (n1 - 1) - g n0 : ℤ) : ℝ) + 1 := by
    have : (((Ico n0 n1).image f).card : ℤ) ≤ g (n1 - 1) + 1 - g n0 := by
      have := Int.toNat_of_nonneg (show 0 ≤ g (n1 - 1) + 1 - g n0 by omega)
      omega
    have h' : ((((Ico n0 n1).image f).card : ℤ) : ℝ) ≤ ((g (n1 - 1) + 1 - g n0 : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have h3 : ((g (n1 - 1) - g n0 : ℤ) : ℝ) ≤ ∑ k, (|u k| * (x (n1 - 1) - x n0) + 1) := by
    have e : g (n1 - 1) - g n0 = ∑ k, (cxftuSF (u k) (x (n1 - 1)) - cxftuSF (u k) (x n0)) := by
      simp only [hg, Finset.sum_sub_distrib]
    rw [e]
    push_cast
    exact Finset.sum_le_sum fun k _ => by
      have := cxftu_sf_diff (u := u k) (hmono n0 (n1 - 1) le_rfl (by omega) (by omega))
      push_cast at this
      exact this
  have hm' : (m : ℝ) ≤ ((((Ico n0 n1).image f).card : ℕ) : ℝ) := by exact_mod_cast hm
  linarith

end GelfondSarnak.PisotNumeration
