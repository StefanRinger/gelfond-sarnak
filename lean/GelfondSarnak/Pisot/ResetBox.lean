import GelfondSarnak.Pisot.Marker
import GelfondSarnak.Pisot.LowDigits

/-!
# The reset box (Appendix C, Lemma `c:marker`, choice of `v`)

The affine marker forces the high word and a remainder `r = r_{h−J₀}(x)` in a small interval
around `v`. Choosing `v` in the interior of the cylinder of the high-first word `0^K ω`, the box
forces the first digits of `r`, i.e. the digits of `x` just below the level `h − J₀`, to be
`0^K ω` ("the box forces the reset word"). The zeros make `v` small, `2v` below every cap.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem capAfter_zeros_append (hβ : 1 < β) (K : ℕ) (ω : List ℕ) :
    capAfter β 1 (List.replicate K 0 ++ ω) = capAfter β 1 ω := by
  rw [capAfter_append, capAfter_zeros hβ.le zero_le_one le_rfl, mul_one,
    min_eq_left (one_le_pow₀ hβ.le)]

theorem hornerR_zeros_append (β : ℝ) (K : ℕ) (ω : List ℕ) :
    hornerR β (List.replicate K 0 ++ ω) = hornerR β ω := by
  rw [hornerR_append', hornerR_replicate_zero, zero_mul, zero_add]

/-- Paper, Appendix C, Lemma `c:marker` with the reset word: for a legal high-first word `ω`
there are `K`, the marker data `J₀, t, ε` and a centre `v` with `2v` below every cap such that a
point `p_h(x)` within `ε` of `p(t + vβ^{−J₀}) + c` forces `Y_{h−J₀}(x) = β^{J₀}(t − ∑ c_k β^k)`,
`v/2 < r_{h−J₀}(x) < 2v`, and the first `K + |ω|` greedy digits of `r_{h−J₀}(x)` to be `0^K ω`. -/
theorem resetBox (hW : WeakFiniteness) (hP : IsPisot β) {ω : List ℕ} (hω : Legal β ω) :
    ∃ (K J₀ : ℕ) (t v ε : ℝ), 0 < J₀ ∧ 0 < ε ∧ 0 < v ∧ (∀ c ∈ caps β, 2 * v < c) ∧
      t ∈ ZInv β ∧
      ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
        (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
        Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
        v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v ∧
        ∀ j (hj : j < (List.replicate K 0 ++ ω).length),
          dg β (rh β x (h - J₀)) j = (List.replicate K 0 ++ ω).get ⟨j, hj⟩ := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨cmin, hcmin, hcle⟩ := exists_cmin hP
  set H := hornerR β ω with hH
  have hH0 : 0 ≤ H := hornerR_nonneg hβ0.le ω
  set c1 := capAfter β 1 ω with hc1
  have hc1caps : c1 ∈ caps β := ⟨ω, hω, rfl⟩
  have hc1pos : 0 < c1 := (caps_mem hc1caps).1
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((2 * H + c1) / cmin) hβ
  set S : ℝ := β ^ (K + ω.length) with hS
  have hSpos : 0 < S := pow_pos hβ0 _
  have hSK : β ^ K ≤ S := pow_le_pow_right₀ hβ.le (Nat.le_add_right _ _)
  set v : ℝ := (H + c1 / 2) / S with hv
  set η : ℝ := c1 / (4 * S) with hη
  have hv0 : 0 < v := by positivity
  have hη0 : 0 < η := by positivity
  have hηv : η ≤ v / 2 := by
    rw [hη, hv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hvc : ∀ c ∈ caps β, 2 * v < c := by
    intro c hc
    have h1 : (2 * H + c1) / cmin < S := lt_of_lt_of_le hK hSK
    rw [div_lt_iff₀ hcmin] at h1
    have h2 : 2 * v = (2 * H + c1) / S := by rw [hv]; ring
    rw [h2, div_lt_iff₀ hSpos]
    nlinarith [hcle c hc]
  obtain ⟨J₀, t, ε, hJ₀, hε, htZ, hmk⟩ := marker' hW hP v hv0 hvc η hη0
  have hω' : Legal β (List.replicate K 0 ++ ω) := by
    have := legal_zeros_append hβ hω K 0
    simpa using this
  refine ⟨K, J₀, t, v, ε, hJ₀, hε, hv0, hvc, htZ, fun x hx h hJh c hc => ?_⟩
  obtain ⟨hY, hlo, hhi⟩ := hmk x hx h hJh c hc
  set r := rh β x (h - J₀) with hr
  have hr0 : 0 ≤ r := (rh_mem hβ hx _).1
  refine ⟨hY, by linarith, by linarith, ?_⟩
  have hlen : (List.replicate K 0 ++ ω).length = K + ω.length := by simp
  have hb0 : 0 ≤ β ^ (List.replicate K 0 ++ ω).length * r - hornerR β (List.replicate K 0 ++ ω) := by
    rw [hlen, hornerR_zeros_append, ← hS]
    have : S * (v - η) = H + c1 / 4 := by
      rw [hv, hη]; field_simp; ring
    nlinarith
  have hb1 : β ^ (List.replicate K 0 ++ ω).length * r - hornerR β (List.replicate K 0 ++ ω) <
      capAfter β 1 (List.replicate K 0 ++ ω) := by
    rw [hlen, hornerR_zeros_append, ← hS, capAfter_zeros_append hβ, ← hc1]
    have : S * (v + η) = H + 3 * c1 / 4 := by
      rw [hv, hη]; field_simp; ring
    nlinarith
  exact (greedy_of_legal hβ _ 1 r hr0 le_rfl hω' hb0 hb1).1
