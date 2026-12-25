import GelfondSarnak.Pisot.MarkerAux

/-!
# The affine marker (Appendix C, Lemma `c:marker`)

"There are a fixed `J₀ ≥ 1`, nonempty open boxes `\overline{U₀} ⊂ U₁ ⊂ V`, and an affine lift of
`A^{J₀}` on `U₁` such that `p_{l+J₀} ∈ U₁` forces the same lift `(−r_l, y_l)` for every coding of
the point. Moreover `δ < r_l < c_min/2` for a fixed `δ > 0`."

Formalized for actual inputs `x ≥ 0` (their greedy codings), in power-basis coordinates: there
are `J₀ ≥ 1`, a reference point `t' = t + vβ^{−J₀}` on the physical ray and `ε > 0` such that,
whenever the point `p_h(x) = physPoint(−x/β^h)` lies within `ε` (in every coordinate) of
`physPoint(−t') + c` for an integer vector `c`, the high part at the cut `h − J₀` is forced:
`Y_{h−J₀}(x) = β^{J₀}(t − ∑ c_k β^k)`, and `v/2 < r_{h−J₀}(x) < 2v` with `2v < c_min`.

The proof follows the paper without the compactness step: the bounded lifts near `p(t')` differ
from it by integer vectors from a fixed finite list (`finite_bounded_coords`); `t` is chosen
below every positive candidate and, by Lemma `c:simultaneous-finiteness`, such that all
remaining `t + z < 1` are finite; then every remainder lies strictly inside the corresponding
`J₀`-digit cylinder (`greedy_of_legal`) and has `r_{h−J₀} = v − β^{J₀}·(physical error)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ}

theorem exists_pos_le_of_finite {S : Set ℝ} (hS : S.Finite) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ ∀ s ∈ S, 0 < s → t₁ ≤ s := by
  classical
  set T := insert (1 : ℝ) (hS.toFinset.filter fun s => 0 < s)
  have hne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hne, ?_, T.min'_le 1 (Finset.mem_insert_self _ _), fun s hs hs0 =>
    T.min'_le s (Finset.mem_insert_of_mem (by simp [hs, hs0]))⟩
  have hm := T.min'_mem hne
  rcases Finset.mem_insert.1 hm with h | h
  · rw [h]; exact one_pos
  · exact (Finset.mem_filter.1 h).2

variable [Fact (IsIntegral ℤ β)]

theorem intSum_mem_zinv (hP : IsPisot β) (c : Fin (dimP β) → ℤ) :
    ∑ k, (c k : ℝ) * β ^ (k : ℕ) ∈ ZInv β := by
  have hβz : β ∈ ZInv β := mem_zinv_self hP.1 (by linarith [hP.2.1])
  exact Subalgebra.sum_mem _ fun k _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.pow_mem _ hβz _)

open Classical in
/-- Paper, Appendix C, Lemma `c:marker` (affine marker) for actual inputs, with a free remainder:
for every `0 < v` with `2v` below every cap and every `η > 0` there are `J₀ ≥ 1`, `t ∈ ℤ[β^{-1}]`
and `ε > 0` such that a point `p_h(x)` within `ε` of `p(t + vβ^{−J₀}) + c` forces
`Y_{h−J₀}(x) = β^{J₀}(t − ∑ c_k β^k)` and `|r_{h−J₀}(x) − v| < η`. -/
theorem marker' (hW : WeakFiniteness) (hP : IsPisot β) (v : ℝ) (hv0 : 0 < v)
    (hvc : ∀ c ∈ caps β, 2 * v < c) (η : ℝ) (hη : 0 < η) :
    ∃ (J₀ : ℕ) (t ε : ℝ), 0 < J₀ ∧ 0 < ε ∧ t ∈ ZInv β ∧
      ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
        (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
        Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
        v - η < rh β x (h - J₀) ∧ rh β x (h - J₀) < v + η := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set η' : ℝ := min η (v / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (by positivity)
  have hη'v : η' ≤ v / 2 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  -- constants
  set B : ℝ := ∑ k : Fin (dimP β), β ^ (k : ℕ) with hB
  have hdim : 0 < dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  have hB1 : 1 ≤ B := by
    have := Finset.single_le_sum (f := fun k : Fin (dimP β) => β ^ (k : ℕ))
      (fun k _ => (pow_pos hβ0 _).le) (Finset.mem_univ ⟨0, hdim⟩)
    simpa using this
  set Csum : ℝ := ∑ σ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
    (⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹ with hCsum
  have hCσ : ∀ σ : Emb β, σ ≠ realEmb β → (⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹ ≤ Csum := by
    intro σ hσ
    have hnn : ∀ τ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
        0 ≤ (⌊β⌋₊ : ℝ) * (1 - ‖τ (gen β)‖)⁻¹ := by
      intro τ hτ
      have := norm_emb_gen_lt_one hP τ (Finset.ne_of_mem_erase hτ)
      have : 0 < 1 - ‖τ (gen β)‖ := by linarith
      positivity
    exact Finset.single_le_sum (f := fun τ => (⌊β⌋₊ : ℝ) * (1 - ‖τ (gen β)‖)⁻¹) hnn
      (Finset.mem_erase.2 ⟨hσ, Finset.mem_univ _⟩)
  have hCsum0 : 0 ≤ Csum := by
    refine Finset.sum_nonneg fun τ hτ => ?_
    have := norm_emb_gen_lt_one hP τ (Finset.ne_of_mem_erase hτ)
    have : 0 < 1 - ‖τ (gen β)‖ := by linarith
    positivity
  set R : ℝ := 3 + Csum + 1 with hR
  -- the finite candidate list
  set F := {c : Fin (dimP β) → ℤ | |∑ k, (c k : ℝ) * β ^ (k : ℕ)| ≤ R ∧
      ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (ofCoords β c)‖ ≤ R} with hFdef
  have hF : F.Finite := finite_bounded_coords R
  set pv : (Fin (dimP β) → ℤ) → ℝ := fun c => ∑ k, (c k : ℝ) * β ^ (k : ℕ) with hpv
  obtain ⟨t₁, ht₁0, ht₁1, ht₁⟩ := exists_pos_le_of_finite (hF.image pv)
  set Fz : Set ℝ := {z | (∃ Z ∈ F, z = -pv Z) ∧ 0 ≤ z ∧ z < 1} with hFz
  have hFzfin : Fz.Finite := ((hF.image pv).image fun s => -s).subset (by
    rintro z ⟨⟨Z, hZ, rfl⟩, -, -⟩
    exact ⟨pv Z, ⟨Z, hZ, rfl⟩, rfl⟩)
  set zs := hFzfin.toFinset.toList
  have hzs : ∀ z ∈ zs, z ∈ ZInv β ∧ 0 ≤ z := by
    intro z hz
    have hz' : z ∈ Fz := by simpa [zs] using hz
    obtain ⟨⟨Z, -, rfl⟩, h0, -⟩ := hz'
    exact ⟨Subalgebra.neg_mem _ (intSum_mem_zinv hP Z), h0⟩
  obtain ⟨t, ht0, htlt, htF, hzfin⟩ :=
    simultaneousFiniteness_of hW hP zs hzs (t₁ / 2) (by positivity)
  set Fy : Set ℝ := {y | ∃ z ∈ Fz, y = z + t ∧ y < 1} with hFy
  have hFyfin : Fy.Finite := (hFzfin.image fun z => z + t).subset (by
    rintro y ⟨z, hz, rfl, -⟩
    exact ⟨z, hz, rfl⟩)
  obtain ⟨e, he⟩ := exists_common_len hβ hFyfin.toFinset.toList (by
    intro y hy
    have hy' : y ∈ Fy := by simpa using hy
    obtain ⟨z, hz, rfl, hy1⟩ := hy'
    exact ⟨hzfin z (by simpa [zs] using hz), hy1⟩)
  obtain ⟨J₁, hJ₁⟩ := pow_unbounded_of_one_lt (8 * v / t₁) hβ
  set J₀ := max e J₁ + 1 with hJ₀
  have hpJ : 0 < β ^ J₀ := pow_pos hβ0 _
  have hvJ : v / β ^ J₀ < t₁ / 8 := by
    have h1 : β ^ J₁ ≤ β ^ J₀ := pow_le_pow_right₀ hβ.le (by omega)
    rw [div_lt_iff₀ hpJ]
    have : 8 * v / t₁ < β ^ J₀ := lt_of_lt_of_le hJ₁ h1
    rw [div_lt_iff₀ ht₁0] at this
    linarith
  set ε : ℝ := min (η' / (2 * B * β ^ J₀)) (min (t₁ / (8 * B)) (1 / (dimP β + 1))) with hε
  have hε0 : 0 < ε := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεB : ε * B * β ^ J₀ ≤ η' / 2 := by
    have := min_le_left (η' / (2 * B * β ^ J₀)) (min (t₁ / (8 * B)) (1 / (dimP β + 1)))
    rw [← hε] at this
    have hpos : 0 < 2 * B * β ^ J₀ := by positivity
    rw [le_div_iff₀ hpos] at this
    linarith
  have hεB' : ε * B ≤ t₁ / 8 := by
    have := (min_le_right (η' / (2 * B * β ^ J₀)) _).trans
      (min_le_left (t₁ / (8 * B)) (1 / (dimP β + 1)))
    rw [← hε] at this
    have hpos : 0 < 8 * B := by positivity
    rw [le_div_iff₀ hpos] at this
    linarith
  have hεd : ε * dimP β ≤ 1 := by
    have := (min_le_right (η' / (2 * B * β ^ J₀)) _).trans
      (min_le_right (t₁ / (8 * B)) (1 / (dimP β + 1)))
    rw [← hε] at this
    have hpos : (0 : ℝ) < dimP β + 1 := by positivity
    rw [le_div_iff₀ hpos] at this
    nlinarith
  refine ⟨J₀, t, ε, by omega, hε0, htF.mem_zinv hP.1 (by linarith), ?_⟩
  intro x hx h hJh c hδ
  set t' := t + v / β ^ J₀ with ht'
  set δ : Fin (dimP β) → ℝ := physPoint β (-(x / β ^ h)) - physPoint β (-t') -
    fun k => (c k : ℝ) with hδdef
  have hδle : ∀ k, |δ k| ≤ ε := fun k => (hδ k).le
  have hpδ := abs_phys_le hβ0 hδle
  rw [← hB] at hpδ
  obtain ⟨cY, hcY, hphysΛ, hconjΛ⟩ := exists_lift (β := β) x h
  set Z : Fin (dimP β) → ℤ := c + cY with hZ
  have hsplit : (physPoint β (-(x / β ^ h)) + fun k => (cY k : ℝ)) =
      physPoint β (-t') + δ + fun k => (Z k : ℝ) := by
    funext k
    simp only [hδdef, hZ, Pi.add_apply, Pi.sub_apply, Int.cast_add]
    ring
  -- the physical identity
  have hphysZ : -rh β x h = -t' + phys β δ + pv Z := by
    rw [← hphysΛ, hsplit, phys_add, phys_add, phys_physPoint, phys_intVec]
  -- conjugate bounds
  have hconjZ : ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (ofCoords β Z)‖ ≤ R := by
    intro σ hσ
    have h1 := hconjΛ σ hσ
    rw [hsplit, conjF_add, conjF_add, conjF_physPoint σ hσ, zero_add, conjF_intVec] at h1
    have h2 : σ (ofCoords β Z) = σ (hornerK β (highDigits β x h)) - conjF β σ δ := by
      rw [← h1]; ring
    have h3 := norm_emb_hornerK_le hP σ hσ (highDigits_le hβ hx h)
    have h4 := norm_conjF_le hP hσ hδle
    rw [h2]
    calc ‖σ (hornerK β (highDigits β x h)) - conjF β σ δ‖
        ≤ ‖σ (hornerK β (highDigits β x h))‖ + ‖conjF β σ δ‖ := norm_sub_le _ _
      _ ≤ Csum + 1 := by linarith [hCσ σ hσ]
      _ ≤ R := by rw [hR]; linarith
  obtain ⟨hr0, hr1⟩ := rh_mem hβ hx h
  have hpδ' : |phys β δ| ≤ t₁ / 8 := hpδ.trans hεB'
  have ht'small : t' < t₁ := by
    have : v / β ^ J₀ < t₁ / 8 := hvJ
    linarith
  have hZF : Z ∈ F := by
    refine ⟨?_, hconjZ⟩
    have : pv Z = -rh β x h + t' - phys β δ := by linarith
    show |pv Z| ≤ R
    rw [this, abs_le]
    have := abs_le.1 hpδ'
    have ht'0 : 0 < t' := by rw [ht']; positivity
    constructor <;> linarith
  -- no positive candidates
  have hpZ : pv Z ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := ht₁ (pv Z) ⟨Z, hZF, rfl⟩ hpos
    have := abs_le.1 hpδ'
    linarith
  set z := -pv Z with hz
  have hvJ0 : 0 < v / β ^ J₀ := div_pos hv0 hpJ
  have hpδJ : |β ^ J₀ * phys β δ| ≤ v / 4 := by
    rw [abs_mul, abs_of_pos hpJ]
    calc β ^ J₀ * |phys β δ| ≤ β ^ J₀ * (ε * B) := by gcongr
      _ = ε * B * β ^ J₀ := by ring
      _ ≤ η' / 2 := hεB
      _ ≤ v / 4 := by linarith
  have hpδJ' : |β ^ J₀ * phys β δ| ≤ η' / 2 := by
    rw [abs_mul, abs_of_pos hpJ]
    calc β ^ J₀ * |phys β δ| ≤ β ^ J₀ * (ε * B) := by gcongr
      _ = ε * B * β ^ J₀ := by ring
      _ ≤ η' / 2 := hεB
  have hpδv : |phys β δ| < v / β ^ J₀ := by
    rw [lt_div_iff₀ hpJ]
    have := abs_le.1 hpδJ
    rw [abs_mul, abs_of_pos hpJ] at hpδJ
    nlinarith
  have hrz : rh β x h = t' - phys β δ + z := by rw [hz]; linarith
  have hz0 : 0 ≤ z := by rw [hz]; linarith
  have hz1 : z < 1 := by
    have := abs_lt.1 hpδv
    linarith
  have hzFz : z ∈ Fz := ⟨⟨Z, hZF, rfl⟩, hz0, hz1⟩
  have htz : z + t < 1 := by
    have := abs_lt.1 hpδv
    by_contra hge
    push Not at hge
    linarith
  obtain ⟨w, hw, hwlen, hwval⟩ :=
    he J₀ (by omega) (z + t) (by simpa using (show z + t ∈ Fy from ⟨z, hzFz, rfl, htz⟩))
  -- the cylinder
  set ρ := β ^ J₀ * rh β x h - hornerR β w with hρ
  have hρeq : ρ = v - β ^ J₀ * phys β δ := by
    rw [hρ, hwval, hrz, ht']
    field_simp
    ring
  have hρb := abs_le.1 hpδJ
  have hcapw := hvc _ (capAfter_mem_caps (one_mem_caps β) hw)
  have hgreedy := greedy_of_legal hβ w 1 (rh β x h) hr0 le_rfl hw
    (by rw [hwlen]; rw [← hρ, hρeq]; linarith)
    (by rw [hwlen]; rw [← hρ, hρeq]; linarith)
  have hrJ : rh β x (h - J₀) = ρ := by
    rw [rh_sub hβ hx hJh, ← hwlen, hgreedy.2, hwlen]
  have hYJ : Yh β x (h - J₀) = x / β ^ (h - J₀) - rh β x (h - J₀) := by
    unfold rh; ring
  have hphysδ : phys β δ = -(x / β ^ h) + t' - pv c := by
    rw [hδdef, phys_sub, phys_sub, phys_physPoint, phys_physPoint, phys_intVec]
    ring
  have hxh : x / β ^ (h - J₀) = β ^ J₀ * (x / β ^ h) := by
    have : β ^ h = β ^ (h - J₀) * β ^ J₀ := by rw [← pow_add, Nat.sub_add_cancel hJh]
    rw [this]
    field_simp
  have hρb' := abs_le.1 hpδJ'
  refine ⟨?_, by rw [hrJ, hρeq]; linarith, by rw [hrJ, hρeq]; linarith⟩
  rw [hYJ, hrJ, hρeq, hphysδ, hxh, ht']
  field_simp
  ring

/-- Paper, Appendix C, Lemma `c:marker` (affine marker) for actual inputs: a point
`p_h(x)` near the reference point `p(t + vβ^{−J₀})` modulo the lattice forces the lift at the
cut `h − J₀`: `Y_{h−J₀}(x) = β^{J₀}(t − ∑ c_k β^k)` and `v/2 < r_{h−J₀}(x) < 2v`, `2v < c_min`. -/
theorem marker (hW : WeakFiniteness) (hP : IsPisot β) :
    ∃ (J₀ : ℕ) (t v ε : ℝ), 0 < J₀ ∧ 0 < v ∧ 0 < ε ∧ (∀ c ∈ caps β, 2 * v < c) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
        (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
        Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
        v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v := by
  obtain ⟨cmin, hcmin0, hcmin⟩ := exists_cmin hP
  set v := cmin / 4 with hv
  have hv0 : 0 < v := by positivity
  have hvc : ∀ c ∈ caps β, 2 * v < c := fun c hc => by have := hcmin c hc; linarith
  obtain ⟨J₀, t, ε, hJ₀, hε, -, hmk⟩ := marker' hW hP v hv0 hvc (v / 2) (by positivity)
  refine ⟨J₀, t, v, ε, hJ₀, hv0, hε, hvc, fun x hx h hJh c hc => ?_⟩
  obtain ⟨hY, h1, h2⟩ := hmk x hx h hJh c hc
  exact ⟨hY, by linarith, by linarith⟩

end

end GelfondSarnak.Pisot
