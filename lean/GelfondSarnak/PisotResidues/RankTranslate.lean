import GelfondSarnak.PisotResidues.ResRank
import GelfondSarnak.PisotNumeration.CRankTranslate

/-!
# The rank reading from one marker on the torus

Paper, Lemma `c:rank-reading` in full, at the markers of Section `c:terminal`. For a modulus
`M₁ ≥ 1`, `R = (A₃ + 1)w`, `x = p_R(v/(cM₁))` and a marker `l` between `A₃w` and `R`, for all large
`w` independently of `v`:

* the lift: from any lift `x̃` of `x` the box vector gives `Y_l` modulo `M₁ℤ[β]`, and the chart
  gives `r_l` (`RankMarkerLift`);
* (a), (b) and the integer reading of (c) for all translates `|j| ≤ J` (`RankTranslateReading`, the
  statement of `crank_read_translates` at the height `l`);
* (c): for `M₁ = D` the function `rankReadZ` of the torus point equals `z_G(v) (mod D)`, and
  for every `M₁` the integers `z_G(v+j) − z_+(v/c)` and `z_G(v+j) − z_G(v)` are the values at `x` of
  the functions `rankShiftRead j` and `rankShiftRead j − rankShiftRead 0` on the torus.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata Finset Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- Paper: c:rank-reading (c). The reading of `z_G(v + j) − z_+(v/c)` as a function on the torus: at
the first marker, `crankPsiShift` of the marker height and the chart remainder. -/
def rankShiftRead (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (B : CTermBox β) (t₀ : ℝ) (M₁ s w : ℕ)
    (j : ℤ) (x : Fin (dimP β) → ℝ) : ℤ :=
  crankPsiShift β mu bstar c j (resFirst β B M₁ s w x) (resRem β B t₀ M₁ s w x)

/-- `rankShiftRead` is `ℤ^d`-periodic, i.e. a function on the torus. -/
theorem rankShiftRead_int (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (B : CTermBox β) (t₀ : ℝ)
    {M₁ : ℕ} (hM : 0 < M₁) (s w : ℕ) (j : ℤ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    rankShiftRead β mu bstar c B t₀ M₁ s w j (x + fun k => (z k : ℝ)) =
      rankShiftRead β mu bstar c B t₀ M₁ s w j x := by
  unfold rankShiftRead
  rw [res_int_eq_shift hM, res_first_shift hM, res_rem_shift hM]

/-- Paper: c:rank-reading (a), last clause. From any lift `x̃ = x + m`, `m ∈ ℤ^d`, of the torus
point the chart at the marker `l` gives `Y_l(y)` modulo `M₁ℤ[β]` and the remainder `r_l(y)`. -/
def RankMarkerLift (B : CTermBox β) (t₀ : ℝ) (M₁ R l : ℕ) (x : Fin (dimP β) → ℝ) (y : ℝ) : Prop :=
  ∀ m : Fin (dimP β) → ℤ,
    (∃ z ∈ Algebra.adjoin ℤ ({β} : Set ℝ),
      Yh β y l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec M₁ B.P
        (Amul^[R - l - B.J₀] (x + fun k => (m k : ℝ))) k : ℝ) * β ^ (k : ℕ)) + (M₁ : ℝ) * z) ∧
    rh β y l = chartRem β M₁ B.P B.J₀ t₀ (Amul^[R - l - B.J₀] (x + fun k => (m k : ℝ)))

open Classical in
/-- Paper: c:rank-reading (a), (b), and the integer reading of (c) for the translates `|j| ≤ J` at
the height `l`: there is an integer `u_l = v − Tr(cβ^lY_l) = cβ^lr_l − ∑_{σ≠1} σ(cβ^lY_l)` such that
`0 ≤ u_l + j < G_l`, the rank object of `v + j` has the digits `e_i(v/c)` at all places `i ≥ l`, and
its rest is the length-`l` object of rank `u_l + j` from cap one, with its cap and copy. -/
def RankTranslateReading (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : Fld β) (J v l : ℕ) : Prop :=
  ∃ u : ℤ, u = round ((c : ℝ) * β ^ l * rh β ((v : ℝ) / c) l) ∧
    (u : ℝ) = v - ((Algebra.trace ℚ (Fld β)
      (c * gen β ^ l * hornerK β (highDigits β ((v : ℝ) / c) l)) : ℚ) : ℝ) ∧
    (u : ℂ) = (((c : ℝ) * β ^ l * rh β ((v : ℝ) / c) l : ℝ) : ℂ) -
      ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
        ψ c * ψ (gen β) ^ l * ψ (hornerK β (highDigits β ((v : ℝ) / c) l)) ∧
    ∀ j : ℤ, |j| ≤ J → 0 ≤ (v : ℤ) + j →
      (0 ≤ u + j ∧ u + j < crankG β mu l) ∧
      (∀ (n : ℕ) (o : CRankObj), (crankObjs β mu 1 (n + l))[((v : ℤ) + j).toNat]? = some o →
        (∀ i, l ≤ i → o.1.reverse.getD i 0 = digitAt β ((v : ℝ) / c) i) ∧
        (crankObjs β mu 1 l)[(u + j).toNat]? = some (o.1.drop n, o.2)) ∧
      crankScore β mu bstar ((v : ℤ) + j) - (pisotScore β c v : ℤ) =
        crankPsiShift β mu bstar c j l (rh β ((v : ℝ) / c) l)

/-- Paper: Lemma c:rank-reading ("Exact rank reading from one marker"). -/
theorem rank_reading_marker (hP : IsPisot β) (mu : ℝ → ℕ)
    (hmu : ∀ y ∈ caps β, 0 < mu y) (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ))
    (htr : CRankTrace β mu c) :
    ∃ (B : CTermBox β) (t₀ : ℝ), 0 < B.ε ∧ t₀ ∈ ZInv β ∧
      -- the readings are functions on the torus
      ResTorusReading (rankReading β mu bstar (c : ℝ) B t₀) ∧
      (∀ M₁ : ℕ, 0 < M₁ → ∀ (s w : ℕ) (j : ℤ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ),
        rankShiftRead β mu bstar c B t₀ M₁ s w j (x + fun k => (z k : ℝ)) =
          rankShiftRead β mu bstar c B t₀ M₁ s w j x) ∧
      -- `z_G(v)` modulo `D`
      (∀ s : ℕ, ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ v : ℕ,
        (resMarkers β B (resonanceD β) s w
          (cTermPt β c (resonanceD β) (cTermR β s w) v)).Nonempty →
        rankReadZ β mu bstar c B t₀ s w (cTermPt β c (resonanceD β) (cTermR β s w) v) =
          ((crankScore β mu bstar v : ℤ) : ZMod (resonanceD β))) ∧
      ∀ J : ℕ, ∃ w₀ : ℕ, ∀ s w : ℕ, w₀ ≤ w → ∀ M₁ : ℕ, 0 < M₁ → ∀ v : ℕ,
        -- every marker between `A₃w` and `R`
        (∀ l : ℕ, cTermA3 β s * w ≤ l → l + B.J₀ ≤ cTermR β s w →
          cTermMarkerTest B M₁ (cTermR β s w) l (cTermPt β c M₁ (cTermR β s w) v) →
          RankMarkerLift B t₀ M₁ (cTermR β s w) l (cTermPt β c M₁ (cTermR β s w) v)
              ((v : ℝ) / c) ∧
            RankTranslateReading mu bstar c J v l) ∧
        -- the integer differences are read from the torus point
        ((resMarkers β B M₁ s w (cTermPt β c M₁ (cTermR β s w) v)).Nonempty →
          ∀ j : ℤ, |j| ≤ J → 0 ≤ (v : ℤ) + j →
            crankScore β mu bstar ((v : ℤ) + j) - (pisotScore β c v : ℤ) =
              rankShiftRead β mu bstar c B t₀ M₁ s w j (cTermPt β c M₁ (cTermR β s w) v) ∧
            crankScore β mu bstar ((v : ℤ) + j) - crankScore β mu bstar v =
              rankShiftRead β mu bstar c B t₀ M₁ s w j (cTermPt β c M₁ (cTermR β s w) v) -
              rankShiftRead β mu bstar c B t₀ M₁ s w 0 (cTermPt β c M₁ (cTermR β s w) v)) := by
  obtain ⟨B, t₀, v₀, cmin, hε, hv₀, ht₀, -, hcmin, hv₀c, hterm⟩ :=
    cTermTerminal_holds Barge.weakFiniteness_holds β hP (c : ℝ) hc
  obtain ⟨wT, hwT⟩ := hterm 0
  have hterm' : ∀ s w : ℕ, wT ≤ w → ∀ D : ℕ, 0 < D → ∀ v l : ℕ, l + B.J₀ ≤ cTermR β s w →
      cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v) →
        Yh β ((v : ℝ) / c) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec D B.P
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v)) k : ℝ) *
            β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / c) l = chartRem β D B.P B.J₀ t₀
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / c) i = dg β (chartRem β D B.P B.J₀ t₀
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v))) (l - 1 - i) :=
    fun s w hw D hD v l => (hwT s w hw D hD v).1 l
  refine ⟨B, t₀, hε, ht₀, rres_torus hP mu bstar c B ht₀, fun M₁ hM s w j x z =>
    rankShiftRead_int mu bstar c B t₀ hM s w j x z, ?_, fun J => ?_⟩
  · intro s
    obtain ⟨w₀, h⟩ := rres_agrees hP mu hmu bstar c hc htr B t₀ v₀ cmin hv₀ hcmin hv₀c
      ⟨wT, fun s w hw D hD v l => hterm' s w hw D hD v l⟩ s
    exact ⟨w₀, fun w hw v hs => h w hw v hs⟩
  obtain ⟨l₁, hl₁⟩ := crank_read_translates hP hmu bstar c hc htr hcmin hv₀ hv₀c J
  refine ⟨max wT l₁, fun s w hw M₁ hM v => ?_⟩
  have hwT' : wT ≤ w := (le_max_left _ _).trans hw
  have hA31 : 1 ≤ cTermA3 β s := Nat.one_le_iff_ne_zero.mpr (by unfold cTermA3; positivity)
  have hl₁A : l₁ ≤ cTermA3 β s * w :=
    ((le_max_right _ _).trans hw).trans (Nat.le_mul_of_pos_left w hA31)
  have main : ∀ l : ℕ, cTermA3 β s * w ≤ l → l + B.J₀ ≤ cTermR β s w →
      cTermMarkerTest B M₁ (cTermR β s w) l (cTermPt β c M₁ (cTermR β s w) v) →
      RankTranslateReading mu bstar c J v l := by
    intro l hlA hlJ hmk
    obtain ⟨-, -, h1, h2, -⟩ := hterm' s w hwT' M₁ hM v l hlJ hmk
    exact hl₁ v l (hl₁A.trans hlA) h1 h2
  refine ⟨fun l hlA hlJ hmk => ⟨fun m => ?_, main l hlA hlJ hmk⟩, fun hne j hj hvj => ?_⟩
  · -- the lift
    obtain ⟨hY, hr, -⟩ := hterm' s w hwT' M₁ hM v l hlJ hmk
    set x := cTermPt β c M₁ (cTermR β s w) v with hx
    set n := cTermR β s w - l - B.J₀ with hn
    rw [res_int_eq_shift hM, res_chartRem_shift hM, res_boxVec_shift hM]
    refine ⟨⟨_, intSum_mem_adjoin (β := β) m (fun k => (k : ℕ) + (B.J₀ + n)), ?_⟩, hr⟩
    have e1 : ∑ k, ((boxVec M₁ B.P (Amul^[n] x) + AmulZ^[n] fun k => (M₁ : ℤ) * m k) k : ℝ) *
        β ^ (k : ℕ) = ∑ k, (boxVec M₁ B.P (Amul^[n] x) k : ℝ) * β ^ (k : ℕ) +
          β ^ n * ((M₁ : ℝ) * ∑ k, (m k : ℝ) * β ^ (k : ℕ)) := by
      have h := res_phys_AmulZ_iter (β := β) (fun k => (M₁ : ℤ) * m k) n
      rw [Finset.mul_sum (s := Finset.univ) (a := (M₁ : ℝ))]
      have e : ∀ k, (M₁ : ℝ) * ((m k : ℝ) * β ^ (k : ℕ)) =
          (((M₁ : ℤ) * m k : ℤ) : ℝ) * β ^ (k : ℕ) := fun k => by push_cast; ring
      simp only [e]
      rw [← h, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply]; push_cast; ring
    have e2 : ∑ k, (m k : ℝ) * β ^ ((k : ℕ) + (B.J₀ + n)) =
        β ^ B.J₀ * (β ^ n * ∑ k, (m k : ℝ) * β ^ (k : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_add, pow_add]; ring
    rw [hY, e1, e2]
    ring
  · -- the differences
    set x := cTermPt β c M₁ (cTermR β s w) v with hx
    obtain ⟨hlA, hlJ, hmk⟩ := rk_first_mem B M₁ s w x hne
    obtain ⟨-, hr, -⟩ := hterm' s w hwT' M₁ hM v _ hlJ hmk
    have hrem : resRem β B t₀ M₁ s w x = rh β ((v : ℝ) / c) (resFirst β B M₁ s w x) := by
      unfold resRem resChartPt
      rw [hr]
    obtain ⟨u, -, -, -, hall⟩ := main _ hlA hlJ hmk
    have h1 := (hall j hj hvj).2.2
    have h0 := (hall 0 (by simp) (by simp)).2.2
    rw [add_zero] at h0
    refine ⟨by rw [h1]; unfold rankShiftRead; rw [hrem], ?_⟩
    unfold rankShiftRead
    rw [hrem, ← h1, ← h0]
    ring

end GelfondSarnak.PisotResidues
