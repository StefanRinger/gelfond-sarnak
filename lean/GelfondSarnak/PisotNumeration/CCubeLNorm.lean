import GelfondSarnak.PisotNumeration.CCubeLFw

/-!
# The exact value of a contained change (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Their finite physical difference is
`Δ`: at a cut above all changes, the difference between the two physical formulas is a lattice
vector with all stable coordinates zero and must vanish. This uses `d ≥ 2`."

* `ccubeL_int_small`: an integer vector with bounded conjugates and sufficiently small physical
  value vanishes (finiteness of algebraic integers with bounded conjugates).
* `ccubeL_window_val`: if a coding `κ` of `p` and a coding `κ'` of `p + π(physPoint(−s))` have
  the same digits above `o` and on `[o + ℓ, o + ℓ + L)`, then the windows `I, I'` on
  `[o, o + ℓ)` satisfy `val I' − val I = β^{o+ℓ} s`, provided `β^{o+ℓ} s` is the physical value
  of an integer vector with bounded conjugates and `s + β^{−o}`, `β^{−L}` are small.
* `ccubeL_stable_small`: for an integer vector `c`, `π(physPoint(phys c))` is the projection of a
  vector whose coordinates are bounded by the conjugates of `c`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Integer vectors with bounded conjugates and small physical value vanish. -/
theorem ccubeL_int_small (B : ℝ) : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ c : Fin (dimP β) → ℤ,
    (∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (c k : ℝ))‖ ≤ B) →
    |phys β (fun k => (c k : ℝ))| < m₀ → c = 0 := by
  classical
  set R := max B 1 with hR
  have hfin := finite_bounded_coords (β := β) R
  set F := hfin.toFinset.filter (fun c => c ≠ 0) with hF
  have hpos : ∀ c ∈ F, 0 < |phys β (fun k => (c k : ℝ))| := by
    intro c hc
    rw [Finset.mem_filter] at hc
    refine abs_pos.2 fun h0 => hc.2 (int_coords_eq_zero c ?_)
    rw [← phys_intVec]; exact h0
  by_cases hne : F.Nonempty
  · obtain ⟨c₁, hc₁, hmin⟩ := F.exists_min_image (fun c => |phys β (fun k => (c k : ℝ))|) hne
    refine ⟨min 1 |phys β (fun k => (c₁ k : ℝ))|, lt_min one_pos (hpos c₁ hc₁), ?_⟩
    intro c hconj hphys
    by_contra hc
    have hmem : c ∈ F := by
      rw [hF, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨?_, fun σ hσ => ?_⟩, hc⟩
      · rw [← phys_intVec]
        exact (hphys.trans_le (min_le_left _ _)).le.trans (le_max_right _ _)
      · rw [← conjF_intVec]; exact (hconj σ hσ).trans (le_max_left _ _)
    have := hmin c hmem
    have := min_le_right 1 |phys β (fun k => (c₁ k : ℝ))|
    linarith
  · refine ⟨1, one_pos, fun c hconj hphys => ?_⟩
    by_contra hc
    apply hne
    refine ⟨c, ?_⟩
    rw [hF, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨?_, fun σ hσ => ?_⟩, hc⟩
    · rw [← phys_intVec]; exact hphys.le.trans (le_max_right _ _)
    · rw [← conjF_intVec]; exact (hconj σ hσ).trans (le_max_left _ _)

variable (β) in
/-- The bound `∑_σ |⌊β⌋ (1 − |σβ|)^{−1}|` for the conjugates of lifts of codings. -/
def ccubeLBc : ℝ := ∑ σ : Emb β, |(⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹|

theorem ccubeL_conj_le_Bc {q : CTorV β} {n : ℕ} (κ : CTorCoding β q n) (σ : Emb β)
    (hσ : σ ≠ realEmb β) : ‖conjF β σ κ.lift‖ ≤ ccubeLBc β :=
  (κ.conj_le σ hσ).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun σ : Emb β => |(⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)))

theorem ccubeL_conjF_sub (σ : Emb β) (l m : Fin (dimP β) → ℝ) :
    conjF β σ (l - m) = conjF β σ l - conjF β σ m := by
  have := conjF_add (β := β) σ (l - m) m
  rw [sub_add_cancel] at this
  rw [this]; ring

/-- Paper: c:cube (the exact value of a contained change). -/
theorem ccubeL_window_val (hP : IsPisot β) {p : CTorV β} {s : ℝ} {n o ℓ L : ℕ}
    (hs : 0 ≤ s) (κ : CTorCoding β p n) (κ' : CTorCoding β (p + ctorProj (physPoint β (-s))) n)
    (htop : κ'.word.take o = κ.word.take o)
    (hbot : (κ'.word.drop (o + ℓ)).take L = (κ.word.drop (o + ℓ)).take L)
    (hn : o + ℓ + L ≤ n) (cs : Fin (dimP β) → ℤ)
    (hcs : phys β (fun k => (cs k : ℝ)) = β ^ (o + ℓ) * s) (Bs : ℝ)
    (hBs : ∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (cs k : ℝ))‖ ≤ Bs)
    (m₁ m₂ : ℝ)
    (hm₁ : ∀ c : Fin (dimP β) → ℤ,
      (∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (c k : ℝ))‖ ≤ 2 * ccubeLBc β) →
      |phys β (fun k => (c k : ℝ))| < m₁ → c = 0)
    (hm₂ : ∀ c : Fin (dimP β) → ℤ,
      (∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (c k : ℝ))‖ ≤ 2 * ccubeLBc β + Bs) →
      |phys β (fun k => (c k : ℝ))| < m₂ → c = 0)
    (hsm₁ : s + 1 / β ^ o < m₁) (hsm₂ : 1 / β ^ L < m₂) :
    hornerR β ((κ'.word.drop o).take ℓ) - hornerR β ((κ.word.drop o).take ℓ) =
      β ^ (o + ℓ) * s := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  -- the lattice vector between the lifts
  have hproj : ctorProj κ'.lift = ctorProj (κ.lift + physPoint β (-s)) := by
    rw [κ'.proj_lift, ctorProj_add, κ.proj_lift]
  obtain ⟨lam, hlam⟩ := ctorProj_eq_iff.1 hproj
  -- remainders at the cut `o`
  obtain ⟨hid, h0, hc1⟩ := κ.rem_at hβ0 (j := o) (by omega)
  obtain ⟨hid', h0', hc1'⟩ := κ'.rem_at hβ0 (j := o) (by omega)
  have hcb : capAfter β 1 (κ.word.take o) ≤ 1 := by
    have hl := κ.legal_word
    rw [← List.take_append_drop o κ.word, Legal, legalFrom_append] at hl
    exact ctorTor_capAfter_le_one hβ0.le hl.1
  have hcb' : capAfter β 1 (κ'.word.take o) ≤ 1 := by
    have hl := κ'.legal_word
    rw [← List.take_append_drop o κ'.word, Legal, legalFrom_append] at hl
    exact ctorTor_capAfter_le_one hβ0.le hl.1
  have hphys_lift : phys β κ'.lift = phys β κ.lift - s + phys β (fun k => (lam k : ℝ)) := by
    rw [hlam, phys_add, phys_add, phys_physPoint]; ring
  have hlam0 : lam = 0 := by
    refine hm₁ lam (fun σ hσ => ?_) ?_
    · have e : (fun k => (lam k : ℝ)) = κ'.lift - (κ.lift + physPoint β (-s)) := by
        rw [hlam]; abel
      rw [e, ccubeL_conjF_sub, conjF_add, conjF_physPoint σ hσ, add_zero]
      have b1 := ccubeL_conj_le_Bc κ' σ hσ
      have b2 := ccubeL_conj_le_Bc κ σ hσ
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [htop] at hid'
      have hpo : 0 < β ^ o := pow_pos hβ0 _
      have e1 : β ^ o * (phys β (fun k => (lam k : ℝ)) - s) =
          -phys β (κ.liftAt o) - -phys β (κ'.liftAt o) := by
        rw [hid, hid', hphys_lift]; ring
      have e2 : |phys β (fun k => (lam k : ℝ)) - s| ≤ 1 / β ^ o := by
        rw [le_div_iff₀ hpo, mul_comm, ← abs_of_pos hpo, ← abs_mul, e1, abs_le]
        constructor <;> linarith
      have e3 : |phys β (fun k => (lam k : ℝ))| ≤ s + 1 / β ^ o := by
        have := abs_sub_abs_le_abs_sub (phys β (fun k => (lam k : ℝ))) s
        rw [abs_of_nonneg hs] at this; linarith
      linarith
  subst hlam0
  have hlift : κ'.lift = κ.lift + physPoint β (-s) := by
    rw [hlam]; funext k; simp
  -- the remainders at the cuts `o + ℓ` and `o + ℓ + L`
  set j₁ := o + ℓ with hj₁
  obtain ⟨hidA, -, -⟩ := κ.rem_at hβ0 (j := j₁ + L) hn
  obtain ⟨hidA', -, -⟩ := κ'.rem_at hβ0 (j := j₁ + L) hn
  obtain ⟨κ₁, hκ₁l, -⟩ := CTorCoding.restrict' hP (j := j₁ + L) (k := n - (j₁ + L)) (by omega) κ
  obtain ⟨κ₁', hκ₁'l, -⟩ := CTorCoding.restrict' hP (j := j₁ + L) (k := n - (j₁ + L))
    (by omega) κ'
  have hr0 := κ₁.phys_nonpos
  have hr1 := κ₁.neg_phys_le_one
  have hr0' := κ₁'.phys_nonpos
  have hr1' := κ₁'.neg_phys_le_one
  rw [hκ₁l] at hr0 hr1
  rw [hκ₁'l] at hr0' hr1'
  -- the splitting of the words
  have hsplit : ∀ w : List ℕ, w.take (j₁ + L) = w.take j₁ ++ (w.drop j₁).take L := by
    intro w
    rw [List.take_add]
  have hsplit2 : ∀ w : List ℕ, w.take j₁ = w.take o ++ (w.drop o).take ℓ := by
    intro w; rw [hj₁, List.take_add]
  have hlenA : ∀ w : List ℕ, n ≤ w.length → ((w.drop j₁).take L).length = L := by
    intro w hw; simp; omega
  have hlenB : ∀ w : List ℕ, n ≤ w.length → ((w.drop o).take ℓ).length = ℓ := by
    intro w hw; simp; omega
  have hκlen : n ≤ κ.word.length := κ.length_word.ge
  have hκlen' : n ≤ κ'.word.length := κ'.length_word.ge
  set I := (κ.word.drop o).take ℓ with hI
  set I' := (κ'.word.drop o).take ℓ with hI'
  set T := κ.word.take o with hT
  set Bt := (κ.word.drop j₁).take L with hBt
  have hHA : hornerR β (κ.word.take (j₁ + L)) = (hornerR β T * β ^ ℓ + hornerR β I) * β ^ L +
      hornerR β Bt := by
    rw [hsplit, hornerR_append', hlenA _ hκlen, hsplit2, hornerR_append', hlenB _ hκlen]
  have hHA' : hornerR β (κ'.word.take (j₁ + L)) =
      (hornerR β T * β ^ ℓ + hornerR β I') * β ^ L + hornerR β Bt := by
    rw [hsplit, hornerR_append', hlenA _ hκlen', hsplit2, hornerR_append', hlenB _ hκlen', htop,
      hbot]
  -- the integer vector of the window difference
  obtain ⟨cI, hcI⟩ := ctorTor_vec_hornerK (β := β) I
  obtain ⟨cI', hcI'⟩ := ctorTor_vec_hornerK (β := β) I'
  set Z : Fin (dimP β) → ℤ := cI' - cI - cs with hZ
  have hZphys : phys β (fun k => (Z k : ℝ)) =
      hornerR β I' - hornerR β I - β ^ j₁ * s := by
    have e : (fun k => (Z k : ℝ)) = ctorVec β (hornerK β I') - ctorVec β (hornerK β I) -
        fun k => (cs k : ℝ) := by
      rw [hcI', hcI]; funext k; simp [hZ]
    rw [e, phys_sub, phys_sub, ctorTor_phys_vec_hornerK, ctorTor_phys_vec_hornerK, hcs]
  have hZ0 : Z = 0 := by
    refine hm₂ Z (fun σ hσ => ?_) ?_
    · -- conjugates via the lifts at the cut `j₁`
      obtain ⟨κ₂, hκ₂l, -⟩ := CTorCoding.restrict' hP (j := j₁) (k := n - j₁) (by omega) κ
      obtain ⟨κ₂', hκ₂'l, -⟩ := CTorCoding.restrict' hP (j := j₁) (k := n - j₁) (by omega) κ'
      have b1 := ccubeL_conj_le_Bc κ₂ σ hσ
      have b2 := ccubeL_conj_le_Bc κ₂' σ hσ
      rw [hκ₂l, κ.conjF_liftAt] at b1
      rw [hκ₂'l, κ'.conjF_liftAt, hlift, conjF_add, conjF_physPoint σ hσ, add_zero] at b2
      have e : conjF β σ (fun k => (Z k : ℝ)) =
          (σ (gen β) ^ j₁ * conjF β σ κ.lift + σ (hornerK β (κ'.word.take j₁))) -
          (σ (gen β) ^ j₁ * conjF β σ κ.lift + σ (hornerK β (κ.word.take j₁))) -
          conjF β σ (fun k => (cs k : ℝ)) := by
        have e' : (fun k => (Z k : ℝ)) = ctorVec β (hornerK β I') - ctorVec β (hornerK β I) -
            fun k => (cs k : ℝ) := by
          rw [hcI', hcI]; funext k; simp [hZ]
        rw [e', ccubeL_conjF_sub, ccubeL_conjF_sub, ctorTor_conjF_vec_hornerK,
          ctorTor_conjF_vec_hornerK]
        rw [hsplit2 κ'.word, hsplit2 κ.word, htop]
        rw [← hT, ← hI, ← hI']
        simp only [emb_hornerK, List.foldl_append]
        rw [ctorTor_foldl_shift (σ (gen β)) I (List.foldl (fun (a : ℂ) (d : ℕ) => σ (gen β) * a + (d : ℂ)) 0 T),
          ctorTor_foldl_shift (σ (gen β)) I' (List.foldl (fun (a : ℂ) (d : ℕ) => σ (gen β) * a + (d : ℂ)) 0 T),
          hlenB _ hκlen, hlenB _ hκlen']
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have b3 := hBs σ hσ
      have b4 := norm_sub_le (σ (gen β) ^ j₁ * conjF β σ κ.lift +
        σ (hornerK β (κ'.word.take j₁))) (σ (gen β) ^ j₁ * conjF β σ κ.lift +
        σ (hornerK β (κ.word.take j₁)))
      linarith
    · rw [hZphys]
      have hpL : 0 < β ^ L := pow_pos hβ0 _
      have e1 : β ^ L * (hornerR β I' - hornerR β I - β ^ j₁ * s) =
          -phys β (κ.liftAt (j₁ + L)) - -phys β (κ'.liftAt (j₁ + L)) := by
        rw [hidA, hidA', hHA, hHA', hlift, phys_add, phys_physPoint, pow_add]; ring
      rw [div_lt_iff₀ hpL] at hsm₂
      have e2 : |hornerR β I' - hornerR β I - β ^ j₁ * s| * β ^ L ≤ 1 := by
        rw [mul_comm, ← abs_of_pos hpL, ← abs_mul, e1, abs_le]
        constructor <;> linarith
      by_contra hge
      push Not at hge
      nlinarith
  have := hZphys
  rw [hZ0] at this
  simp only [Pi.zero_apply, Int.cast_zero] at this
  have h0 : phys β (fun _ => (0 : ℝ)) = 0 := by simp [phys]
  rw [h0] at this
  linarith

end GelfondSarnak.PisotNumeration
