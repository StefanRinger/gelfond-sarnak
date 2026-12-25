import GelfondSarnak.PisotNumeration.CMatKOrbit

/-!
# The band words of a moved factor point (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "the window word of every
factor is `L · P_0(m_0) ⋯ P_{N−1}(m_{N−1}) · H` with the stage words `P_v` of the centres."

The canonical word on `[W, 2W)` of a moved factor point splits (low first) into the lower word
`L` below the bands, the band words of the centres `v = 0, …, N−1` (band `v` at the top
`top + (N−1−v)·len`) and the upper word `H` (`cmatK_word_eq`). The band word of the member `k`
of the centre `v` is `cmatKP`; it depends only on the state of `v`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

/-- The high-first digits of `f` on `[p, p + ℓ)`. -/
def cmatKSegD (f : ℕ → ℕ) (p ℓ : ℕ) : List ℕ := (List.range ℓ).map fun j => f (p + j)

/-- The low-first letters of `f` on `[p, p + ℓ)`. -/
def cmatKLF (β : ℝ) (f : ℕ → ℕ) (p ℓ : ℕ) : List (Dig β) := cmatLetters β (cmatKSegD f p ℓ)

section Words

variable {β : ℝ}

theorem cmatK_segD_length (f : ℕ → ℕ) (p ℓ : ℕ) : (cmatKSegD f p ℓ).length = ℓ := by
  simp [cmatKSegD]

theorem cmatK_segD_add (f : ℕ → ℕ) (p ℓ₁ ℓ₂ : ℕ) :
    cmatKSegD f p (ℓ₁ + ℓ₂) = cmatKSegD f p ℓ₁ ++ cmatKSegD f (p + ℓ₁) ℓ₂ := by
  unfold cmatKSegD
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  congr 1
  omega

theorem cmatK_LF_add (f : ℕ → ℕ) (p ℓ₁ ℓ₂ : ℕ) :
    cmatKLF β f p (ℓ₁ + ℓ₂) = cmatKLF β f (p + ℓ₁) ℓ₂ ++ cmatKLF β f p ℓ₁ := by
  unfold cmatKLF cmatLetters toLetters
  rw [cmatK_segD_add, List.map_append, List.reverse_append]

theorem cmatK_segD_congr {f g : ℕ → ℕ} {p ℓ : ℕ} (h : ∀ j < ℓ, f (p + j) = g (p + j)) :
    cmatKSegD f p ℓ = cmatKSegD g p ℓ := by
  unfold cmatKSegD
  refine List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

theorem cmatK_LF_congr {f g : ℕ → ℕ} {p ℓ : ℕ} (h : ∀ j < ℓ, f (p + j) = g (p + j)) :
    cmatKLF β f p ℓ = cmatKLF β g p ℓ := by
  unfold cmatKLF; rw [cmatK_segD_congr h]

theorem cmatK_segD_pattern {f : ℕ → ℕ} {p : ℕ} {P : List ℕ}
    (h : ∀ j < P.length, f (p + j) = ccubeAt P j) : cmatKSegD f p P.length = P := by
  unfold cmatKSegD
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [h j h2]
  unfold ccubeAt
  rw [List.getD_eq_getElem _ _ h2]

theorem cmatK_LF_pattern {f : ℕ → ℕ} {p : ℕ} {P : List ℕ}
    (h : ∀ j < P.length, f (p + j) = ccubeAt P j) :
    cmatKLF β f p P.length = cmatLetters β P := by
  unfold cmatKLF; rw [cmatK_segD_pattern h]

/-- Three pieces of a word on `[p, p + ℓ)` cut at `u ≤ u'`. -/
theorem cmatK_LF_split3 (f : ℕ → ℕ) {p ℓ u u' : ℕ} (h1 : p ≤ u) (h2 : u ≤ u')
    (h3 : u' ≤ p + ℓ) :
    cmatKLF β f p ℓ =
      cmatKLF β f u' (p + ℓ - u') ++ cmatKLF β f u (u' - u) ++ cmatKLF β f p (u - p) := by
  have e1 : ℓ = (u - p) + ((u' - u) + (p + ℓ - u')) := by omega
  have e2 : p + (u - p) = u := by omega
  have e3 : u + (u' - u) = u' := by omega
  conv_lhs => rw [e1, cmatK_LF_add, cmatK_LF_add, e2, e3]

/-- The stack of contiguous bands. -/
theorem cmatK_stk_bands {n : ℕ} (f : ℕ → ℕ) (len : ℕ) :
    ∀ (N top : ℕ) (P : Fin N → Fin n → List (Dig β)) (m : Fin N → Fin n),
      (∀ v : Fin N, cmatKLF β f (top + (N - 1 - v) * len) len = P v (m v)) →
      cmatKLF β f top (N * len) = cmatStk N P m
  | 0, top, P, m, _ => by simp [cmatKLF, cmatKSegD, cmatLetters, toLetters, cmatStk]
  | N + 1, top, P, m, h => by
    rw [cmatStk, show (N + 1) * len = N * len + len by ring, cmatK_LF_add]
    congr 1
    · have := h 0
      simpa using this
    · refine cmatK_stk_bands f len N top (fun v => P v.succ) (fun v => m v.succ) fun v => ?_
      have := h v.succ
      rw [Fin.val_succ, show N + 1 - 1 - (v + 1) = N - 1 - v by omega] at this
      exact this

end Words

/-! ### The band words of a factor -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable {ι St : Type} {κ : ι → Type} {N n W len : ℕ}
  {pt : CTorV β → ι → CTorV β} {C : (i : ι) → κ i → CMatKCnd St} {b : Fin N → ℕ}
  {D : St → ℝ}

/-- The band word of the member `k` of the centre `v` for the factor `i`. -/
def cmatKP [Fintype St] [Inhabited St] (n : ℕ) (pt : CTorV β → ι → CTorV β)
    (C : (i : ι) → κ i → CMatKCnd St) (b : Fin N → ℕ) (len : ℕ) (x : CTorV β) (i : ι)
    (v : Fin N) (k : Fin (Fintype.card St)) : List (Dig β) :=
  cmatKLF β (cmatKDig n pt C b x i fun _ =>
    (Fintype.equivFin St).symm (Fintype.equivFin St (cmatKCur n pt C b v x) + k)) (b v) len

theorem cmatK_win_band [Inhabited St] [∀ i, Fintype (κ i)] (hC : CMatKSpecOK β len D C)
    {x : CTorV β} {i : ι} {p : Fin N × κ i} (hp : p.1 ∈ cmatKAct n pt C b x) {q : ℕ}
    (hq : CMatKIn (cmatKWin n pt C b x i p) q) : b p.1 ≤ q ∧ q < b p.1 + len := by
  obtain ⟨-, -, g3, g4, -⟩ := cmatK_wit_valid hC hp i p.2
  have := g3 (cmatKCur n pt C b p.1 x)
  unfold CMatKIn cmatKWin at hq
  simp only at hq
  omega

/-- On the band of `v` the digits depend only on the state of `v`. -/
theorem cmatK_dig_band [Inhabited St] [∀ i, Fintype (κ i)] (hC : CMatKSpecOK β len D C)
    (hbd : ∀ v v', v ≠ v' → b v + len ≤ b v' ∨ b v' + len ≤ b v) {x : CTorV β} {i : ι}
    {v : Fin N} {q : ℕ} (hq1 : b v ≤ q) (hq2 : q < b v + len) {σ σ' : Fin N → St}
    (hσ : σ v = σ' v) : cmatKDig n pt C b x i σ q = cmatKDig n pt C b x i σ' q := by
  classical
  unfold cmatKDig
  split_ifs with h
  · have hb := cmatK_win_band hC h.choose_spec.1 h.choose_spec.2
    have hv : h.choose.1 = v := by
      by_contra hne
      rcases hbd _ _ hne with h' | h' <;> omega
    rw [hv, hσ]
  · rfl

/-- Outside the bands of the active centres the digits are the old digits. -/
theorem cmatK_dig_out [Inhabited St] [∀ i, Fintype (κ i)] (hC : CMatKSpecOK β len D C)
    {x : CTorV β} {i : ι} {q : ℕ}
    (hq : ∀ v ∈ cmatKAct n pt C b x, ¬ (b v ≤ q ∧ q < b v + len)) (σ : Fin N → St) :
    cmatKDig n pt C b x i σ q = ccubeDig (ccubeWords n (pt x i)) q := by
  classical
  unfold cmatKDig
  rw [dite_eq_right]
  rintro ⟨p, hp, hpq⟩
  exact hq p.1 hp (cmatK_win_band hC hp hpq)

omit [Fact (IsIntegral ℤ β)] in
/-- Contiguous bands are disjoint and lie in `[top, top + N·len)`. -/
theorem cmatK_bands_disj {top : ℕ} (hb : ∀ v : Fin N, b v = top + (N - 1 - v) * len) :
    (∀ v, top ≤ b v ∧ b v + len ≤ top + N * len) ∧
      ∀ v v', v ≠ v' → b v + len ≤ b v' ∨ b v' + len ≤ b v := by
  refine ⟨fun v => ?_, fun v v' hvv => ?_⟩
  · have hv := v.isLt
    rw [hb v]
    refine ⟨by omega, ?_⟩
    have : (N - 1 - v + 1) * len ≤ N * len := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at this
    omega
  · have hv := v.isLt
    have hv' := v'.isLt
    have hne : (v : ℕ) ≠ v' := fun h => hvv (Fin.ext h)
    rw [hb v, hb v']
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · right
      have h1 : (N - 1 - v' + 1) * len ≤ (N - 1 - v) * len := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at h1
      omega
    · left
      have h1 : (N - 1 - v + 1) * len ≤ (N - 1 - v') * len := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at h1
      omega

/-- Paper: c:matrix-cube (the window word of a moved factor point is `L · stack · H`). -/
theorem cmatK_word_eq [Fintype St] [Inhabited St] [∀ i, Fintype (κ i)] (hP : IsPisot β)
    {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ} {c₀ : Fin (dimP β) → ℤ}
    (hmark : CCubeKMarker β J₀ a ε c₀) {top : ℕ}
    (hb : ∀ v : Fin N, b v = top + (N - 1 - v) * len) (hWt : W ≤ top)
    (htn : top + N * len ≤ 2 * W) {Dab : ℝ} (hDab : ∀ s s', |D s' - D s| ≤ Dab)
    (hC : CMatKSpecOK β len D C) (hpt : ∀ x t i, pt (x + t) i = pt x i + t)
    {x : CTorV β} (hreg : CMatKReg β J₀ a ε c₀ (2 * W) W (∑ v, Dab / β ^ b v) (pt x))
    (m : Fin N → Fin (Fintype.card St)) (i : ι) :
    cmatLetters β (cmatCan W
        (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos (2 * W) pt C b) x m) i)) =
      cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i))) (top + N * len)
          (2 * W - (top + N * len)) ++
        cmatStk N (cmatKP (2 * W) pt C b len x i) m ++
        cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i))) W (top - W) := by
  obtain ⟨hband, hbd⟩ := cmatK_bands_disj hb
  have hbW : ∀ v, W ≤ b v := fun v => le_trans hWt (hband v).1
  have hbn : ∀ v, b v + len ≤ 2 * W := fun v => le_trans (hband v).2 htn
  have hO := cmatK_orbit_pt hP hmark hbW hbn hbd hDab hC hpt hreg m i
  rw [cmatK_can_eq hP (le_refl W) rfl hO.2.2]
  change cmatKLF β (cmatKDig (2 * W) pt C b x i (cmatKNext (2 * W) pt C b x m)) W W = _
  rw [cmatK_LF_split3 (p := W) (ℓ := W) (u := top) (u' := top + N * len) _ hWt
    (Nat.le_add_right _ _) (by omega),
    show W + W - (top + N * len) = 2 * W - (top + N * len) by omega,
    show top + N * len - top = N * len by omega]
  have hout : ∀ q, (q < top ∨ top + N * len ≤ q) → ∀ σ : Fin N → St,
      cmatKDig (2 * W) pt C b x i σ q = ccubeDig (ccubeWords (2 * W) (pt x i)) q := by
    intro q hq σ
    refine cmatK_dig_out hC (fun v _ hv => ?_) σ
    have := hband v
    omega
  have h1 : cmatKLF β (cmatKDig (2 * W) pt C b x i (cmatKNext (2 * W) pt C b x m))
      (top + N * len) (2 * W - (top + N * len)) =
      cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i))) (top + N * len)
        (2 * W - (top + N * len)) :=
    cmatK_LF_congr fun j _ => hout _ (Or.inr (by omega)) _
  have h2 : cmatKLF β (cmatKDig (2 * W) pt C b x i (cmatKNext (2 * W) pt C b x m)) top
      (N * len) = cmatStk N (cmatKP (2 * W) pt C b len x i) m := by
    refine cmatK_stk_bands _ len N top _ m fun v => ?_
    unfold cmatKP
    rw [← hb v]
    refine cmatK_LF_congr fun j hj => ?_
    exact cmatK_dig_band hC hbd (by omega) (by omega) rfl
  have h3 : cmatKLF β (cmatKDig (2 * W) pt C b x i (cmatKNext (2 * W) pt C b x m)) W
      (top - W) = cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i))) W (top - W) := by
    refine cmatK_LF_congr fun j hj => hout _ (Or.inl ?_) _
    omega
  rw [h1, h2, h3]

end GelfondSarnak.PisotNumeration
