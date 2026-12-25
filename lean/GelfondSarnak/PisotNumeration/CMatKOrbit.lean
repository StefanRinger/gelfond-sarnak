import GelfondSarnak.PisotNumeration.CMatKDom

/-!
# Cycling through the classes (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "With offsets and directions
fixed, cycling through a class is piecewise translation of the Haar base by the common physical
displacement. The maps preserve Haar measure and commute at distinct centres."

At a regular base `x`, a move `m` of the class members translates every factor point by the
common displacement; at each factor point this is the set of window changes of the active
centres (`cmatK_orbit_pt`). Hence the positions move exactly (`cmatK_orbit`, `CMatCycGood`) and
the digits of the moved factor points are the old digits with the windows of the active centres
replaced by the patterns of the new states (`cmatKDig`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

section Defs

variable {ι St : Type} {κ : ι → Type} {N : ℕ}

open Classical in
/-- The active centres at `x`. -/
def cmatKAct (n : ℕ) (pt : CTorV β → ι → CTorV β) (C : (i : ι) → κ i → CMatKCnd St)
    (b : Fin N → ℕ) (x : CTorV β) : Finset (Fin N) :=
  Finset.univ.filter fun v => ∃ s, CMatKDom n (pt x) C (b v) s

/-- The changes of the factor `i` under the move `m`. -/
def cmatKCh [Inhabited St] [Fintype St] (n : ℕ) (pt : CTorV β → ι → CTorV β)
    (C : (i : ι) → κ i → CMatKCnd St) (b : Fin N → ℕ) (x : CTorV β)
    (m : Fin N → Fin (Fintype.card St)) (i : ι) (p : Fin N × κ i) : ℕ × List ℕ × List ℕ :=
  (b p.1 + (cmatKWit n pt C b x i p.2 p.1).1,
    (cmatKWit n pt C b x i p.2 p.1).2 (cmatKCur n pt C b p.1 x),
    (cmatKWit n pt C b x i p.2 p.1).2 (cmatKNext n pt C b x m p.1))

/-- The window of the condition `p.2` of the factor `i` at the centre `p.1`. -/
def cmatKWin [Inhabited St] (n : ℕ) (pt : CTorV β → ι → CTorV β)
    (C : (i : ι) → κ i → CMatKCnd St) (b : Fin N → ℕ) (x : CTorV β) (i : ι)
    (p : Fin N × κ i) : ℕ × List ℕ × List ℕ :=
  (b p.1 + (cmatKWit n pt C b x i p.2 p.1).1,
    (cmatKWit n pt C b x i p.2 p.1).2 (cmatKCur n pt C b p.1 x), [])

open Classical in
/-- The digits of the factor `i` when the active centres are in the states `σ`. -/
def cmatKDig [Inhabited St] (n : ℕ) (pt : CTorV β → ι → CTorV β)
    (C : (i : ι) → κ i → CMatKCnd St) (b : Fin N → ℕ) (x : CTorV β) (i : ι)
    (σ : Fin N → St) (q : ℕ) : ℕ :=
  if h : ∃ p : Fin N × κ i, p.1 ∈ cmatKAct n pt C b x ∧ CMatKIn (cmatKWin n pt C b x i p) q then
    ccubeAt ((cmatKWit n pt C b x i h.choose.2 h.choose.1).2 (σ h.choose.1))
      (q - (b h.choose.1 + (cmatKWit n pt C b x i h.choose.2 h.choose.1).1))
  else ccubeDig (ccubeWords n (pt x i)) q

end Defs

section Orbit

variable {ι St : Type} {κ : ι → Type} {N n W len : ℕ}
  {pt : CTorV β → ι → CTorV β} {C : (i : ι) → κ i → CMatKCnd St} {b : Fin N → ℕ}
  {D : St → ℝ}

theorem cmatK_mem_act {x : CTorV β} {v : Fin N} :
    v ∈ cmatKAct n pt C b x ↔ ∃ s, CMatKDom n (pt x) C (b v) s := by
  classical
  unfold cmatKAct
  simp

/-- The window of an active condition is valid. -/
theorem cmatK_wit_valid [Inhabited St] [∀ i, Fintype (κ i)] (hC : CMatKSpecOK β len D C) {x : CTorV β} {v : Fin N}
    (hv : v ∈ cmatKAct n pt C b x) (i : ι) (k : κ i) :
    let a := cmatKWit n pt C b x i k v
    (∀ s, CCubeGuarded β (a.2 s)) ∧ (∀ s s', (a.2 s').length = (a.2 s).length) ∧
      (∀ s, (C i k).lo ≤ a.1 ∧ a.1 + (a.2 s).length ≤ (C i k).hi) ∧ (C i k).hi ≤ len ∧
      ∀ s s', ccubeKDelta β (a.1, a.2 s, a.2 s') = (C i k).disp s' - (C i k).disp s := by
  intro a
  have ha := (cmatK_wit_spec (cmatK_mem_act.1 hv) i k).1
  obtain ⟨h1, h2, h3, h4⟩ := (hC i).1 k |>.1 a ha
  exact ⟨h1, h2, h3, ((hC i).1 k).2, h4⟩

/-- The shift of the changes of one factor. -/
theorem cmatK_ch_sum [Fintype St] [Inhabited St] [∀ i, Fintype (κ i)] (hP : IsPisot β) (hC : CMatKSpecOK β len D C) (x : CTorV β)
    (m : Fin N → Fin (Fintype.card St)) (i : ι) :
    ∑ p ∈ cmatKAct n pt C b x ×ˢ (Finset.univ : Finset (κ i)),
        ccubeKDelta β (cmatKCh n pt C b x m i p) =
      ∑ v ∈ cmatKAct n pt C b x,
        (D (cmatKNext n pt C b x m v) - D (cmatKCur n pt C b v x)) / β ^ b v := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun v hv => ?_
  have e : ∀ k : κ i, ccubeKDelta β (cmatKCh n pt C b x m i (v, k)) =
      ((C i k).disp (cmatKNext n pt C b x m v) - (C i k).disp (cmatKCur n pt C b v x)) /
        β ^ b v := by
    intro k
    have h := ccubeL_delta_sh hβ0 (b v) ((cmatKWit n pt C b x i k v).1,
      (cmatKWit n pt C b x i k v).2 (cmatKCur n pt C b v x),
      (cmatKWit n pt C b x i k v).2 (cmatKNext n pt C b x m v))
    rw [(cmatK_wit_valid hC hv i k).2.2.2.2] at h
    exact h
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_div, Finset.sum_sub_distrib,
    (hC i).2.2, (hC i).2.2]

/-- The moved base. -/
theorem cmatK_shift_eq [Fintype St] [Inhabited St] (x : CTorV β) (m : Fin N → Fin (Fintype.card St)) :
    cmatShift (cmatKT (β := β) D b) (cmatKPos n pt C b) x m =
      x + ctorProj (physPoint β (-∑ v ∈ cmatKAct n pt C b x,
        (D (cmatKNext n pt C b x m v) - D (cmatKCur n pt C b v x)) / β ^ b v)) := by
  classical
  unfold cmatShift
  congr 1
  rw [Finset.sum_congr rfl fun v _ => cmatK_disp_eq D (n := n) (pt := pt) (C := C) (b := b)
    (x := x) m v]
  have e : ∀ v, (if ∃ s, CMatKDom n (pt x) C (b v) s then
      ctorProj (physPoint β (-((D (cmatKNext n pt C b x m v) - D (cmatKCur n pt C b v x)) /
        β ^ b v))) else 0) =
      if v ∈ cmatKAct n pt C b x then ccubeKLine (β := β)
        (-((D (cmatKNext n pt C b x m v) - D (cmatKCur n pt C b v x)) / β ^ b v)) else 0 := by
    intro v
    by_cases h : ∃ s, CMatKDom n (pt x) C (b v) s
    · rw [ite_eq_left h, ite_eq_left (cmatK_mem_act.2 h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (cmatK_mem_act.1 h'))]
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_ite_mem, Finset.univ_inter]
  change _ = ccubeKLine (β := β) _
  rw [← Finset.sum_neg_distrib, map_sum]

theorem cmatK_ccubeAt_drop {w : List ℕ} {k q : ℕ} (hq : k ≤ q) :
    ccubeAt w q = ccubeAt (w.drop k) (q - k) := by
  unfold ccubeAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

/-- The common digits of a point read below a marker. -/
theorem cmatK_dig_common (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {m n' : ℕ} {z : CTorV β}
    {yy : Fin (dimP β) → ℝ} (hyy : yy ∈ ctorBox a (ε / 2)) (hzy : (ctorA β)^[m] z = ctorProj yy)
    (hgen : (betaMap β)^[n'] (ccubeKRem β J₀ c₀ yy) ≠ 0) :
    ∀ w ∈ ccubeWords (m + J₀ + n') z, ∀ q, m + J₀ ≤ q → q < m + J₀ + n' →
      ccubeAt w q = ccubeDig (ccubeWords (m + J₀ + n') z) q := by
  have hybig : yy ∈ ctorBox a ε := fun i => by
    have := hyy i; have : 0 < ε := by linarith [abs_nonneg (yy i - a i)]
    linarith
  have hread : ∀ w ∈ ccubeWords (m + J₀ + n') z,
      w.drop (m + J₀) = ccubeGreedy β n' (ccubeKRem β J₀ c₀ yy) := by
    rintro w ⟨κ, rfl⟩
    exact ccubeK_marker_reads hP hmark hybig hzy
      (fun j _ h2 => ccubeK_iterate_ne_zero hgen j h2) κ
  intro w hw q hq1 _
  refine (ccubeDig_eq (ccubeK_codings_exist hP _ z) fun w' hw' => ?_).symm
  rw [cmatK_ccubeAt_drop hq1, hread w' hw', cmatK_ccubeAt_drop hq1, hread w hw]

/-- Paper: c:matrix-cube (a factor point under a class move): the windows of the active centres
carry the patterns of the new states, places of the inactive bands are unchanged, and the digits
are `cmatKDig` of the new states. -/
theorem cmatK_orbit_pt [Fintype St] [Inhabited St] [∀ i, Fintype (κ i)] (hP : IsPisot β)
    {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ} {c₀ : Fin (dimP β) → ℤ}
    (hmark : CCubeKMarker β J₀ a ε c₀) (hbW : ∀ v, W ≤ b v) (hbn : ∀ v, b v + len ≤ n)
    (hbd : ∀ v v', v ≠ v' → b v + len ≤ b v' ∨ b v' + len ≤ b v)
    {Dab : ℝ} (hDab : ∀ s s', |D s' - D s| ≤ Dab)
    (hC : CMatKSpecOK β len D C) (hpt : ∀ x t i, pt (x + t) i = pt x i + t)
    {x : CTorV β} (hreg : CMatKReg β J₀ a ε c₀ n W (∑ v, Dab / β ^ b v) (pt x))
    (m : Fin N → Fin (Fintype.card St)) (i : ι) :
    (∀ v ∈ cmatKAct n pt C b x, ∀ k, ∀ w ∈ ccubeWords n
        (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos n pt C b) x m) i),
        CCubeHas (b v + (cmatKWit n pt C b x i k v).1)
          ((cmatKWit n pt C b x i k v).2 (cmatKNext n pt C b x m v)) w) ∧
    (∀ v ∉ cmatKAct n pt C b x, ∀ (q : ℕ) (Q : List ℕ), b v ≤ q → q + Q.length ≤ b v + len →
      ((∀ w ∈ ccubeWords n (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos n pt C b) x m) i),
          CCubeHas q Q w) ↔ ∀ w ∈ ccubeWords n (pt x i), CCubeHas q Q w)) ∧
    ∀ w ∈ ccubeWords n (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos n pt C b) x m) i),
      ∀ q, W ≤ q → q < n → ccubeAt w q = cmatKDig n pt C b x i (cmatKNext n pt C b x m) q := by
  classical
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨mi, yy, hmW, hWn, hyy, hzy, hgen, hsm⟩ := hreg i
  set S := cmatKAct n pt C b x ×ˢ (Finset.univ : Finset (κ i)) with hS
  set E := cmatKCh n pt C b x m i with hEd
  have hsum := cmatK_ch_sum (n := n) (pt := pt) (b := b) hP hC x m i
  have hmove : pt (cmatShift (cmatKT (β := β) D b) (cmatKPos n pt C b) x m) i =
      pt x i + ctorProj (physPoint β (-∑ p ∈ S, ccubeKDelta β (E p))) := by
    rw [cmatK_shift_eq, hpt, hsum]
  have hn : mi + J₀ + (n - (mi + J₀)) = n := by omega
  have hmemS : ∀ p ∈ S, p.1 ∈ cmatKAct n pt C b x := fun p hp => (Finset.mem_product.1 hp).1
  have hE : ∀ p ∈ S, CCubeKChange β (mi + J₀ + (n - (mi + J₀))) (E p) ∧ mi + J₀ ≤ (E p).1 ∧
      ∀ w ∈ ccubeWords (mi + J₀ + (n - (mi + J₀))) (pt x i), CCubeHas (E p).1 (E p).2.1 w := by
    intro p hp
    rw [hn]
    have hv := hmemS p hp
    obtain ⟨g1, g2, g3, g4, -⟩ := cmatK_wit_valid hC hv i p.2
    have hb := hbn p.1
    have hbw := hbW p.1
    have h3 := g3 (cmatKCur n pt C b p.1 x)
    refine ⟨⟨g1 _, g1 _, g2 _ _, ?_⟩, ?_, (cmatK_wit_spec (cmatK_mem_act.1 hv) i p.2).2⟩
    · simp only [hEd, cmatKCh]; omega
    · simp only [hEd, cmatKCh]; omega
  have hdisj : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' →
      CCubeKDisj (E p).1 (E p).2.1 (E p').1 (E p').2.1 := by
    intro p hp p' hp' hpp
    obtain ⟨v, k⟩ := p
    obtain ⟨v', k'⟩ := p'
    obtain ⟨-, -, g3, g4, -⟩ := cmatK_wit_valid hC (hmemS _ hp) i k
    obtain ⟨-, -, g3', g4', -⟩ := cmatK_wit_valid hC (hmemS _ hp') i k'
    have h3 := g3 (cmatKCur n pt C b v x)
    have h3' := g3' (cmatKCur n pt C b v' x)
    dsimp only at h3 h3' g4 g4'
    simp only [hEd, cmatKCh, CCubeKDisj]
    by_cases hv : v = v'
    · subst hv
      have hk : k ≠ k' := fun hk => hpp (by rw [hk])
      rcases (hC i).2.1 k k' hk with h | h
      · left; omega
      · right; omega
    · rcases hbd v v' hv with h | h
      · left; omega
      · right; omega
  have hDab0 : 0 ≤ Dab := le_trans (abs_nonneg _) (hDab default default)
  have hsmall : ∀ k, |physPoint β (-(β ^ mi * ∑ p ∈ S, ccubeKDelta β (E p))) k| < ε / 2 := by
    intro k
    rw [hsum]
    have hX : |∑ v ∈ cmatKAct n pt C b x,
        (D (cmatKNext n pt C b x m v) - D (cmatKCur n pt C b v x)) / β ^ b v| ≤
        ∑ v, Dab / β ^ b v := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun v _ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun v _ _ => div_nonneg hDab0 (pow_pos hβ0 _).le)
      rw [abs_div, abs_of_pos (pow_pos hβ0 _)]
      exact div_le_div_of_nonneg_right (hDab _ _) (pow_pos hβ0 _).le
    have h1 := hsm k
    simp only [physPoint]
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (pow_pos hβ0 _)]
    calc β ^ mi * |∑ v ∈ cmatKAct n pt C b x,
          (D (cmatKNext n pt C b x m v) - D (cmatKCur n pt C b v x)) / β ^ b v| * |eta β k|
        ≤ β ^ mi * (∑ v, Dab / β ^ b v) * |eta β k| := by gcongr
      _ < ε / 2 := h1
  have hd := cmatK_dig_common hP hmark hyy hzy hgen
  have O := cmatK_vertex_orbit_gen hP hmark hyy hzy hgen S E hE hdisj hsmall
  have Dg := cmatK_move_dig_gen hP hmark hyy hzy hgen S E hE hdisj hsmall hd
  rw [hn, ← hmove] at O Dg
  refine ⟨fun v hv k w hw => ?_, fun v hv q Q hq1 hq2 => ?_, fun w hw q hq1 hq2 => ?_⟩
  · exact O.1 (v, k) (Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩) w hw
  · refine O.2 q Q (by have := hbW v; omega) (by have := hbn v; omega) fun p hp => ?_
    have hpv : p.1 ≠ v := fun h => hv (h ▸ hmemS p hp)
    obtain ⟨-, -, g3, g4, -⟩ := cmatK_wit_valid hC (hmemS p hp) i p.2
    have h3 := g3 (cmatKCur n pt C b p.1 x)
    simp only [hEd, cmatKCh, CCubeKDisj]
    rcases hbd p.1 v hpv with h | h
    · left; omega
    · right; omega
  · obtain ⟨hin, hout⟩ := Dg w hw q (by omega) hq2
    unfold cmatKDig
    split_ifs with h
    · exact hin h.choose (Finset.mem_product.2 ⟨h.choose_spec.1, Finset.mem_univ _⟩)
        h.choose_spec.2
    · rw [hout fun p hp hpq => h ⟨p, hmemS p hp, hpq⟩]

/-- Paper: c:matrix-cube (cycling through the classes moves the positions exactly). -/
theorem cmatK_orbit [Fintype St] [Inhabited St] [∀ i, Fintype (κ i)] (hP : IsPisot β)
    {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ} {c₀ : Fin (dimP β) → ℤ}
    (hmark : CCubeKMarker β J₀ a ε c₀) (hbW : ∀ v, W ≤ b v) (hbn : ∀ v, b v + len ≤ n)
    (hbd : ∀ v v', v ≠ v' → b v + len ≤ b v' ∨ b v' + len ≤ b v)
    {Dab : ℝ} (hDab : ∀ s s', |D s' - D s| ≤ Dab)
    (hC : CMatKSpecOK β len D C) (hpt : ∀ x t i, pt (x + t) i = pt x i + t)
    (huniq : ∀ q v s s', CMatKDom n (pt q) C (b v) s → CMatKDom n (pt q) C (b v) s' → s = s')
    {x : CTorV β} (hreg : CMatKReg β J₀ a ε c₀ n W (∑ v, Dab / β ^ b v) (pt x)) :
    CMatCycGood (cmatKT (β := β) D b) (cmatKPos n pt C b) x := by
  intro m v
  have hO := fun i => cmatK_orbit_pt hP hmark hbW hbn hbd hDab hC hpt hreg m i
  by_cases hv : v ∈ cmatKAct n pt C b x
  · have hdom : CMatKDom n (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos n pt C b) x m)) C
        (b v) (cmatKNext n pt C b x m v) := fun i k =>
      ⟨cmatKWit n pt C b x i k v, (cmatK_wit_spec (cmatK_mem_act.1 hv) i k).1,
        (hO i).1 v hv k⟩
    rw [cmatK_pos_of_dom huniq hdom, cmatK_pos_active (cmatK_mem_act.1 hv)]
    simp [cmatKNext]
  · have h0 : ∀ s, ¬ CMatKDom n (pt x) C (b v) s := fun s hs => hv (cmatK_mem_act.2 ⟨s, hs⟩)
    have h1 : ∀ s, ¬ CMatKDom n
        (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos n pt C b) x m)) C (b v) s := by
      intro s hs
      refine h0 s fun i k => ?_
      obtain ⟨a', ha, hw⟩ := hs i k
      obtain ⟨-, -, g3, -⟩ := ((hC i).1 k).1 a' ha
      have g4 := ((hC i).1 k).2
      have := (g3 s).2
      exact ⟨a', ha, ((hO i).2.1 v hv (b v + a'.1) (a'.2 s) (by omega) (by omega)).1 hw⟩
    rw [cmatK_pos_none h1, cmatK_pos_none h0]
    rfl

end Orbit

end GelfondSarnak.PisotNumeration
