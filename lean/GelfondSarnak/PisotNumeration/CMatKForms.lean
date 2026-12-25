import GelfondSarnak.PisotNumeration.CMatKSpec
import GelfondSarnak.PisotNumeration.CMatKLayout

/-!
# The forms of the band words (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: at the reference vertex the stage
word is `f₁ · (reference word of the member) · f₂`; at every other vertex, for the slot `e`, it is
`Lo · A(a) · M₁ · R · M₂ · T(b) · Hi` with the `a`-window below a reset below the `τ`-window, and
it ends with a reset followed by a fixed word.

For the local data `L` at an active centre `v` and the band word
`cmatKBW … σ = cmatKLF (cmatKDig … σ) (b v) L.len`:
* `cmatK_ref_form`: the reference factor;
* `cmatK_top_form`: a nonreference factor ends with the top reset;
* `cmatK_slot_form`: a nonreference factor at the states `cmatKSt e a b`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {ne : ℕ}

/-! ### Dependence of the external patterns on the state -/

theorem cmatK_extC_top {L : CMatKLoc ne} {a : ℕ × (CMatKSt ne → List ℕ)}
    (ha : a ∈ (cmatKExtC L none).alts) (s : CMatKSt ne) : a.2 s = L.rhf := by
  classical
  simp only [cmatKExtC, Finset.mem_image] at ha
  obtain ⟨q, -, rfl⟩ := ha
  rfl

theorem cmatK_extC_mid {L : CMatKLoc ne} {e : Fin ne} {a : ℕ × (CMatKSt ne → List ℕ)}
    (ha : a ∈ (cmatKExtC L (some (e, 1))).alts) (s : CMatKSt ne) : a.2 s = L.rhf := by
  classical
  simp only [cmatKExtC, Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.mem_image] at ha
  obtain ⟨q, -, rfl⟩ := ha
  rfl

theorem cmatK_extC_T {L : CMatKLoc ne} {e : Fin ne} {a : ℕ × (CMatKSt ne → List ℕ)}
    (ha : a ∈ (cmatKExtC L (some (e, 0))).alts) {s s' : CMatKSt ne}
    (hs : (s e).2 = (s' e).2) : a.2 s = a.2 s' := by
  classical
  simp only [cmatKExtC, Fin.isValue, ↓reduceIte, Finset.mem_image] at ha
  obtain ⟨ch, -, rfl⟩ := ha
  simp only [hs]

theorem cmatK_extC_A {L : CMatKLoc ne} {e : Fin ne} {a : ℕ × (CMatKSt ne → List ℕ)}
    (ha : a ∈ (cmatKExtC L (some (e, 2))).alts) {s s' : CMatKSt ne}
    (hs : (s e).1 = (s' e).1) : a.2 s = a.2 s' := by
  classical
  simp only [cmatKExtC, Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.mem_image] at ha
  obtain ⟨ch, -, rfl⟩ := ha
  simp only [hs]

theorem cmatK_extC_dep {L : CMatKLoc ne} {e : Fin ne} {j : Fin 3}
    {a : ℕ × (CMatKSt ne → List ℕ)} (ha : a ∈ (cmatKExtC L (some (e, j))).alts)
    {s s' : CMatKSt ne} (hs : s e = s' e) : a.2 s = a.2 s' := by
  fin_cases j
  · exact cmatK_extC_T ha (by rw [hs])
  · rw [cmatK_extC_mid ha, cmatK_extC_mid ha]
  · exact cmatK_extC_A ha (by rw [hs])

/-! ### The band words -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {ι' : Type} {n N : ℕ}
  {pt : CTorV β → Unit ⊕ ι' → CTorV β} {b : Fin N → ℕ} {L : CMatKLoc ne} {x : CTorV β}
  {v : Fin N}

/-- The band word of the factor `i` at the centre `v` for the state assignment `σ`. -/
def cmatKBW (n : ℕ) (pt : CTorV β → Unit ⊕ ι' → CTorV β) (b : Fin N → ℕ) (L : CMatKLoc ne)
    (x : CTorV β) (i : Unit ⊕ ι') (v : Fin N) (σ : Fin N → CMatKSt ne) : List (Dig β) :=
  cmatKLF β (cmatKDig n pt (cmatKC L) b x i σ) (b v) L.len

omit [Fact (IsIntegral ℤ β)] in
/-- Seven pieces of a word cut at `u₁ ≤ … ≤ u₆`. -/
theorem cmatK_LF_split7 (f : ℕ → ℕ) {p ℓ u₁ u₂ u₃ u₄ u₅ u₆ : ℕ} (h1 : p ≤ u₁) (h2 : u₁ ≤ u₂)
    (h3 : u₂ ≤ u₃) (h4 : u₃ ≤ u₄) (h5 : u₄ ≤ u₅) (h6 : u₅ ≤ u₆) (h7 : u₆ ≤ p + ℓ) :
    cmatKLF β f p ℓ = cmatKLF β f u₆ (p + ℓ - u₆) ++ cmatKLF β f u₅ (u₆ - u₅) ++
      cmatKLF β f u₄ (u₅ - u₄) ++ cmatKLF β f u₃ (u₄ - u₃) ++ cmatKLF β f u₂ (u₃ - u₂) ++
      cmatKLF β f u₁ (u₂ - u₁) ++ cmatKLF β f p (u₁ - p) := by
  have e : ∀ (a c : ℕ), a ≤ c → ∀ d, c ≤ d →
      cmatKLF β f a (d - a) = cmatKLF β f c (d - c) ++ cmatKLF β f a (c - a) := by
    intro a c hac d hcd
    rw [show d - a = (c - a) + (d - c) by omega, cmatK_LF_add, show a + (c - a) = c by omega]
  rw [show ℓ = p + ℓ - p by omega, e p u₁ h1 _ (by omega), e u₁ u₂ h2 _ (by omega),
    e u₂ u₃ h3 _ (by omega), e u₃ u₄ h4 _ (by omega), e u₄ u₅ h5 _ (by omega),
    e u₅ u₆ h6 _ (by omega)]
  simp only [List.append_assoc, show p + (p + ℓ - p) = p + ℓ by omega]

theorem cmatK_ref_wit (hv : v ∈ cmatKAct n pt (cmatKC L) b x) :
    cmatKWit n pt (cmatKC L) b x (Sum.inl ()) () v = (L.rpos, L.rword) := by
  have h := (cmatK_wit_spec (cmatK_mem_act.1 hv) (Sum.inl ()) ()).1
  simpa [cmatKC, cmatKRefC] using h

/-- A region of the band whose windows carry equal patterns has the same letters. -/
theorem cmatK_region_congr (hL : CMatKLocOK β L)
    (hbd : ∀ v v', v ≠ v' → b v + L.len ≤ b v' ∨ b v' + L.len ≤ b v) {i : Unit ⊕ ι'}
    {u ℓ : ℕ} (hu1 : b v ≤ u) (hu2 : u + ℓ ≤ b v + L.len) {σ σ' : Fin N → CMatKSt ne}
    (h : ∀ k, ∀ q, u ≤ q → q < u + ℓ → CMatKIn (cmatKWin n pt (cmatKC L) b x i (v, k)) q →
      (cmatKWit n pt (cmatKC L) b x i k v).2 (σ v) =
        (cmatKWit n pt (cmatKC L) b x i k v).2 (σ' v)) :
    cmatKLF β (cmatKDig n pt (cmatKC L) b x i σ) u ℓ =
      cmatKLF β (cmatKDig n pt (cmatKC L) b x i σ') u ℓ :=
  cmatK_LF_congr fun j hj => cmatK_dig_congr_win (cmatK_specOK hL ι') hbd (by omega) (by omega)
    fun k hk => h k (u + j) (by omega) (by omega) hk

/-- The window of an active condition (places and length). -/
theorem cmatK_wit_pos (hL : CMatKLocOK β L) (hv : v ∈ cmatKAct n pt (cmatKC L) b x)
    (i : Unit ⊕ ι') (k : CMatKKap ne i) (s : CMatKSt ne) :
    (cmatKC L i k).lo ≤ (cmatKWit n pt (cmatKC L) b x i k v).1 ∧
      (cmatKWit n pt (cmatKC L) b x i k v).1 +
        ((cmatKWit n pt (cmatKC L) b x i k v).2 s).length ≤ (cmatKC L i k).hi ∧
      ((cmatKWit n pt (cmatKC L) b x i k v).2 s).length =
        ((cmatKWit n pt (cmatKC L) b x i k v).2 (cmatKCur n pt (cmatKC L) b v x)).length ∧
      (cmatKC L i k).hi ≤ L.len := by
  obtain ⟨-, g2, g3, g4, -⟩ := cmatK_wit_valid (cmatK_specOK hL ι') hv i k
  exact ⟨(g3 s).1, (g3 s).2, g2 _ _, g4⟩

/-- Paper: c:matrix-cube (the band word of the reference factor). -/
theorem cmatK_ref_form (hL : CMatKLocOK β L)
    (hbd : ∀ v v', v ≠ v' → b v + L.len ≤ b v' ∨ b v' + L.len ≤ b v)
    (hv : v ∈ cmatKAct n pt (cmatKC L) b x) :
    ∃ f₁ f₂ : List (Dig β), ∀ σ, cmatKBW n pt b L x (Sum.inl ()) v σ =
      f₁ ++ cmatLetters β (L.rword (σ v)) ++ f₂ := by
  have hC := cmatK_specOK hL ι'
  have hw := cmatK_ref_wit (pt := pt) hv
  set ℓ := (L.rword fun _ => (false, false)).length with hℓ
  have hlen : ∀ s, (L.rword s).length = ℓ := fun s => hL.1.2.1 _ _
  have hfit : L.rpos + ℓ ≤ L.len := by rw [← hlen (fun _ => (false, false))]; exact hL.1.2.2.1 _
  set u := b v + L.rpos with hu
  set σ₀ : Fin N → CMatKSt ne := fun _ => fun _ => (false, false) with hσ₀
  refine ⟨cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inl ()) σ₀) (u + ℓ) (b v + L.len - (u + ℓ)),
    cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inl ()) σ₀) (b v) (u - b v), fun σ => ?_⟩
  -- the window is the only window of the reference factor
  have hnot : ∀ q, ¬ (u ≤ q ∧ q < u + ℓ) → ∀ k,
      ¬ CMatKIn (cmatKWin n pt (cmatKC L) b x (Sum.inl ()) (v, k)) q := by
    intro q hq k hk
    have hk' : k = () := rfl
    subst hk'
    unfold CMatKIn cmatKWin at hk
    simp only [hw, hlen] at hk
    exact hq ⟨by omega, by omega⟩
  unfold cmatKBW
  rw [cmatK_LF_split3 _ (p := b v) (ℓ := L.len) (u := u) (u' := u + ℓ) (by omega) (by omega)
    (by omega)]
  have hwin := cmatK_LF_win hC hbd hv (i := Sum.inl ()) () σ
  rw [hw] at hwin
  simp only [hlen] at hwin
  rw [show u + ℓ - u = ℓ by omega, hwin]
  have e1 : cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inl ()) σ) (u + ℓ)
      (b v + L.len - (u + ℓ)) =
      cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inl ()) σ₀) (u + ℓ)
        (b v + L.len - (u + ℓ)) := by
    refine cmatK_region_congr hL hbd ?_ ?_ fun k q h1 h2 hk => absurd hk (hnot q ?_ k)
    · omega
    · omega
    · omega
  have e2 : cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inl ()) σ) (b v) (u - b v) =
      cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inl ()) σ₀) (b v) (u - b v) := by
    refine cmatK_region_congr hL hbd ?_ ?_ fun k q h1 h2 hk => absurd hk (hnot q ?_ k)
    · omega
    · omega
    · omega
  rw [e1, e2]

omit [Fact (IsIntegral ℤ β)] in
/-- The ranges of the conditions of a slot lie in the slot. -/
theorem cmatK_slot_rng (hL : CMatKLocOK β L) (e : Fin ne) (j : Fin 3) :
    (L.rngT e).1 ≤ (cmatKExtC L (some (e, j))).lo ∧
      (cmatKExtC L (some (e, j))).hi ≤ (L.rngA e).2 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hL.2.2.2.2.2.2.1 e
  fin_cases j <;> simp [cmatKExtC] <;> omega

/-- Paper: c:matrix-cube (a nonreference band word ends with the top reset). -/
theorem cmatK_top_form (hL : CMatKLocOK β L)
    (hbd : ∀ v v', v ≠ v' → b v + L.len ≤ b v' ∨ b v' + L.len ≤ b v)
    (hv : v ∈ cmatKAct n pt (cmatKC L) b x) (i' : ι') {R : List (Dig β)}
    (hR : cmatLetters β L.rhf = R) :
    ∃ (Qw : (Fin N → CMatKSt ne) → List (Dig β)) (T : List (Dig β)), ∀ σ,
      cmatKBW n pt b L x (Sum.inr i') v σ = Qw σ ++ R ++ T := by
  have hC := cmatK_specOK hL ι'
  have hwm := (cmatK_wit_spec (cmatK_mem_act.1 hv) (Sum.inr i')
    (none : Option (Fin ne × Fin 3))).1
  obtain ⟨p1, p2, -, p4⟩ := cmatK_wit_pos hL hv (Sum.inr i') (none : Option (Fin ne × Fin 3))
    (fun _ => (false, false))
  set w := cmatKWit n pt (cmatKC L) b x (Sum.inr i') (none : Option (Fin ne × Fin 3)) v with hwd
  have hpat : ∀ s, w.2 s = L.rhf := cmatK_extC_top hwm
  rw [hpat] at p2
  change L.rngTop.1 ≤ w.1 at p1
  change w.1 + L.rhf.length ≤ L.rngTop.2 at p2
  change L.rngTop.2 ≤ L.len at p4
  set u := b v + w.1 with hu
  set ℓ := L.rhf.length with hℓ
  set σ₀ : Fin N → CMatKSt ne := fun _ => fun _ => (false, false) with hσ₀
  refine ⟨fun σ => cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inr i') σ) (u + ℓ)
      (b v + L.len - (u + ℓ)),
    cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inr i') σ₀) (b v) (u - b v), fun σ => ?_⟩
  unfold cmatKBW
  rw [cmatK_LF_split3 _ (p := b v) (ℓ := L.len) (u := u) (u' := u + ℓ) (by omega) (by omega)
    (by omega)]
  have hwin := cmatK_LF_win hC hbd hv (i := Sum.inr i') (none : Option (Fin ne × Fin 3)) σ
  rw [← hwd, hpat, hR] at hwin
  rw [show u + ℓ - u = ℓ by omega, hwin]
  have e2 : cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inr i') σ) (b v) (u - b v) =
      cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inr i') σ₀) (b v) (u - b v) := by
    refine cmatK_region_congr hL hbd le_rfl (by omega) fun k q h1 h2 hk => ?_
    rcases k with _ | ⟨e, j⟩
    · rw [cmatK_extC_top hwm, cmatK_extC_top hwm]
    · exfalso
      have hwk := cmatK_wit_pos hL hv (Sum.inr i') (some (e, j))
        (cmatKCur n pt (cmatKC L) b v x)
      have hr := cmatK_slot_rng hL e j
      have ho := (hL.2.2.2.2.2.2.1 e).2.2.2.2.2.1
      unfold CMatKIn cmatKWin at hk
      simp only at hk
      change (cmatKExtC L (some (e, j))).lo ≤ _ ∧ _ at hwk
      omega
  rw [e2]

/-- A region of the band of a nonreference factor which meets none of the windows of the slot
`e` is the same at the states of `e` as at the base state. -/
theorem cmatK_slot_region (hL : CMatKLocOK β L)
    (hbd : ∀ v v', v ≠ v' → b v + L.len ≤ b v' ∨ b v' + L.len ≤ b v)
    (hv : v ∈ cmatKAct n pt (cmatKC L) b x) (i' : ι') (e : Fin ne) {u ℓ : ℕ} (hu1 : b v ≤ u)
    (hu2 : u + ℓ ≤ b v + L.len)
    (hj : ∀ j : Fin 3, ∀ q, u ≤ q → q < u + ℓ →
      ¬ CMatKIn (cmatKWin n pt (cmatKC L) b x (Sum.inr i') (v, some (e, j))) q) (a c : Bool) :
    cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inr i') fun _ => cmatKSt e a c) u ℓ =
      cmatKLF β (cmatKDig n pt (cmatKC L) b x (Sum.inr i') fun _ => fun _ => (false, false))
        u ℓ := by
  refine cmatK_region_congr hL hbd hu1 hu2 fun k q hq1 hq2 hk => ?_
  have hwm := (cmatK_wit_spec (cmatK_mem_act.1 hv) (Sum.inr i') k).1
  change Option (Fin ne × Fin 3) at k
  rcases k with _ | ⟨e', j⟩
  · rw [cmatK_extC_top hwm, cmatK_extC_top hwm]
  · by_cases he : e' = e
    · subst he
      exact absurd hk (hj j q hq1 hq2)
    · refine cmatK_extC_dep hwm ?_
      simp [cmatKSt, Function.update_of_ne he]

/-- Paper: c:matrix-cube (the band word of a nonreference factor at the states of a slot). -/
theorem cmatK_slot_form (hL : CMatKLocOK β L)
    (hbd : ∀ v v', v ≠ v' → b v + L.len ≤ b v' ∨ b v' + L.len ≤ b v)
    (hv : v ∈ cmatKAct n pt (cmatKC L) b x) (i' : ι') {R : List (Dig β)}
    (hR : cmatLetters β L.rhf = R) (e : Fin ne) :
    ∃ (Lo M₁ M₂ Hi : List (Dig β)) (A T : Bool → List (Dig β)), ∀ a c,
      cmatKBW n pt b L x (Sum.inr i') v (fun _ => cmatKSt e a c) =
        Lo ++ A a ++ M₁ ++ R ++ M₂ ++ T c ++ Hi := by
  classical
  have hC := cmatK_specOK hL ι'
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hL.2.2.2.2.2.2.1 e
  have hwT := (cmatK_wit_spec (cmatK_mem_act.1 hv) (Sum.inr i')
    (some (e, 0) : Option (Fin ne × Fin 3))).1
  have hwM := (cmatK_wit_spec (cmatK_mem_act.1 hv) (Sum.inr i')
    (some (e, 1) : Option (Fin ne × Fin 3))).1
  have hwA := (cmatK_wit_spec (cmatK_mem_act.1 hv) (Sum.inr i')
    (some (e, 2) : Option (Fin ne × Fin 3))).1
  set cur := cmatKCur n pt (cmatKC L) b v x with hcur
  obtain ⟨t1, t2, -, -⟩ := cmatK_wit_pos hL hv (Sum.inr i')
    (some (e, 0) : Option (Fin ne × Fin 3)) cur
  obtain ⟨m1, m2, -, -⟩ := cmatK_wit_pos hL hv (Sum.inr i')
    (some (e, 1) : Option (Fin ne × Fin 3)) cur
  obtain ⟨a1, a2, -, -⟩ := cmatK_wit_pos hL hv (Sum.inr i')
    (some (e, 2) : Option (Fin ne × Fin 3)) cur
  have hlT := fun s => (cmatK_wit_pos hL hv (Sum.inr i')
    (some (e, 0) : Option (Fin ne × Fin 3)) s).2.2.1
  have hlM := fun s => (cmatK_wit_pos hL hv (Sum.inr i')
    (some (e, 1) : Option (Fin ne × Fin 3)) s).2.2.1
  have hlA := fun s => (cmatK_wit_pos hL hv (Sum.inr i')
    (some (e, 2) : Option (Fin ne × Fin 3)) s).2.2.1
  set wT := cmatKWit n pt (cmatKC L) b x (Sum.inr i') (some (e, 0) : Option (Fin ne × Fin 3)) v
    with hwTd
  set wM := cmatKWit n pt (cmatKC L) b x (Sum.inr i') (some (e, 1) : Option (Fin ne × Fin 3)) v
    with hwMd
  set wA := cmatKWit n pt (cmatKC L) b x (Sum.inr i') (some (e, 2) : Option (Fin ne × Fin 3)) v
    with hwAd
  change (L.rngT e).1 ≤ wT.1 at t1
  change wT.1 + (wT.2 cur).length ≤ (L.rngT e).2 at t2
  change (L.rngM e).1 ≤ wM.1 at m1
  change wM.1 + (wM.2 cur).length ≤ (L.rngM e).2 at m2
  change (L.rngA e).1 ≤ wA.1 at a1
  change wA.1 + (wA.2 cur).length ≤ (L.rngA e).2 at a2
  set u₁ := b v + wT.1 with hu₁
  set u₂ := u₁ + (wT.2 cur).length with hu₂
  set u₃ := b v + wM.1 with hu₃
  set u₄ := u₃ + (wM.2 cur).length with hu₄
  set u₅ := b v + wA.1 with hu₅
  set u₆ := u₅ + (wA.2 cur).length with hu₆
  set σ₀ : Fin N → CMatKSt ne := fun _ => fun _ => (false, false) with hσ₀
  set f₀ := cmatKDig n pt (cmatKC L) b x (Sum.inr i') σ₀ with hf₀
  refine ⟨cmatKLF β f₀ u₆ (b v + L.len - u₆), cmatKLF β f₀ u₄ (u₅ - u₄),
    cmatKLF β f₀ u₂ (u₃ - u₂), cmatKLF β f₀ (b v) (u₁ - b v),
    fun a => cmatLetters β (wA.2 (cmatKSt e a false)),
    fun c => cmatLetters β (wT.2 (cmatKSt e false c)), fun a c => ?_⟩
  have hin : ∀ (j : Fin 3) q, CMatKIn (cmatKWin n pt (cmatKC L) b x (Sum.inr i')
      (v, (some (e, j) : Option (Fin ne × Fin 3)))) q →
      (j = 0 → u₁ ≤ q ∧ q < u₂) ∧ (j = 1 → u₃ ≤ q ∧ q < u₄) ∧ (j = 2 → u₅ ≤ q ∧ q < u₆) := by
    intro j q hq
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> exact hq
  have hnot : ∀ {u ℓ : ℕ}, (∀ q, u ≤ q → q < u + ℓ →
      ¬ (u₁ ≤ q ∧ q < u₂) ∧ ¬ (u₃ ≤ q ∧ q < u₄) ∧ ¬ (u₅ ≤ q ∧ q < u₆)) →
      ∀ j : Fin 3, ∀ q, u ≤ q → q < u + ℓ →
      ¬ CMatKIn (cmatKWin n pt (cmatKC L) b x (Sum.inr i') (v, some (e, j))) q := by
    intro u ℓ h j q hq1 hq2 hk
    obtain ⟨g0, g1, g2⟩ := hin j q hk
    obtain ⟨h0, h1, h2⟩ := h q hq1 hq2
    fin_cases j
    · exact h0 (g0 rfl)
    · exact h1 (g1 rfl)
    · exact h2 (g2 rfl)
  unfold cmatKBW
  rw [cmatK_LF_split7 _ (p := b v) (ℓ := L.len) (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) (u₄ := u₄)
    (u₅ := u₅) (u₆ := u₆) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)]
  set σ : Fin N → CMatKSt ne := fun _ => cmatKSt e a c with hσ
  have wA' := cmatK_LF_win hC hbd hv (i := Sum.inr i') (some (e, 2) : Option (Fin ne × Fin 3)) σ
  have wM' := cmatK_LF_win hC hbd hv (i := Sum.inr i') (some (e, 1) : Option (Fin ne × Fin 3)) σ
  have wT' := cmatK_LF_win hC hbd hv (i := Sum.inr i') (some (e, 0) : Option (Fin ne × Fin 3)) σ
  rw [← hwAd, hlA] at wA'
  rw [← hwMd, hlM] at wM'
  rw [← hwTd, hlT] at wT'
  rw [show u₆ - u₅ = (wA.2 cur).length by omega, wA', show u₄ - u₃ = (wM.2 cur).length by omega,
    wM', show u₂ - u₁ = (wT.2 cur).length by omega, wT', cmatK_extC_mid hwM, hR,
    cmatK_extC_A hwA (s' := cmatKSt e a false) (by simp [hσ, cmatKSt]),
    cmatK_extC_T hwT (s' := cmatKSt e false c) (by simp [hσ, cmatKSt])]
  rw [cmatK_slot_region hL hbd hv i' e (by omega) (by omega) (hnot fun q h1 h2 => by omega) a c,
    cmatK_slot_region hL hbd hv i' e (by omega) (by omega) (hnot fun q h1 h2 => by omega) a c,
    cmatK_slot_region hL hbd hv i' e (by omega) (by omega) (hnot fun q h1 h2 => by omega) a c,
    cmatK_slot_region hL hbd hv i' e (by omega) (by omega) (hnot fun q h1 h2 => by omega) a c]

/-- The band word of an inactive centre does not depend on the states. -/
theorem cmatK_inact_form (hL : CMatKLocOK β L)
    (hbd : ∀ v v', v ≠ v' → b v + L.len ≤ b v' ∨ b v' + L.len ≤ b v)
    (hv : v ∉ cmatKAct n pt (cmatKC L) b x) (i : Unit ⊕ ι') (σ σ' : Fin N → CMatKSt ne) :
    cmatKBW n pt b L x i v σ = cmatKBW n pt b L x i v σ' := by
  have hC := cmatK_specOK hL ι'
  have hq : ∀ j < L.len, ∀ v' ∈ cmatKAct n pt (cmatKC L) b x,
      ¬ (b v' ≤ b v + j ∧ b v + j < b v' + L.len) := by
    intro j hj v' hv' h
    have hne : v ≠ v' := fun h' => hv (h' ▸ hv')
    rcases hbd v v' hne with h'' | h'' <;> omega
  exact cmatK_LF_congr fun j hj => by rw [cmatK_dig_out hC (hq j hj), cmatK_dig_out hC (hq j hj)]

/-- The encoding of the states relative to the current state. -/
def cmatKEnc {St : Type} [Fintype St] (cur s : St) : Fin (Fintype.card St) :=
  Fintype.equivFin St s - Fintype.equivFin St cur

omit [Fact (IsIntegral ℤ β)] in
theorem cmatK_enc_spec {St : Type} [Fintype St] (cur s : St) [NeZero (Fintype.card St)] :
    (Fintype.equivFin St).symm (Fintype.equivFin St cur + cmatKEnc cur s) = s := by
  simp [cmatKEnc]

/-- The stage words are the band words at constant state assignments. -/
theorem cmatK_P_enc [NeZero (Fintype.card (CMatKSt ne))] (i : Unit ⊕ ι') (s : CMatKSt ne) :
    cmatKP n pt (cmatKC L) b L.len x i v (cmatKEnc (cmatKCur n pt (cmatKC L) b v x) s) =
      cmatKBW n pt b L x i v (fun _ => s) := by
  unfold cmatKP cmatKBW
  rw [cmatK_enc_spec]

end GelfondSarnak.PisotNumeration
