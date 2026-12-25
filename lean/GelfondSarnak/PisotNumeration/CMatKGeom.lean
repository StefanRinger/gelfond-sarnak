import GelfondSarnak.PisotNumeration.CMatKCerts
import GelfondSarnak.PisotNumeration.CMatKFam

/-!
# The local data of the class (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: the reference factor carries the
reference word of the class state; every other factor carries, for each slot `e`, a `τ`-window
(a robust change of displacement `δ_e/β^{p_e}` at the depth of the top of `Y_e`), a reset, and an
`a`-window (a robust change of displacement `A_e/β^{p_e+m_e}`), and a reset above all slots.

* `cmatK_off_mono`, `cmatK_off_lay`: the slot offsets in the layout.
* `CMatKPar`, `cmatKMkLoc`: the local data from the parameters.
* `cmatK_mkLoc_ok`: the local data are valid (`CMatKLocOK`) under explicit inequalities.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-! ### Offsets -/

theorem cmatK_segs_take_succ {ne : ℕ} (f : Fin ne → List (Dig β) × List (Dig β)) (e : Fin ne) :
    cmatKSegs F ((List.ofFn f).take (e + 1)) =
      cmatKSegs F ((List.ofFn f).take e) ++ cmatKSeg F (f e).1 (f e).2 := by
  rw [List.take_add_one, cmatK_segs_append]
  have : (List.ofFn f)[(e : ℕ)]? = some (f e) := by simp
  rw [this]
  simp [cmatKSegs]

theorem cmatK_segs_take_mono {ne : ℕ} (f : Fin ne → List (Dig β) × List (Dig β)) {a b : ℕ}
    (hab : a ≤ b) :
    (cmatKSegs F ((List.ofFn f).take a)).length ≤ (cmatKSegs F ((List.ofFn f).take b)).length := by
  have e : (List.ofFn f).take b = (List.ofFn f).take a ++ ((List.ofFn f).take b).drop a := by
    conv_lhs => rw [← List.take_append_drop a ((List.ofFn f).take b)]
    rw [List.take_take, min_eq_left hab]
  rw [e, cmatK_segs_append, List.length_append]
  exact Nat.le_add_right _ _

variable {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β)) (t : Fin ne → List (Dig β))

theorem cmatK_off_succ_eq (e : Fin ne) :
    (cmatKSegs F ((List.ofFn fun e => (Y e false false, t e)).take (e + 1))).length =
      cmatKOff F Y t e + (cmatKSeg F (Y e false false) (t e)).length := by
  rw [cmatK_segs_take_succ, List.length_append]
  rfl

/-- The slots are ordered: a deeper slot ends below a shallower one. -/
theorem cmatK_off_mono {e e' : Fin ne} (h : e < e') :
    cmatKOff F Y t e + (cmatKSeg F (Y e false false) (t e)).length ≤ cmatKOff F Y t e' := by
  rw [← cmatK_off_succ_eq]
  exact cmatK_segs_take_mono F _ (show (e : ℕ) + 1 ≤ e' from h)

/-- A slot lies in the layout. -/
theorem cmatK_off_lay (e : Fin ne) :
    cmatKOff F Y t e + (cmatKSeg F (Y e false false) (t e)).length ≤
      (cmatKLay F Y t fun _ => (false, false)).length := by
  rw [← cmatK_off_succ_eq]
  have h := cmatK_segs_take_mono F (fun e => (Y e false false, t e))
    (show (e : ℕ) + 1 ≤ ne from e.2)
  have e2 : (List.ofFn fun e => (Y e false false, t e)).take ne =
      List.ofFn fun e => (Y e false false, t e) := List.take_of_length_le (by simp)
  rw [e2] at h
  exact h

theorem cmatK_seg_len_eq (Y' t' : List (Dig β)) :
    (cmatKSeg F Y' t').length = (cmatReset F).length + Y'.length + 2 * F.z.length +
      t'.length := by
  simp [cmatKSeg]; ring

/-! ### The local data -/

/-- The parameters of the local data. -/
structure CMatKPar (ne : ℕ) where
  K : ℕ
  rpos : ℕ
  len : ℕ
  A : Fin ne → ℝ
  δ : Fin ne → ℝ
  jT : Fin ne → ℕ
  kT : Fin ne → ℕ
  nT : Fin ne → ℕ
  ET : Fin ne → Finset (ℕ × List ℕ × List ℕ)
  jA : Fin ne → ℕ
  kA : Fin ne → ℕ
  nA : Fin ne → ℕ
  EA : Fin ne → Finset (ℕ × List ℕ × List ℕ)
  nM : ℕ
  EM : Finset (ℕ × List ℕ × List ℕ)
  nR : ℕ
  ER : Finset (ℕ × List ℕ × List ℕ)

variable (Pm : CMatKPar ne)

/-- The low-first index of the start of `Y_e` in the reference word. -/
def cmatKPI (e : Fin ne) : ℕ := g0 β + cmatKOff F Y t e + (cmatReset F).length

/-- The length of the reference word. -/
def cmatKRL : ℕ := (cmatKRW F Y t Pm.K fun _ => (false, false)).length

/-- The depth below the bottom of `Y_e`. -/
def cmatKPA (e : Fin ne) : ℕ := Pm.rpos + cmatKRL F Y t Pm - cmatKPI F Y t e

/-- The depth of the top of `Y_e`. -/
def cmatKPT (e : Fin ne) : ℕ := cmatKPA F Y t Pm e - (Y e false false).length

/-- The shifts of the windows of the slot `e`. -/
def cmatKHT (e : Fin ne) : ℕ := cmatKPT F Y t Pm e + Pm.jT e - Pm.kT e
def cmatKHA (e : Fin ne) : ℕ := cmatKPA F Y t Pm e + Pm.jA e - Pm.kA e
def cmatKHM (e : Fin ne) : ℕ := cmatKHT F Y t Pm e + Pm.nT e

/-- The local data from the parameters. -/
def cmatKMkLoc : CMatKLoc ne where
  len := Pm.len
  rpos := Pm.rpos
  rword := cmatKRW F Y t Pm.K
  famA e := (Pm.EA e).image (ccubeLSh (cmatKHA F Y t Pm e))
  famT e := (Pm.ET e).image (ccubeLSh (cmatKHT F Y t Pm e))
  midR e := Pm.EM.image fun ch => cmatKHM F Y t Pm e + ch.1
  topR := Pm.ER.image fun ch => ch.1
  rngA e := (cmatKHM F Y t Pm e + Pm.nM, cmatKHA F Y t Pm e + Pm.nA e)
  rngT e := (cmatKHT F Y t Pm e, cmatKHT F Y t Pm e + Pm.nT e)
  rngM e := (cmatKHM F Y t Pm e, cmatKHM F Y t Pm e + Pm.nM)
  rngTop := (0, Pm.nR)
  dA e := Pm.A e / β ^ cmatKPA F Y t Pm e
  dT e := Pm.δ e / β ^ cmatKPT F Y t Pm e
  rhf := ((cmatReset F).map Fin.val).reverse

/-- The reference index of a slot lies in the reference word. -/
theorem cmatK_PI_le (e : Fin ne) :
    cmatKPI F Y t e + (Y e false false).length + g0 β + Pm.K ≤ cmatKRL F Y t Pm := by
  have h := cmatK_off_lay F Y t e
  rw [cmatK_seg_len_eq] at h
  unfold cmatKPI cmatKRL cmatKRW
  simp only [List.length_reverse, List.length_map, List.length_append, cmatK_zeros_length]
  omega

/-- Paper: c:matrix-cube (the local data are valid). -/
theorem cmatK_mkLoc_ok (hP : IsPisot β) (hY : ∀ e a b, FullLegal β (Y e a b))
    (ht : ∀ e, FullLegal β (t e))
    (hYl : ∀ e a b a' b', (Y e a' b').length = (Y e a b).length)
    (hval : ∀ e a b, valLF β (Y e a b) = valLF β (Y e false false) +
      (if a then Pm.A e else 0) + (if b then β ^ (Y e false false).length * Pm.δ e else 0))
    (hApos : ∀ e, 0 < Pm.A e) (hAlt : ∀ e, Pm.A e < β ^ (Y e false false).length * Pm.δ e)
    (hET : ∀ e, ∀ ch ∈ Pm.ET e, CCubeKChange β (Pm.nT e) ch ∧
      ccubeKDelta β ch = β ^ Pm.jT e * Pm.δ e / β ^ Pm.kT e)
    (hEA : ∀ e, ∀ ch ∈ Pm.EA e, CCubeKChange β (Pm.nA e) ch ∧
      ccubeKDelta β ch = β ^ Pm.jA e * Pm.A e / β ^ Pm.kA e)
    (hkT : ∀ e, Pm.kT e ≤ cmatKPT F Y t Pm e + Pm.jT e)
    (hkA : ∀ e, Pm.kA e ≤ cmatKPA F Y t Pm e + Pm.jA e)
    (hAlow : ∀ e, ∀ ch ∈ Pm.EA e, cmatKHM F Y t Pm e + Pm.nM ≤ cmatKHA F Y t Pm e + ch.1)
    (hAne : ∀ e, cmatKHM F Y t Pm e + Pm.nM ≤ cmatKHA F Y t Pm e + Pm.nA e)
    (hEM : ∀ ch ∈ Pm.EM, ch.1 + ((cmatReset F).map Fin.val).reverse.length ≤ Pm.nM)
    (hER : ∀ ch ∈ Pm.ER, ch.1 + ((cmatReset F).map Fin.val).reverse.length ≤ Pm.nR)
    (htop : ∀ e, Pm.nR ≤ cmatKHT F Y t Pm e)
    (hslot : ∀ e e' : Fin ne, e < e' → cmatKHA F Y t Pm e' + Pm.nA e' ≤ cmatKHT F Y t Pm e)
    (hlen1 : Pm.rpos + cmatKRL F Y t Pm ≤ Pm.len)
    (hlen2 : ∀ e, cmatKHA F Y t Pm e + Pm.nA e ≤ Pm.len) (hlen3 : Pm.nR ≤ Pm.len) :
    CMatKLocOK β (cmatKMkLoc F Y t Pm) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hRL : ∀ s, (cmatKRW F Y t Pm.K s).length = cmatKRL F Y t Pm := fun s =>
    cmatK_RW_length F Y t Pm.K hYl _ _
  have hPI := cmatK_PI_le F Y t Pm
  refine ⟨⟨fun s => cmatK_RW_guarded F Y t Pm.K hP hY ht s,
    fun s s' => cmatK_RW_length F Y t Pm.K hYl s s', fun s => ?_, fun s s' => ?_, ?_⟩,
    cmatK_reset_guarded F hP, fun e => ?_, fun e => ?_, fun e q hq => ?_, fun q hq => ?_,
    fun e => ?_, Nat.zero_le _, hlen3, fun e e' hee' => ?_⟩
  · show Pm.rpos + (cmatKRW F Y t Pm.K s).length ≤ Pm.len
    rw [hRL]; exact hlen1
  · -- the shift of a state change
    change ccubeKDelta β (Pm.rpos, cmatKRW F Y t Pm.K s, cmatKRW F Y t Pm.K s') =
      cmatKLD (cmatKMkLoc F Y t Pm) s' - cmatKLD (cmatKMkLoc F Y t Pm) s
    rw [cmatK_RW_delta F Y t Pm.K hYl, hRL]
    unfold cmatKLD
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hP1 := hPI e
    have hc : β ^ (g0 β + cmatKOff F Y t e + (cmatReset F).length) /
        β ^ (Pm.rpos + cmatKRL F Y t Pm) = 1 / β ^ cmatKPA F Y t Pm e := by
      have e1 : Pm.rpos + cmatKRL F Y t Pm =
          (g0 β + cmatKOff F Y t e + (cmatReset F).length) + cmatKPA F Y t Pm e := by
        unfold cmatKPA; unfold cmatKPI at hP1 ⊢; omega
      rw [e1, pow_add β _ (cmatKPA F Y t Pm e)]
      field_simp
    have e2 : cmatKPA F Y t Pm e = (Y e false false).length + cmatKPT F Y t Pm e := by
      unfold cmatKPT cmatKPA; unfold cmatKPI at hP1 ⊢; omega
    rw [hc, hval e (s' e).1 (s' e).2, hval e (s e).1 (s e).2]
    change _ = ((if (s' e).1 then Pm.A e / β ^ cmatKPA F Y t Pm e else 0) +
        (if (s' e).2 then Pm.δ e / β ^ cmatKPT F Y t Pm e else 0)) -
      ((if (s e).1 then Pm.A e / β ^ cmatKPA F Y t Pm e else 0) +
        (if (s e).2 then Pm.δ e / β ^ cmatKPT F Y t Pm e else 0))
    have hδ : Pm.δ e / β ^ cmatKPT F Y t Pm e =
        1 / β ^ cmatKPA F Y t Pm e * (β ^ (Y e false false).length * Pm.δ e) := by
      rw [e2, pow_add]; field_simp
    rw [hδ]
    split_ifs <;> ring
  · -- injectivity
    refine cmatK_RW_inj F Y t Pm.K hYl fun e a b a' b' h => ?_
    exact cmatK_cert_distinct (hApos e) (hAlt e) (hval e) a b a' b' h
  · -- the `a`-families
    intro ch hch
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 hch
    obtain ⟨⟨g1, g2, g3, g4⟩, hd⟩ := hEA e e₁ he₁
    refine ⟨g1, g2, g3, hAlow e e₁ he₁, ?_, ?_⟩
    · change cmatKHA F Y t Pm e + e₁.1 + e₁.2.1.length ≤ cmatKHA F Y t Pm e + Pm.nA e
      omega
    · rw [ccubeL_delta_sh hβ0, hd]
      change _ = Pm.A e / β ^ cmatKPA F Y t Pm e
      have e1 : Pm.kA e + cmatKHA F Y t Pm e = cmatKPA F Y t Pm e + Pm.jA e := by
        have := hkA e; unfold cmatKHA; omega
      rw [div_div, ← pow_add, e1, pow_add]
      field_simp
  · -- the `τ`-families
    intro ch hch
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 hch
    obtain ⟨⟨g1, g2, g3, g4⟩, hd⟩ := hET e e₁ he₁
    refine ⟨g1, g2, g3, ?_, ?_, ?_⟩
    · change cmatKHT F Y t Pm e ≤ cmatKHT F Y t Pm e + e₁.1
      omega
    · change cmatKHT F Y t Pm e + e₁.1 + e₁.2.1.length ≤ cmatKHT F Y t Pm e + Pm.nT e
      omega
    · rw [ccubeL_delta_sh hβ0, hd]
      change _ = Pm.δ e / β ^ cmatKPT F Y t Pm e
      have e1 : Pm.kT e + cmatKHT F Y t Pm e = cmatKPT F Y t Pm e + Pm.jT e := by
        have := hkT e; unfold cmatKHT; omega
      rw [div_div, ← pow_add, e1, pow_add]
      field_simp
  · -- the middle resets
    obtain ⟨ch, hch, rfl⟩ := Finset.mem_image.1 hq
    have := hEM ch hch
    change cmatKHM F Y t Pm e ≤ cmatKHM F Y t Pm e + ch.1 ∧
      cmatKHM F Y t Pm e + ch.1 + ((cmatReset F).map Fin.val).reverse.length ≤
        cmatKHM F Y t Pm e + Pm.nM
    omega
  · -- the top resets
    obtain ⟨ch, hch, rfl⟩ := Finset.mem_image.1 hq
    have := hER ch hch
    change 0 ≤ ch.1 ∧ ch.1 + ((cmatReset F).map Fin.val).reverse.length ≤ Pm.nR
    omega
  · -- the order in a slot
    have h1 := hAne e
    have h2 := htop e
    have h3 := hlen2 e
    change cmatKHT F Y t Pm e ≤ cmatKHT F Y t Pm e + Pm.nT e ∧
      cmatKHT F Y t Pm e + Pm.nT e ≤ cmatKHM F Y t Pm e ∧
      cmatKHM F Y t Pm e ≤ cmatKHM F Y t Pm e + Pm.nM ∧
      cmatKHM F Y t Pm e + Pm.nM ≤ cmatKHM F Y t Pm e + Pm.nM ∧
      cmatKHM F Y t Pm e + Pm.nM ≤ cmatKHA F Y t Pm e + Pm.nA e ∧
      Pm.nR ≤ cmatKHT F Y t Pm e ∧ cmatKHA F Y t Pm e + Pm.nA e ≤ Pm.len
    unfold cmatKHM
    unfold cmatKHM at h1
    omega
  · -- distinct slots
    rcases lt_or_gt_of_ne hee' with h | h
    · exact Or.inr (hslot e e' h)
    · exact Or.inl (hslot e' e h)

end GelfondSarnak.PisotNumeration
