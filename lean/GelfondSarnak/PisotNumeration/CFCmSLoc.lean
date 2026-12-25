import GelfondSarnak.PisotNumeration.CFCmSPath
import GelfondSarnak.PisotNumeration.CFLocTree

/-!
# Path values as centred finite-state lower values

Paper, proof of Proposition `c:finite-state-comparison` ("The factors of a path are
functions of the discarded windows, the central words and the remainder, the retained entry
and the upper windows"): the path values of `CFCmSPath` are the lower values
`cflocLowerValue` of `c:pisot-lower-elimination` (centred finite-state case, translates
`0, τ`) of explicit factors `cfcmSFac` (step indicators on the discarded windows, the start
indicator times the table point on the central words, the centred entry on the retained
window), times the step indicators of the upper windows `H < r ≤ J_t` and the terminal row.

* `cfcmS_lower_centred`, `cfcmS_lower_ord`: the factorisations;
* `cfcmS_lower_centred_ok`: a centred path whose entry is not admissible has lower value `0`
  ("Illegal paths vanish on both sides");
* `cfcmS_top_agree`: the terminal word only depends on the digits above `J_t W`;
* `cfcmSConj`, `cfcmS_lower_conj`: conjugated factors (for the conjugated copy of Type II).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

omit [Fact (IsIntegral ℤ β)] in
theorem cfcmS_clocWord_take (x : ℝ) (h n k : ℕ) (hk : k ≤ n) :
    (clocWord β x h n).take k = clocWord β x h k := by
  refine List.ext_getElem (by simp [clocWord]; omega) fun i h1 h2 => ?_
  simp [clocWord]

/-- The translates `0, τ` (the argument itself first). -/
def cfcmSTau {nτ : ℕ} (τ : Fin nτ → ℕ) : Fin (nτ + 1) → ℕ := Fin.cons 0 τ

open Classical in
/-- The central factor of a path: the start indicator (the triple reached by the central word
`[L, A₁W)` from the state of the lower rule) times the table point. -/
def cfcmSCent (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ} (R : CFCmpRule nτ Q) (AL : ℕ)
    (t₀ : CMatTriple Q) (q : Q) : (Fin (nτ + 1) → List ℕ) → ℤ → ℂ := fun ws z =>
  (if cfcmpStart Nm (cmatLetters β ((ws 0).take AL)) (R.start (fun a => (ws a.succ).drop AL) z)
      = t₀ then 1 else 0) * R.tab (fun a => (ws a.succ).drop AL) z q

/-- The lower factors of a path with the triple sequence `tr`. -/
def cfcmSFac (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ} (R : CFCmpRule nτ Q) (AL A₁ : ℕ)
    (tr : ℕ → CMatTriple Q) (q : Q) (ent : Option (CMatEntry Q)) : CFLocFactors (nτ + 1) Q where
  disc r w := cfcmSInd Nm tr r (cmatLetters β w)
  cent := cfcmSCent Nm R AL (tr A₁) q
  ent := ent

omit [Fact (IsIntegral ℤ β)] in
theorem cfcmS_fac_bounded {nτ : ℕ} {R : CFCmpRule nτ Q} (hR : R.Bounded) (AL A₁ : ℕ)
    (tr : ℕ → CMatTriple Q) (q : Q) (ent : Option (CMatEntry Q)) :
    (cfcmSFac Nm R AL A₁ tr q ent).Bounded := by
  classical
  refine ⟨fun r w => cfcmS_ind_norm tr r _, fun ws z => ?_⟩
  simp only [cfcmSFac, cfcmSCent]
  rw [norm_mul]
  have h1 := hR (fun a => (ws a.succ).drop AL) z q
  have h2 : ‖(if cfcmpStart Nm (cmatLetters β ((ws 0).take AL))
      (R.start (fun a => (ws a.succ).drop AL) z) = tr A₁ then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  nlinarith [norm_nonneg (R.tab (fun a => (ws a.succ).drop AL) z q)]

open Classical in
theorem cfcmS_cent_eq (c : Fld β) {nτ : ℕ} (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L A : ℕ)
    (hLA : L ≤ A) (t₀ : CMatTriple Q) (q : Q) (v : ℝ) :
    cfcmSCent Nm R (A - L) t₀ q (fun a => clocWord β ((v + (cfcmSTau τ a : ℝ)) / (c : ℝ)) A A)
        (clocRem β c D₁ L v) =
      (if cfcmpStart Nm (toLetters β (digitsLF β (v / (c : ℝ)) L (A - L)))
          (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)) = t₀ then 1 else 0) *
        R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v) q := by
  have h1 : (fun a : Fin nτ =>
      (clocWord β ((v + (cfcmSTau τ a.succ : ℝ)) / (c : ℝ)) A A).drop (A - L)) =
      cfcmpLowerWords c τ L v := by
    funext a
    simp only [cfcmSTau, Fin.cons_succ, cfcmpLowerWords]
    rw [← cfcmp_clocWord_drop _ hLA]
  have h2 : cmatLetters β ((clocWord β ((v + (cfcmSTau τ 0 : ℝ)) / (c : ℝ)) A A).take (A - L)) =
      toLetters β (digitsLF β (v / (c : ℝ)) L (A - L)) := by
    simp only [cfcmSTau, Fin.cons_zero, Nat.cast_zero, add_zero]
    rw [cfcmS_clocWord_take _ _ _ _ (Nat.sub_le A L),
      cfcmp_cmatLetters_clocWord _ (Nat.sub_le A L), Nat.sub_sub_self hLA]
  unfold cfcmSCent
  rw [h1, h2]

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_discSet_centred {ng : ℕ} (g₀ i : Fin ng) (hi : i = g₀) (ε N : ℝ) (r₀ : ℕ)
    (hW : 1 ≤ csampW β ε N) (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N) :
    clocDiscSet β g₀ ε N i = (Ioc (csampA1 β) (csampH β ε N)).erase r₀ := by
  ext r
  simp only [clocDiscSet, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_erase, hi, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun h => h3 (h ▸ hK), h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h1, h2⟩, fun h => h0 (Nat.eq_of_mul_eq_mul_right hW (h.trans hK.symm))⟩

omit [Fact (IsIntegral ℤ β)] [Fintype Q] [DecidableEq Q] in
theorem cfcmS_prod_erase_split (f : ℕ → ℂ) (A₁ H r₀ Jt : ℕ) (hA : A₁ < r₀) (hrH : r₀ ≤ H)
    (hHJ : H ≤ Jt) :
    (∏ r ∈ (Ioc A₁ H).erase r₀, f r) * ∏ r ∈ Ioc H Jt, f r =
      (∏ r ∈ Ioc A₁ (r₀ - 1), f r) * ∏ r ∈ Ioc r₀ Jt, f r := by
  rw [← Finset.prod_union, ← Finset.prod_union]
  · congr 1
    ext r
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ioc]
    omega
  · rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Ioc, Finset.mem_erase] at h1 h2
    omega

/-- Paper: proof of c:finite-state-comparison, the factorisation of a centred path value. -/
theorem cfcmS_lower_centred (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ i : Fin ng)
    (hi : i = g₀) (ε N : ℝ) (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ)
    (tr : ℕ → CMatTriple Q) (q : Q) (r₀ Jt : ℕ) (hW : 1 ≤ csampW β ε N)
    (hA : csampA1 β < r₀) (hrH : r₀ ≤ csampH β ε N)
    (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N) (hHJ : csampH β ε N ≤ Jt)
    (hLA : L ≤ csampA1 β * csampW β ε N) :
    cflocLowerValue c Fr g₀ ε N (cfcmSTau τ) D₁ L i
        (cfcmSFac Nm R (csampA1 β * csampW β ε N - L) (csampA1 β) tr q
          (some ⟨tr (r₀ - 1), tr r₀, true⟩)) v *
      (∏ r ∈ Ioc (csampH β ε N) Jt, cfcmSInd Nm tr r
        (cmatLetters β (clocWord β (v / (c : ℝ)) (r * csampW β ε N) (csampW β ε N)))) *
      cfcmpTerm Fr (toLetters β (digitsLF β (v / (c : ℝ)) (Jt * csampW β ε N)
          (cfcmpTop β Q (v / (c : ℝ)) L - Jt * csampW β ε N)))
        (cfcmpPt q) (CMatMinImage Fr (tr r₀).U) (tr Jt) =
    cfcmSCVal Nm Fr c R τ D₁ L v (csampW β ε N) (csampA1 β) r₀ Jt tr q := by
  have hsp := cfcmS_prod_erase_split (fun r => cfcmSInd Nm tr r
    (cmatLetters β (clocWord β (v / (c : ℝ)) (r * csampW β ε N) (csampW β ε N))))
    (csampA1 β) (csampH β ε N) r₀ Jt hA hrH hHJ
  unfold cflocLowerValue cflocEntry cfcmSCVal
  rw [ite_eq_left hi, cfcmS_discSet_centred g₀ i hi ε N r₀ hW hK]
  simp only [cfcmSFac, cmatFactor]
  rw [cfcmS_cent_eq c R τ D₁ L _ hLA, ← hK]
  rw [show ∀ a b d e f : ℂ, a * b * d * e * f = (a * e) * b * d * f from
    fun _ _ _ _ _ => by ring, hsp]
  ring

/-- Paper: proof of c:finite-state-comparison, the factorisation of an ordinary path value
(a group without the retained window). -/
theorem cfcmS_lower_ord (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ i : Fin ng)
    (hi : i ≠ g₀) (ε N : ℝ) (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ)
    (tr : ℕ → CMatTriple Q) (q : Q) (Jt : ℕ) (hAH : csampA1 β ≤ csampH β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hLA : L ≤ csampA1 β * csampW β ε N) :
    cflocLowerValue c Fr g₀ ε N (cfcmSTau τ) D₁ L i
        (cfcmSFac Nm R (csampA1 β * csampW β ε N - L) (csampA1 β) tr q none) v *
      (∏ r ∈ Ioc (csampH β ε N) Jt, cfcmSInd Nm tr r
        (cmatLetters β (clocWord β (v / (c : ℝ)) (r * csampW β ε N) (csampW β ε N)))) *
      cfcmpTerm Fr (toLetters β (digitsLF β (v / (c : ℝ)) (Jt * csampW β ε N)
          (cfcmpTop β Q (v / (c : ℝ)) L - Jt * csampW β ε N))) (cfcmpPt q) False (tr Jt) =
    cfcmSOVal Nm Fr c R τ D₁ L v (csampW β ε N) (csampA1 β) Jt tr q := by
  have hdisc : clocDiscSet β g₀ ε N i = Ioc (csampA1 β) (csampH β ε N) := by
    unfold clocDiscSet
    exact Finset.filter_true_of_mem fun r _ h => hi h.1
  unfold cflocLowerValue cfcmSOVal
  rw [ite_eq_right hi, hdisc]
  simp only [cfcmSFac]
  rw [cfcmS_cent_eq c R τ D₁ L _ hLA, ← Finset.prod_Ioc_consecutive _ hAH hHJ]
  ring

omit [Fact (IsIntegral ℤ β)] [Fintype Q] [DecidableEq Q] in
theorem cfcmS_prefix_legal (hβ : 1 < β) {a b d e : List (Dig β)}
    (h : LegalLF β (a ++ (b ++ (d ++ e)))) : LegalLF β (a ++ b ++ d) :=
  LegalLF.infix hβ (a := []) (c := e) (by
    rw [List.nil_append, List.append_assoc, List.append_assoc]; exact h)

open Classical in
/-- Paper: proof of c:finite-state-comparison ("Illegal paths vanish on both sides"): a centred
path with a nonzero lower value at an argument `v ≥ 0` has an admissible retained entry. -/
theorem cfcmS_lower_centred_ok (hβ : 1 < β) (c : Fld β) (Fr : PisotFrame Nm β)
    (hfin : (caps β).Finite) {ng nτ : ℕ} (g₀ i : Fin ng) (hi : i = g₀) (ε N : ℝ)
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ) (hv : 0 ≤ v / (c : ℝ))
    (tr : ℕ → CMatTriple Q) (q : Q) (r₀ Jt : ℕ) (hW : 1 ≤ csampW β ε N)
    (hA : csampA1 β < r₀) (hrH : r₀ ≤ csampH β ε N)
    (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N) (hrJ : r₀ ≤ Jt)
    (hLA : L ≤ csampA1 β * csampW β ε N)
    (htop : Jt * csampW β ε N ≤ cfcmpTop β Q (v / (c : ℝ)) L)
    (hmem : tr r₀ ∈ cfcmpTriples (Q := Q) hfin)
    (hne : cflocLowerValue c Fr g₀ ε N (cfcmSTau τ) D₁ L i
        (cfcmSFac Nm R (csampA1 β * csampW β ε N - L) (csampA1 β) tr q
          (some ⟨tr (r₀ - 1), tr r₀, true⟩)) v ≠ 0) :
    CMatEntryOK (β := β) Nm ⟨tr (r₀ - 1), tr r₀, true⟩ := by
  set W := csampW β ε N with hWdef
  set A₁ := csampA1 β with hA₁def
  set x := v / (c : ℝ) with hx
  have hsp : ∀ f : ℕ → ℂ, ∏ r ∈ (Ioc A₁ (csampH β ε N)).erase r₀, f r =
      (∏ r ∈ Ioc A₁ (r₀ - 1), f r) * ∏ r ∈ Ioc r₀ (csampH β ε N), f r := by
    intro f
    rw [← Finset.prod_union]
    · congr 1
      ext r
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ioc]
      omega
    · rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_Ioc] at h1 h2
      omega
  unfold cflocLowerValue cflocEntry at hne
  rw [ite_eq_left hi, cfcmS_discSet_centred g₀ i hi ε N r₀ hW hK] at hne
  simp only [cfcmSFac, cmatFactor] at hne
  rw [cfcmS_cent_eq c R τ D₁ L _ hLA, ← hK, hsp] at hne
  have hI : cfcmpStart Nm (toLetters β (digitsLF β x L (A₁ * W - L)))
      (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)) = tr A₁ := by
    by_contra h
    apply hne
    rw [ite_eq_right h]
    ring
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, r₀ = A₁ + i₀ + 1 := ⟨r₀ - A₁ - 1, by omega⟩
  obtain ⟨m', hm'⟩ : ∃ m', Jt = r₀ + m' := ⟨Jt - r₀, by omega⟩
  have hr1 : r₀ - 1 = A₁ + i₀ := by omega
  rw [hr1] at hne ⊢
  have hc : (∏ r ∈ Ioc A₁ (A₁ + i₀),
      cfcmSInd Nm tr r (cmatLetters β (clocWord β x (r * W) W))) ≠ 0 := fun h =>
    hne (by rw [h]; ring)
  have he : (cmatEntryVal Fr ⟨tr (A₁ + i₀), tr r₀, true⟩
      (cmatLetters β (clocWord β x (r₀ * W) W)) : ℂ) ≠ 0 := fun h => hne (by rw [h]; ring)
  have hG := cfcmS_G_eq (β := β) x W
  have hchain := cfcmS_chain_eq (Nm := Nm) tr A₁ (tr A₁) (fun i : Fin i₀ => tr (A₁ + 1 + i))
    (fun i => toLetters β (digitsLF β x (A₁ * W + i * W) W))
    (fun r => cmatLetters β (clocWord β x (r * W) W)) rfl (fun _ => rfl) (fun i => by
      show _ = cmatLetters β (clocWord β x ((A₁ + 1 + (i : ℕ)) * W) W)
      rw [show A₁ + 1 + (i : ℕ) = (A₁ + i) + 1 by omega, hG, add_mul])
  have hlast := cfcmS_last_eq tr A₁ (tr A₁) (fun i : Fin i₀ => tr (A₁ + 1 + i)) rfl
    (fun _ => rfl)
  have hw : cmatLetters β (clocWord β x (r₀ * W) W) =
      toLetters β (digitsLF β x (A₁ * W + i₀ * W) W) := by
    rw [hi₀, hG, add_mul]
  rw [hw] at he
  have htop' : A₁ * W + (i₀ + 1 + m') * W ≤ cfcmpTop β Q x L := by
    have : Jt * W = A₁ * W + (i₀ + 1 + m') * W := by rw [hm', hi₀]; ring
    omega
  have hleg0 := (cfcmp_word_legal_padded (Q := Q) hβ hv L).1
  rw [cfcmp_word_split (Q := Q) x L (A₁ * W) W (i₀ + 1 + m') i₀ hLA (by omega) htop',
    cfcmS_range_map] at hleg0
  have h := cfcmp_entryOK_of_ne hβ Fr hfin _ (cfcmS_prefix_legal hβ hleg0)
    (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)) (fun i : Fin i₀ => tr (A₁ + 1 + i))
    hmem (by rw [hI, hchain]; exact hc) (by rw [hI, hlast]; exact_mod_cast he)
  rw [hI, hlast] at h
  exact h

omit [DecidableEq Q] in
/-- The terminal word above `h` only depends on the digits from `h` on (once `h` lies below the
leading place). -/
theorem cfcmS_top_agree (hβ : 1 < β) (c : Fld β) (L h : ℕ) {x y : ℝ} (hx : 0 ≤ x / (c : ℝ))
    (hy : 0 ≤ y / (c : ℝ)) (hlt : h < topPlace β (x / (c : ℝ)))
    (hag : ∀ l, h ≤ l → digitAt β (y / (c : ℝ)) l = digitAt β (x / (c : ℝ)) l) :
    toLetters β (digitsLF β (y / (c : ℝ)) h (cfcmpTop β Q (y / (c : ℝ)) L - h)) =
      toLetters β (digitsLF β (x / (c : ℝ)) h (cfcmpTop β Q (x / (c : ℝ)) L - h)) := by
  have ht := topPlace_eq_of_agree hβ hx hy hlt hag
  unfold cfcmpTop
  rw [ht]
  congr 1
  unfold digitsLF
  exact List.map_congr_left fun j _ => hag _ (by omega)

/-- The conjugated lower factors (the conjugated copy of Type II). -/
def cfcmSConj {nτ : ℕ} (F : CFLocFactors nτ Q) : CFLocFactors nτ Q where
  disc r w := conj (F.disc r w)
  cent ws z := conj (F.cent ws z)
  ent := F.ent

omit [Fact (IsIntegral ℤ β)] [Fintype Q] [DecidableEq Q] in
theorem cfcmS_conj_bounded {nτ : ℕ} {F : CFLocFactors nτ Q} (hF : F.Bounded) :
    (cfcmSConj F).Bounded :=
  ⟨fun r w => by simpa [cfcmSConj] using hF.1 r w, fun ws z => by
    simpa [cfcmSConj] using hF.2 ws z⟩

theorem cfcmS_lower_conj (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng)
    (ε N : ℝ) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (F : CFLocFactors nτ Q) (v : ℝ) :
    cflocLowerValue c Fr g₀ ε N τ D₁ L i (cfcmSConj F) v =
      conj (cflocLowerValue c Fr g₀ ε N τ D₁ L i F v) := by
  unfold cflocLowerValue cflocEntry
  simp only [cfcmSConj, map_mul, map_prod]
  split_ifs <;> simp [Complex.conj_ofReal]

end GelfondSarnak.PisotNumeration
