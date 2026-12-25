import GelfondSarnak.PisotNumeration.CXFtbPos
import GelfondSarnak.Pisot.MarkerAux
import GelfondSarnak.Pisot.TrialFrame

/-!
# The frame algebra of the full-preperiod table law

Paper, proof of Theorem `c:full-automata` (case `d ≥ 3` or `N_β > 1`), paragraph "Finite data
for the projected output". Four groups of exact identities used by the dyadic estimate of
`CXFtbOrbitSum`:

1. *Negative digits from a positive remainder* (`cxfts_negDigit_eq_dg`, `cxfts_negLFAt_eq`): the
   remainder `r_l(v)` at any place `l ≥ 0` gives `r_{−k}(v) = T^{l+k} r_l(v)` and
   `e_{−(k+1)}(v) = dg(r_l(v), l + k)`; so a chart remainder at a marker reads the central
   negative band.
2. *Post-composition equivariance* (`cxfts_frameGroup_comm`, `cxfts_orbitVal_comp`): the
   low-first machine commutes with `T ↦ p ∘ T`, hence so do the frame group, the frame maps of
   minimal images and the orbit values.
3. *The positive half* (`cxfts_proj_eq_sum`): on a positive reset above the cut `L`,
   `ā(v) = ∑_s Γ_s(v) · Out_s(v)`, `Out_s` the orbit output of Lemma `c:terminal` (`c = 1`) of
   the indicator cylinder table `1[· = s]` and `Γ_s` the negative factor.
4. *The negative half* (`cxfts_negTab_two`, `cxfts_negClass_split`): with a central reset at
   `m₁` and a deep reset at `m`, `Γ_s(v)` is the orbit value at `V₀` of the class
   `(A^{|u|} Ξ(r_0 + val u)) · (A^m Ξ(r_{−m})⁻¹)` at the deep reset state, of the table read at
   the states transported back to the central exit image `V₀·w_c`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-! ## 1. Negative digits from a positive remainder -/

section Chart



variable {β : ℝ}

/-- `r_0(v) = rh β v 0`. -/
theorem cxfts_rem0_eq_rh (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) : ccharRem0 β x = rh β x 0 := by
  unfold ccharRem0
  rw [rh_eq_iterate' hβ hx (K := topPlace β x)
    ((lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (Nat.le_succ _))) (Nat.zero_le _),
    Nat.sub_zero]

/-- `r_{−k}(v) = T^{l+k}(r_l(v))` for every place `l ≥ 0`. -/
theorem cxfts_remNeg_eq_iter (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (l k : ℕ) :
    ccharRemNeg β x k = (betaMap β)^[l + k] (rh β x l) := by
  unfold ccharRemNeg
  have h := rh_sub hβ hx (le_refl l)
  rw [Nat.sub_self] at h
  rw [cxfts_rem0_eq_rh hβ hx, h, ← Function.iterate_add_apply, Nat.add_comm k l]

/-- Paper, c:full-automata: the negative digit `e_{−(k+1)}(v)` is the greedy digit of the
remainder `r_l(v)` at the index `l + k`. -/
theorem cxfts_negDigit_eq_dg (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (l k : ℕ) :
    ccharNegDigit β x k = dg β (rh β x l) (l + k) := by
  unfold ccharNegDigit dg
  rw [cxfts_remNeg_eq_iter hβ hx l k]

/-- The negative remainders are the iterates of the remainder at any place. -/
theorem cxfts_remNeg_eq_rem (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {l : ℕ} {r : ℝ}
    (hr : rh β x l = r) (k : ℕ) : ccharRemNeg β x k = (betaMap β)^[l + k] r := by
  rw [cxfts_remNeg_eq_iter hβ hx l k, hr]

/-- The negative digits through a known remainder at the place `l`. -/
theorem cxfts_negDigit_eq_rem (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {l : ℕ} {r : ℝ}
    (hr : rh β x l = r) (k : ℕ) : ccharNegDigit β x k = dg β r (l + k) := by
  rw [cxfts_negDigit_eq_dg hβ hx l k, hr]

/-- The negative low-first word at the places `−(m+1), …, −(m+n)` through a known remainder at
the place `l`. -/
theorem cxfts_negLFAt_eq (hβ : 1 < β) (v : ℕ) {l : ℕ} {r : ℝ} (hr : rh β (v : ℝ) l = r)
    (m n : ℕ) :
    cxftbNegLFAt β v m n =
      toLetters β ((List.range n).map fun i => dg β r (l + (m + n - 1 - i))) := by
  unfold cxftbNegLFAt
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact cxfts_negDigit_eq_rem hβ (Nat.cast_nonneg v) hr (m + n - 1 - i)

/-- Two inputs with the same remainder at a place `l` have the same `r_0`. -/
theorem cxfts_rem0_congr (hβ : 1 < β) {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') {l : ℕ}
    (h : rh β x l = rh β x' l) : ccharRem0 β x = ccharRem0 β x' := by
  have e := rh_sub hβ hx (le_refl l)
  have e' := rh_sub hβ hx' (le_refl l)
  rw [Nat.sub_self] at e e'
  rw [cxfts_rem0_eq_rh hβ hx, cxfts_rem0_eq_rh hβ hx', e, e', h]


end Chart

/-! ## 2. Post-composition equivariance -/

section Equiv

variable {q : ℕ} {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton q S}

omit [Fintype S] [DecidableEq S] in
/-- The low-first runs commute with post-composition. -/
theorem cxfts_run_comp (w : List (Fin q)) (p T : S → S) :
    (lowFirst M).run w (p ∘ T) = p ∘ (lowFirst M).run w T := by
  funext s
  rw [lowFirst_run, Function.comp_apply, Function.comp_apply, lowFirst_run]

/-- Images of `univ` are closed under post-composition. -/
theorem cxfts_comp_mem_image (w : List (Fin q)) (p : S → S) {T : S → S}
    (hT : T ∈ (lowFirst M).image Finset.univ w) :
    p ∘ T ∈ (lowFirst M).image Finset.univ w := by
  obtain ⟨T₀, -, rfl⟩ := (lowFirst M).mem_image_iff.1 hT
  rw [← cxfts_run_comp]
  exact (lowFirst M).run_mem_image w (Finset.mem_univ _)

/-- Minimal images are closed under post-composition. -/
theorem cxfts_comp_mem_minImage {U : Finset (S → S)} (hU : MinImage (lowFirst M) β U)
    (p : S → S) {T : S → S} (hT : T ∈ U) : p ∘ T ∈ U := by
  obtain ⟨⟨w, -, -, rfl⟩, -⟩ := hU
  exact cxfts_comp_mem_image w p hT

variable (F : PisotFrame (lowFirst M) β)

/-- `V₀` is closed under post-composition. -/
theorem cxfts_comp_mem_V0 (p : S → S) {T : S → S} (hT : T ∈ F.V0) : p ∘ T ∈ F.V0 :=
  cxfts_comp_mem_image F.z p hT

/-- Post-composition as a map of `V₀`. -/
def cxftsCompV (p : S → S) (y : F.V0) : F.V0 := ⟨p ∘ y.1, cxfts_comp_mem_V0 F p y.2⟩

open Classical in
/-- The generators `toPerm (run y)` commute with post-composition. -/
theorem cxfts_toPerm_run_comm (w : List (Fin q)) (p : S → S) (y : F.V0) :
    F.toPerm ((lowFirst M).run w) (cxftsCompV F p y) =
      cxftsCompV F p (F.toPerm ((lowFirst M).run w) y) := by
  unfold PisotFrame.toPerm
  split_ifs with h
  · apply Subtype.ext
    simp only [Equiv.ofBijective_apply, cxftsCompV]
    exact cxfts_run_comp w p y.1
  · rfl

/-- Paper, c:frames: every element of the frame group `G` commutes with post-composition. -/
theorem cxfts_frameGroup_comm (p : S → S) {σ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup)
    (y : F.V0) : σ (cxftsCompV F p y) = cxftsCompV F p (σ y) := by
  induction hσ using Subgroup.closure_induction generalizing y with
  | mem x hx =>
    obtain ⟨w, -, -, -, rfl⟩ := hx
    exact cxfts_toPerm_run_comm F w p y
  | one => rfl
  | mul x z _ _ hx hz =>
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hz, hx]
  | inv x _ hx =>
    have h := hx (x⁻¹ y)
    rw [show x (x⁻¹ y) = y from x.apply_symm_apply y] at h
    rw [← h]; exact x.symm_apply_apply _

/-- The frame maps of minimal images commute with post-composition on `V₀`. -/
theorem cxfts_frameMap_comp {U : Finset (S → S)} (hU : MinImage (lowFirst M) β U) (p : S → S)
    {y : S → S} (hy : y ∈ F.V0) : F.frameMap U (p ∘ y) = p ∘ F.frameMap U y := by
  obtain ⟨h1, h2⟩ := F.frameMap_spec hU hy
  have hx : p ∘ F.frameMap U y ∈ U := cxfts_comp_mem_minImage hU p h1
  have e : (lowFirst M).run F.z (p ∘ F.frameMap U y) = p ∘ y := by
    rw [cxfts_run_comp, h2]
  rw [← e, F.frameMap_run hU hx]

/-- Paper, c:frames: the orbit values are equivariant under post-composition:
`orbitVal U T c (p ∘ y) = orbitVal U (T ∘ (p ∘ ·)) c y` for minimal `U`. -/
theorem cxfts_orbitVal_comp (hP : IsPisot β) {U : Finset (S → S)}
    (hU : MinImage (lowFirst M) β U) (T : (S → S) → ℂ) (c : F.FQ) (p : S → S) (y : F.V0) :
    F.orbitVal U T c (cxftsCompV F p y) = F.orbitVal U (fun X => T (p ∘ X)) c y := by
  unfold PisotFrame.orbitVal
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : ((Quotient.out c : F.frameGroup) : Equiv.Perm F.V0) ∈ F.frameGroup :=
    (Quotient.out c).2
  have hk : (k : Equiv.Perm F.V0) ∈ F.frameGroup := F.frameK_le hP k.2
  rw [cxfts_frameGroup_comm F p hc, cxfts_frameGroup_comm F p hk]
  simp only [cxftsCompV]
  rw [cxfts_frameMap_comp F hU p (Subtype.coe_prop _)]

/-- The orbit value is linear in the table. -/
theorem cxfts_orbitVal_sum (U : Finset (S → S)) {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (f : ι → (S → S) → ℂ) (c : F.FQ) (y : F.V0) :
    F.orbitVal U (fun X => ∑ i ∈ s, a i * f i X) c y = ∑ i ∈ s, a i * F.orbitVal U (f i) c y := by
  unfold PisotFrame.orbitVal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end Equiv

/-! ## 3. The positive half -/

section Pos



variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

omit [Fact (IsIntegral ℤ β)] in
/-- The lower word (high first) is the reversed low-first word from `0`. -/
theorem cxfts_lowerDigits_eq (x : ℝ) (L : ℕ) : lowerDigits β x L = (digitsLF β x 0 L).reverse := by
  refine List.ext_getElem (by simp [lowerDigits, digitsLF]) fun i h1 h2 => ?_
  simp only [lowerDigits, digitsLF, List.getElem_map, List.getElem_range, List.getElem_reverse,
    List.length_map, List.length_range, zero_add]

variable (S) in
/-- The indicator output `1[· = s]`. -/
def cxftsInd (s : S) : S → ℂ := fun t => if t = s then 1 else 0

variable (M) in
/-- The cylinder table of Lemma `c:terminal` with one increment and the output `1[· = s]`. -/
def cxftsCyl (s : S) : TermTable β S 1 := cylTable M (cxftsInd S s) (fun f => f 0)

/-- The sum of the negative factors against the indicators. -/
theorem cxfts_sum_ind (Γ : S → ℂ) (t : S) : ∑ s : S, Γ s * cxftsInd S s t = Γ t := by
  rw [Finset.sum_eq_single t]
  · simp [cxftsInd]
  · intro s _ hs; simp [cxftsInd, Ne.symm hs]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:full-automata (positive half, `a = ∑_q o T_+ e_q e_q^t T_− e_in` projected). On a
positive reset `0^{g₀}z` at `[j, j₀)` with `L ≤ j` and `g₀` places below the leading place, the
projected output is `∑_s Γ_s(v) · Out_s(v)`, `Out_s` the orbit output of `c:terminal` (`c = 1`,
cut `L`, terminal cut `cfcmpTop`) of the indicator cylinder table. -/
theorem cxfts_proj_eq_sum (hP : IsPisot β) (hM0 : M.step 0 M.initial = M.initial)
    (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) {v j L : ℕ}
    (hLj : L ≤ j) (hreset : cTermResetAt β (cTermRho FrP) (v : ℝ) j)
    (htp : j + (cTermRho FrP).length + g0 β ≤ topPlace β (v : ℝ)) :
    cxftbProj FrP FrN rad o v =
      ∑ s : S, cxftbNegTab FrN rad o v (fun _ => s) *
        cTermOrbitOut FrP (cxftsCyl M s) 1 L (cfcmpTop β (S → S) ((v : ℝ) / 1) L) v := by
  classical
  have hβ : 1 < β := hP.2.1
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have e1 : ((v : ℝ) / 1) = (v : ℝ) := div_one _
  have hreset' : cTermResetAt β (cTermRho FrP) ((v : ℝ) / 1) j := by rw [e1]; exact hreset
  have htp' : j + (cTermRho FrP).length + g0 β ≤ topPlace β ((v : ℝ) / 1) := by rw [e1]; exact htp
  obtain ⟨W, hWdef⟩ : ∃ W, W = max (cxftbCut β S v) (cfcmpTop β (S → S) ((v : ℝ) / 1) L) :=
    ⟨_, rfl⟩
  have hcut : topPlace β (v : ℝ) + g0 β ≤ cxftbCut β S v := by unfold cxftbCut; omega
  have hW1 : cxftbCut β S v ≤ W := hWdef ▸ le_max_left _ _
  have hW2 : cfcmpTop β (S → S) ((v : ℝ) / 1) L ≤ W := hWdef ▸ le_max_right _ _
  rw [← cxftb_projAt_eq_proj hP hM0 FrP FrN rad o hreset htp hW1,
    cxftb_projAt_reset hP FrP FrN rad o hreset (hcut.trans hW1) (by omega)]
  unfold cxftsCyl
  rw [Finset.sum_congr rfl fun s _ => by
    rw [cfOrbT_orbitOut_reset hP FrP (cxftsInd S s) (fun f => f 0) hM0 one_pos v L j W hLj
      hreset' htp' hW2]]
  have hUw : toLetters β (digitsLF β ((v : ℝ) / 1) (j + (cTermRho FrP).length)
      (W - (j + (cTermRho FrP).length))) = cxftbUp β v (j + (cTermRho FrP).length) W := by
    unfold cxftbUp; rw [e1]
  have hl : LegalLF β (cxftbUp β v (j + (cTermRho FrP).length) W) :=
    cfOrbT_legalLF_digitsLF hβ hx _ _ (by omega)
  have hp : Padded β (cxftbUp β v (j + (cTermRho FrP).length) W) :=
    cfOrbT_padded_digitsLF hβ _ (by omega) (by omega)
  have hUmin : MinImage (lowFirst M) β
      ((lowFirst M).image FrP.V0 (cxftbUp β v (j + (cTermRho FrP).length) W)) :=
    (minImage_image FrP.V0_minImage (fullLegal_of_padded hP hl hp)).1
  -- the low part `q` of the positive word below `L`
  obtain ⟨q, hq⟩ : ∃ q : S → S, q = (lowFirst M).run (toLetters β (digitsLF β (v : ℝ) 0 L)) id :=
    ⟨_, rfl⟩
  have hqX : ∀ s : S,
      cylTable M (cxftsInd S s) (fun f : Fin 1 → ℂ => f 0)
        (fun i => cTermLowerWord β (((v + (i : ℕ) : ℕ) : ℝ) / 1) L) =
      fun X => cxftsInd S s ((q ∘ X) M.initial) := by
    intro s
    funext X
    unfold cylTable
    simp only [Fin.val_zero, Nat.add_zero, Function.comp_apply, hq, lowFirst_run, id]
    congr 2
    unfold cTermLowerWord toLetters
    rw [e1, cxfts_lowerDigits_eq, List.map_reverse]
  simp only [hqX, hUw]
  rw [← cxfts_orbitVal_sum]
  have hsum : (fun X : S → S => ∑ s : S, cxftbNegTab FrN rad o v (fun _ => s) *
      cxftsInd S s ((q ∘ X) M.initial)) = fun X => cxftbNegTab FrN rad o v (q ∘ X) := by
    funext X
    rw [cxfts_sum_ind (fun s => cxftbNegTab FrN rad o v (fun _ => s))]
    exact cxftb_negTab_congr FrN rad o v rfl
  rw [hsum, ← cxfts_orbitVal_comp FrP hP hUmin]
  congr 1
  apply Subtype.ext
  simp only [cxftsCompV]
  rw [← cxfts_run_comp, Function.comp_id, hq, ← Automaton.run_append, ← toLetters_append, e1]
  congr 2
  have h := digitsLF_add (β := β) (v : ℝ) 0 L (j + (cTermRho FrP).length - L)
  rw [zero_add, Nat.add_sub_cancel' (by omega : L ≤ j + (cTermRho FrP).length)] at h
  exact h


end Pos

/-! ## 4. The negative half -/

section Neg



variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The word above the deep reset splits at the central reset:
`w = p ++ 0^{g₀}z ++ w_c`, `w_c` the word above the central reset. -/
theorem cxfts_negLFAt_split (F : PisotFrame (lowFirst M) β) {v m₁ m : ℕ}
    (hc : cxftbNegLFAt β v m₁ (cTermRho F).length = toLetters β (cTermRho F))
    (hm : m₁ + (cTermRho F).length ≤ m) :
    cxftbNegLFAt β v 0 m =
      cxftbNegLFAt β v (m₁ + (cTermRho F).length) (m - m₁ - (cTermRho F).length) ++
        cmatReset F ++ cxftbNegLFAt β v 0 m₁ := by
  have e1 : cxftbNegLFAt β v 0 m = cxftbNegLFAt β v m₁ (m - m₁) ++ cxftbNegLFAt β v 0 m₁ := by
    have h := cxftb_negLFAt_add β v 0 (m - m₁) m₁
    rwa [zero_add, Nat.sub_add_cancel (by omega)] at h
  have e2 : cxftbNegLFAt β v m₁ (m - m₁) =
      cxftbNegLFAt β v (m₁ + (cTermRho F).length) (m - m₁ - (cTermRho F).length) ++
        cmatReset F := by
    have h := cxftb_negLFAt_add β v m₁ (m - m₁ - (cTermRho F).length) (cTermRho F).length
    rwa [Nat.sub_add_cancel (by omega), hc, cxftb_rho_letters] at h
  rw [e1, e2]

variable [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
/-- Paper, c:full-automata: a central reset at `m₁` fixes the exit image of the negative word
above any deeper reset: `V₀·w = V₀·w_c`. -/
theorem cxfts_negImage_central (hP : IsPisot β) (F : PisotFrame (lowFirst M) β) {v m₁ m : ℕ}
    (hc : cxftbNegLFAt β v m₁ (cTermRho F).length = toLetters β (cTermRho F))
    (hm : m₁ + (cTermRho F).length ≤ m) :
    (lowFirst M).image F.V0 (cxftbNegLFAt β v 0 m) =
      (lowFirst M).image F.V0 (cxftbNegLFAt β v 0 m₁) := by
  have hβ : 1 < β := hP.2.1
  rw [cxfts_negLFAt_split F hc hm]
  set p := cxftbNegLFAt β v (m₁ + (cTermRho F).length) (m - m₁ - (cTermRho F).length)
  have hpl : LegalLF β p := cxftb_legalLF_negLFAt hβ v _ _
  have hA : FullLegal β ((p ++ List.replicate (g0 β) 0) ++ F.z) := by
    have h := cmat_fullLegal_reset F hP hpl
    unfold cmatReset at h
    rwa [← List.append_assoc] at h
  have e : p ++ cmatReset F ++ cxftbNegLFAt β v 0 m₁ =
      (p ++ List.replicate (g0 β) 0) ++ F.z ++ cxftbNegLFAt β v 0 m₁ := by
    unfold cmatReset; simp only [List.append_assoc]
  rw [e, F.image_append_z_append F.V0_minImage hA]

/-- Paper: c:full-automata, Lemma `c:frame-quotient` with a central reset at `m₁` and a deep
reset at `m ≥ m₁ + |ρ|` above the first entry: the negative factor is the orbit value at `V₀` of
`A_{0,−}^{m+|u|} Ξ_−(β^m r_0 − r_{−m} + β^m val u)` at the deep reset state, of the table read
at the states transported back to the central exit image `V₀·w_c`. -/
theorem cxfts_negTab_two (hP : IsPisot β) (F : PisotFrame (lowFirst M) β) (rad : S → S)
    (o : S → ℝ → ℂ) {v m₁ m : ℕ}
    (hc : cxftbNegLFAt β v m₁ (cTermRho F).length = toLetters β (cTermRho F))
    (hm : m₁ + (cTermRho F).length ≤ m)
    (hd : cxftbNegLFAt β v m (cTermRho F).length = toLetters β (cTermRho F))
    (hj : m + (cTermRho F).length ≤ ccharEntryIndex β (v : ℝ)) :
    ∃ hy : (lowFirst M).run (cxftbNegLFAt β v m (ccharEntryIndex β (v : ℝ) - m)) id ∈ F.V0,
    ∀ T : S → S,
      cxftbNegTab F rad o v T =
        F.orbitVal F.V0
          (fun L => o (cxftbBack (lowFirst M) ((lowFirst M).image F.V0 (cxftbNegLFAt β v 0 m₁))
              (cxftbClose F (Nat.succ_pos _)) L (rad (T M.initial))) (ccharEntryState β (v : ℝ)))
          (F.A0 (Nat.succ_pos _) ^ (m + (cxftbClose F (Nat.succ_pos _)).length) *
            F.xi (Nat.succ_pos _) (β ^ m * ccharRemNeg β (v : ℝ) 0 - ccharRemNeg β (v : ℝ) m +
              β ^ m * valLF β (cxftbClose F (Nat.succ_pos _))))
          ⟨_, hy⟩ := by
  obtain ⟨hy, h⟩ := cxftbNegFrame_holds β hP S M F rad o v m hj hd
  refine ⟨hy, fun T => ?_⟩
  rw [h T, cxfts_negImage_central hP F hc hm]

omit [Fact (IsIntegral ℤ β)] in
/-- The negative remainders of nonnegative integers lie in `ℤ[β]`. -/
theorem cxfts_remNeg_mem_adjoin (hβ : 1 < β) (v j : ℕ) :
    ccharRemNeg β (v : ℝ) j ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  have hβm : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.subset_adjoin (Set.mem_singleton β)
  induction j with
  | zero =>
    show ccharRem0 β (v : ℝ) ∈ _
    rw [cxfts_rem0_eq_rh hβ (Nat.cast_nonneg v)]
    unfold rh
    rw [pow_zero, div_one]
    exact Subalgebra.sub_mem _ (Subalgebra.natCast_mem _ v) (Yh_mem _ _)
  | succ j ih =>
    have e : ccharRemNeg β (v : ℝ) (j + 1) = betaMap β (ccharRemNeg β (v : ℝ) j) := by
      unfold ccharRemNeg; rw [Function.iterate_succ_apply']
    rw [e]
    unfold betaMap
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hβm ih) (Subalgebra.intCast_mem _ _)

omit [Fact (IsIntegral ℤ β)] in
/-- `Ξ(−x) = Ξ(x)⁻¹` on `ℤ[β, β⁻¹]`. -/
theorem cxfts_xi_neg (hW : WeakFiniteness) (hP : IsPisot β) (F : PisotFrame (lowFirst M) β)
    {x : ℝ} (hx : x ∈ ZInv β) :
    F.xi (Nat.succ_pos _) (-x) = (F.xi (Nat.succ_pos _) x)⁻¹ := by
  have h := F.xi_add hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) hx (Subalgebra.neg_mem _ hx)
  rw [add_neg_cancel, F.xi_zero hW hP (Nat.lt_succ_self _) (Nat.succ_pos _)] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:full-automata (the negative class splits into a central and a deep factor):
`A^{m+|u|} Ξ(β^m r_0 − r_{−m} + β^m val u) = (A^{|u|} Ξ(r_0 + val u)) · (A^m Ξ(r_{−m})⁻¹)`. -/
theorem cxfts_negClass_split (hW : WeakFiniteness) (hP : IsPisot β)
    (F : PisotFrame (lowFirst M) β) (v m : ℕ) :
    F.A0 (Nat.succ_pos _) ^ (m + (cxftbClose F (Nat.succ_pos _)).length) *
        F.xi (Nat.succ_pos _) (β ^ m * ccharRemNeg β (v : ℝ) 0 - ccharRemNeg β (v : ℝ) m +
          β ^ m * valLF β (cxftbClose F (Nat.succ_pos _))) =
      (F.A0 (Nat.succ_pos _) ^ (cxftbClose F (Nat.succ_pos _)).length *
          F.xi (Nat.succ_pos _) (ccharRemNeg β (v : ℝ) 0 + valLF β (cxftbClose F (Nat.succ_pos _)))) *
        (F.A0 (Nat.succ_pos _) ^ m * (F.xi (Nat.succ_pos _) (ccharRemNeg β (v : ℝ) m))⁻¹) := by
  have hβ : 1 < β := hP.2.1
  have hz : ∀ j, ccharRemNeg β (v : ℝ) j ∈ ZInv β := fun j =>
    adjoin_le_zinv hP (cxfts_remNeg_mem_adjoin hβ v j)
  have hu : valLF β (cxftbClose F (Nat.succ_pos _)) ∈ ZInv β :=
    adjoin_le_zinv hP (valLF_mem_adjoin _)
  have hy : ccharRemNeg β (v : ℝ) 0 + valLF β (cxftbClose F (Nat.succ_pos _)) ∈ ZInv β :=
    Subalgebra.add_mem _ (hz 0) hu
  have hβZ : β ∈ ZInv β := mem_zinv_self hP.1 (by linarith)
  have hby : β ^ m * (ccharRemNeg β (v : ℝ) 0 + valLF β (cxftbClose F (Nat.succ_pos _))) ∈
      ZInv β := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβZ _) hy
  have e : β ^ m * ccharRemNeg β (v : ℝ) 0 - ccharRemNeg β (v : ℝ) m +
      β ^ m * valLF β (cxftbClose F (Nat.succ_pos _)) =
      β ^ m * (ccharRemNeg β (v : ℝ) 0 + valLF β (cxftbClose F (Nat.succ_pos _))) +
        -ccharRemNeg β (v : ℝ) m := by ring
  rw [e, F.xi_add hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) hby (Subalgebra.neg_mem _ (hz m)),
    cxfts_xi_neg hW hP F (hz m), xi_mul_pow hW hP F hy m, pow_add]
  group


end Neg

end GelfondSarnak.PisotNumeration
