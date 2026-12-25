import GelfondSarnak.Pisot.TrialFirst

/-!
# A successful class from protected cuts (Appendix E, proof of Lemma `d:pisot-trial`)

"With the first word forced by the box and the second word reset at the protected cuts, the
four quadruple members of every contact lie in the class of the base pair, and the class
contracts."

* `shiftAt s₁ s₂ a τ = [a] s₁ + [τ] s₂`.
* `two_lattice`, `two_tiny`, `tiny_lattice`: two displacements at one protected cut.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The displacement `[a] s₁ + [τ] s₂`. -/
def shiftAt (s₁ s₂ : ℝ) (a τ : Bool) : ℝ := (if a then s₁ else 0) + (if τ then s₂ else 0)

omit [Fact (IsIntegral ℤ β)] in
theorem shiftAt_nonneg {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (a τ : Bool) :
    0 ≤ shiftAt s₁ s₂ a τ := by
  unfold shiftAt; split_ifs <;> linarith

namespace ResetData

variable {ω : List ℕ} (D : ResetData β ω)

/-- A lattice displacement at a cut. -/
def IsLattice (h : ℕ) (s : ℝ) : Prop :=
  ∃ c' : Fin (dimP β) → ℤ, s / β ^ h = ∑ k, (c' k : ℝ) * β ^ (k : ℕ) ∧
    ∀ j, |physPoint β (s / β ^ h) j - c' j| < D.ε / 8

/-- A tiny displacement at a cut. -/
def IsTiny (h : ℕ) (s : ℝ) : Prop := ∀ j, |physPoint β (s / β ^ h) j| < D.ε / 8

theorem two_lattice (hβ : 1 < β) {x s₁ s₂ : ℝ} (hx : 0 ≤ x) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {h : ℕ}
    (hh : D.J₀ ≤ h) {c : Fin (dimP β) → ℤ} (hb : D.NearBox x h c (D.ε / 4))
    (hl₁ : D.IsLattice h s₁) (hl₂ : D.IsLattice h s₂) (a τ : Bool) :
    (∃ c'', D.NearBox (x + shiftAt s₁ s₂ a τ) h c'' D.ε) ∧
      rh β (x + shiftAt s₁ s₂ a τ) (h - D.J₀) = rh β x (h - D.J₀) := by
  have hε := D.hε
  obtain ⟨c₁, hc₁, hd₁⟩ := hl₁
  obtain ⟨c₂, hc₂, hd₂⟩ := hl₂
  have step1 := D.lattice' hβ hx hs₁ hh hb c₁ hc₁ hd₁ (by linarith) (by linarith)
  cases a <;> cases τ <;> simp only [shiftAt, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, ← add_assoc]
  · exact ⟨⟨c, D.nearBox_mono hb (by linarith)⟩, by simp⟩
  · obtain ⟨h1, h2⟩ := D.lattice' hβ hx hs₂ hh hb c₂ hc₂ hd₂ (by linarith) (by linarith)
    exact ⟨⟨_, D.nearBox_mono h1 (by linarith)⟩, h2⟩
  · exact ⟨⟨_, D.nearBox_mono step1.1 (by linarith)⟩, step1.2⟩
  · obtain ⟨h1, h2⟩ := D.lattice' hβ (by linarith) hs₂ hh step1.1 c₂ hc₂ hd₂ (by linarith)
      (by linarith)
    refine ⟨⟨_, D.nearBox_mono h1 (by linarith)⟩, ?_⟩
    rw [h2, step1.2]

theorem two_tiny (hP : IsPisot β) {x s₁ s₂ : ℝ} (hx : 0 ≤ x) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {h : ℕ} (hh : D.J₀ ≤ h) {c : Fin (dimP β) → ℤ} (hb : D.NearBox x h c (D.ε / 4))
    (ht₁ : D.IsTiny h s₁) (ht₂ : D.IsTiny h s₂) (a τ : Bool) :
    D.NearBox (x + shiftAt s₁ s₂ a τ) h c D.ε ∧
      ∀ i, h - D.J₀ ≤ i → digitAt β (x + shiftAt s₁ s₂ a τ) i = digitAt β x i := by
  have hε := D.hε
  have step1 := D.tiny' hP hx hs₁ hh hb ht₁ (by linarith) (by linarith)
  cases a <;> cases τ <;> simp only [shiftAt, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, ← add_assoc]
  · exact ⟨D.nearBox_mono hb (by linarith), by simp⟩
  · obtain ⟨h1, -, h3⟩ := D.tiny' hP hx hs₂ hh hb ht₂ (by linarith) (by linarith)
    exact ⟨D.nearBox_mono h1 (by linarith), h3⟩
  · exact ⟨D.nearBox_mono step1.1 (by linarith), step1.2.2⟩
  · obtain ⟨h1, -, h3⟩ := D.tiny' hP (by linarith) hs₂ hh step1.1 ht₂ (by linarith)
      (by linarith)
    refine ⟨D.nearBox_mono h1 (by linarith), fun i hi => ?_⟩
    rw [h3 i hi, step1.2.2 i hi]

/-- A tiny and a lattice displacement at one cut: below the cut the digits depend only on the
first, above it only on the second. -/
theorem tiny_lattice (hP : IsPisot β) {x s₁ s₂ : ℝ} (hx : 0 ≤ x) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {h : ℕ} (hh : D.J₀ ≤ h) {c : Fin (dimP β) → ℤ} (hb : D.NearBox x h c (D.ε / 4))
    (ht₁ : D.IsTiny h s₁) (hl₂ : D.IsLattice h s₂) (a τ : Bool) :
    (∃ c'', D.NearBox (x + shiftAt s₁ s₂ a τ) h c'' D.ε) ∧
      (∀ i, i < h - D.J₀ → digitAt β (x + shiftAt s₁ s₂ a τ) i =
        digitAt β (x + shiftAt s₁ s₂ a false) i) ∧
      ∀ i, h - D.J₀ ≤ i → digitAt β (x + shiftAt s₁ s₂ a τ) i =
        digitAt β (x + shiftAt s₁ s₂ false τ) i := by
  have hβ : 1 < β := hP.2.1
  have hε := D.hε
  obtain ⟨c₂, hc₂, hd₂⟩ := hl₂
  have stepA := D.tiny' hP hx hs₁ hh hb ht₁ (by linarith) (by linarith)
  have stepT := D.lattice' hβ hx hs₂ hh hb c₂ hc₂ hd₂ (by linarith) (by linarith)
  cases a <;> cases τ <;> simp only [shiftAt, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, ← add_assoc]
  · exact ⟨⟨c, D.nearBox_mono hb (by linarith)⟩, by simp, by simp⟩
  · refine ⟨⟨_, D.nearBox_mono stepT.1 (by linarith)⟩, fun i hi => ?_, by simp⟩
    exact low_eq_of_rh_eq hβ (by linarith) hx stepT.2 hi
  · exact ⟨⟨c, D.nearBox_mono stepA.1 (by linarith)⟩, by simp, stepA.2.2⟩
  · have hAT := D.lattice' hβ (by linarith) hs₂ hh stepA.1 c₂ hc₂ hd₂ (by linarith)
      (by linarith)
    have hTA := D.tiny' hP (by linarith) hs₁ hh stepT.1 ht₁ (by linarith) (by linarith)
    refine ⟨⟨_, D.nearBox_mono hAT.1 (by linarith)⟩, fun i hi => ?_, fun i hi => ?_⟩
    · exact low_eq_of_rh_eq hβ (by linarith) (by linarith) hAT.2 hi
    · rw [show x + s₁ + s₂ = x + s₂ + s₁ by ring]
      exact hTA.2.2 i hi

end ResetData

/-! ### Band words from resets -/

omit [Fact (IsIntegral ℤ β)] in
/-- A run of `g₀` zero digits ending at the band index `e` is a band split run. -/
theorem band_zero_run {x : ℝ} {k C₀ e : ℕ} (he : g0 β ≤ e) (he' : e ≤ 2 * C₀)
    (h : ∀ i, i < g0 β → digitAt β x (k - C₀ + (e - g0 β + i)) = 0) :
    ((bandWord β x k C₀).take e).drop (e - g0 β) = List.replicate (g0 β) 0 := by
  refine List.ext_getElem (by simp [length_bandWord]; omega) fun i h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_take, List.getElem_replicate]
  rw [getElem_bandWord, h i (by simpa using h2)]
  rfl

/-- The padding of `z`: its top `g₀` letters vanish. -/
theorem padded_getElem {q : ℕ} {z : List (Fin q)} (hz : Padded β z) {i : ℕ} (hi : i < z.length)
    (hi' : z.length - g0 β ≤ i) : (z[i] : ℕ) = 0 :=
  hz.2 _ (List.mem_iff_getElem.2 ⟨i - (z.length - g0 β), by simp; omega, by
    simp [List.getElem_drop, show z.length - g0 β + (i - (z.length - g0 β)) = i by omega]⟩)

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- A reset for `z^rev` at `h` writes `z` into the band at `[h − J₀ − K − |z| − b, …)`. -/
theorem band_window (hP : IsPisot β) {z : List (Dig β)}
    (D : ResetData β (z.map Fin.val).reverse) {x : ℝ} (hx : 0 ≤ x) {h k C₀ : ℕ}
    (hh : D.J₀ + D.K + z.length + (k - C₀) ≤ h) (htop : h - D.J₀ - D.K - (k - C₀) ≤ 2 * C₀)
    {c : Fin (dimP β) → ℤ} (hb : D.NearBox x h c D.ε) :
    mid (h - D.J₀ - D.K - z.length - (k - C₀)) (h - D.J₀ - D.K - z.length - (k - C₀) + z.length)
      (bandWord β x k C₀) = z := by
  obtain ⟨hw, -⟩ := D.window hP hx (by omega) hb
  refine mid_band_eq_word z (by omega) fun i hi => ?_
  rw [show k - C₀ + (h - D.J₀ - D.K - z.length - (k - C₀) + i) =
    h - D.J₀ - D.K - z.length + i by omega]
  exact hw i hi

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`, "Strict contraction" for one box: if the
first word is the designed word and the second word `x₂` is reset at a lower zero run, a lower
cut, an inner cut for every contact, an upper cut and an upper zero run, with the first-word
changes moving `x₂` by lattice displacements at the lower cut, tiny ones at the upper cut, and at
the inner cut of contact `e` by a tiny `a`-displacement and a lattice `τ`-displacement, then the
band pair lies in a contracting class. -/
theorem contracts_of_resets (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) (X : Design Fr)
    {p q C₀ k L R : ℕ} (hp : 0 < p) (hk : C₀ ≤ k)
    (hlen : L + 2 * Fr.z.length + (X.regions baseSel).length + R = 2 * C₀)
    (hg : g0 β ≤ 2 * C₀ / 3) (hL : 2 * C₀ / 3 ≤ L) (hR : 2 * C₀ / 3 ≤ R)
    (D : ResetData β (Fr.z.map Fin.val).reverse) {x₂ : ℝ} (hx₂ : 0 ≤ x₂)
    (sa sτ : ℕ → ℝ) (hsa : ∀ e, 0 ≤ sa e) (hsτ : ∀ e, 0 ≤ sτ e)
    (δK : ℕ → Bool → Bool → Fld β) (hδi : ∀ e a τ, IsIntegral ℤ (δK e a τ))
    (hδp : ∀ e, e < X.nc → ∀ a τ, valLF β (X.word L R (varSel e a τ)) -
      valLF β (X.word L R baseSel) = p * (δK e a τ : ℝ))
    (hδs : ∀ e a τ, shiftAt (sa e) (sτ e) a τ = q * β ^ (k - C₀) * (δK e a τ : ℝ))
    (hadd : ∀ e, e < X.nc → valLF β (X.word L R (varSel e true true)) +
      valLF β (X.word L R baseSel) = valLF β (X.word L R (varSel e true false)) +
        valLF β (X.word L R (varSel e false true)))
    {h₁ h₂ h₄ h₅ : ℕ} {hin : ℕ → ℕ} {c₁ c₂ c₄ c₅ : Fin (dimP β) → ℤ}
    {cin : ℕ → Fin (dimP β) → ℤ}
    (hb₁ : D.NearBox x₂ h₁ c₁ (D.ε / 4)) (hb₂ : D.NearBox x₂ h₂ c₂ (D.ε / 4))
    (hb₄ : D.NearBox x₂ h₄ c₄ (D.ε / 4)) (hb₅ : D.NearBox x₂ h₅ c₅ (D.ε / 4))
    (hbin : ∀ e, e < X.nc → D.NearBox x₂ (hin e) (cin e) (D.ε / 4))
    (p₁ : D.J₀ + D.K + Fr.z.length + (k - C₀) ≤ h₁)
    (p₁' : h₁ ≤ D.J₀ + D.K + (k - C₀) + 2 * C₀ / 3)
    (p₂ : (k - C₀) + 2 * C₀ / 3 + D.J₀ ≤ h₂)
    (p₄ : (k - C₀) + 2 * C₀ / 3 + D.J₀ + D.K + Fr.z.length ≤ h₄)
    (p₄' : h₄ ≤ (k - C₀) + (2 * C₀ - 2 * C₀ / 3) + D.J₀ + D.K)
    (p₅ : D.J₀ + D.K + (k - C₀) + (2 * C₀ - 2 * C₀ / 3) + g0 β ≤ h₅)
    (p₅' : h₅ ≤ D.J₀ + D.K + (k - C₀) + 2 * C₀)
    (pin : ∀ e, e < X.nc → (k - C₀) + 2 * C₀ / 3 + D.J₀ + D.K + Fr.z.length ≤ hin e)
    (pin' : ∀ e, e < X.nc → hin e ≤ (k - C₀) + (2 * C₀ - 2 * C₀ / 3) + D.J₀ + D.K)
    (hl₂ : ∀ e, e < X.nc → D.IsLattice h₂ (sa e) ∧ D.IsLattice h₂ (sτ e))
    (hl₄ : ∀ e, e < X.nc → D.IsTiny h₄ (sa e) ∧ D.IsTiny h₄ (sτ e))
    (hlin : ∀ e, e < X.nc → D.IsTiny (hin e) (sa e) ∧ D.IsLattice (hin e) (sτ e))
    (hK : Fr.frameK ≤ Subgroup.closure (Set.range fun e : Fin X.nc => Fr.certGen (X.Y e))) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      Contracts Fr p q C₀ ε₁ (bandCls M p q C₀) (X.word L R baseSel, bandWord β x₂ k C₀) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  have hε := D.hε
  have hzg : g0 β ≤ Fr.z.length := Fr.padded.1
  have hC₃ : 2 * C₀ / 3 ≤ 2 * C₀ := Nat.div_le_self _ _
  set y : ℕ → Bool → Bool → ℝ := fun e a τ => x₂ + shiftAt (sa e) (sτ e) a τ with hy
  have hy0 : ∀ e a τ, 0 ≤ y e a τ := fun e a τ =>
    add_nonneg hx₂ (shiftAt_nonneg (hsa e) (hsτ e) a τ)
  -- the split points of the base pair
  have hzero : ∀ {h : ℕ} {c : Fin (dimP β) → ℤ}, D.NearBox x₂ h c D.ε →
      D.J₀ + D.K + Fr.z.length ≤ h → ∀ i, i < g0 β →
        digitAt β x₂ (h - D.J₀ - D.K - g0 β + i) = 0 := by
    intro h c hb hh i hi
    obtain ⟨hw, -⟩ := D.window hP hx₂ hh hb
    have := hw (Fr.z.length - g0 β + i) (by omega)
    rw [show h - D.J₀ - D.K - Fr.z.length + (Fr.z.length - g0 β + i) =
      h - D.J₀ - D.K - g0 β + i by omega] at this
    rw [this]
    exact padded_getElem Fr.padded (by omega) (by omega)
  have hsplit2 : BandSplit β C₀ (bandWord β x₂ k C₀) (h₁ - D.J₀ - D.K - (k - C₀))
      (h₅ - D.J₀ - D.K - (k - C₀)) := by
    refine ⟨length_bandWord _ _ _, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · refine band_zero_run (by omega) (by omega) fun i hi => ?_
      rw [show k - C₀ + (h₁ - D.J₀ - D.K - (k - C₀) - g0 β + i) =
        h₁ - D.J₀ - D.K - g0 β + i by omega]
      exact hzero (D.nearBox_mono hb₁ (by linarith)) (by omega) i hi
    · refine band_zero_run (by omega) (by omega) fun i hi => ?_
      rw [show k - C₀ + (h₅ - D.J₀ - D.K - (k - C₀) - g0 β + i) =
        h₅ - D.J₀ - D.K - g0 β + i by omega]
      exact hzero (D.nearBox_mono hb₅ (by linarith)) (by omega) i hi
  have hsplit1 : BandSplit β C₀ (X.word L R baseSel) (2 * C₀ / 3) (2 * C₀) :=
    X.bandSplit_word baseSel hlen hg hL hR
  have hw : Elig β C₀ (X.word L R baseSel, bandWord β x₂ k C₀) :=
    ⟨(X.fullLegal_word hP L R baseSel).legalLF, legalLF_bandWord hβ hx₂ k C₀, ⟨_, _, hsplit1⟩,
      ⟨_, _, hsplit2⟩⟩
  have hc1 := bandSplit_canon ⟨_, _, hsplit1⟩
  have hc2 := bandSplit_canon ⟨_, _, hsplit2⟩
  set e₁ := lowSplit β C₀ (X.word L R baseSel) with he₁def
  set f₁ := highSplit β C₀ (X.word L R baseSel) with hf₁def
  set e₂ := lowSplit β C₀ (bandWord β x₂ k C₀) with he₂def
  set f₂ := highSplit β C₀ (bandWord β x₂ k C₀) with hf₂def
  obtain ⟨-, he₁g, he₁, hf₁, hf₁', -, -⟩ := hc1
  obtain ⟨-, he₂g, he₂, hf₂, hf₂', -, -⟩ := hc2
  -- digits of the variants at the lower and upper cuts
  have hlow : ∀ e, e < X.nc → ∀ a τ, rh β (y e a τ) (h₂ - D.J₀) = rh β x₂ (h₂ - D.J₀) :=
    fun e he a τ => (D.two_lattice hβ hx₂ (hsa e) (hsτ e) (by omega) hb₂ (hl₂ e he).1
      (hl₂ e he).2 a τ).2
  have hup : ∀ e, e < X.nc → ∀ a τ, D.NearBox (y e a τ) h₄ c₄ D.ε ∧
      ∀ i, h₄ - D.J₀ ≤ i → digitAt β (y e a τ) i = digitAt β x₂ i :=
    fun e he a τ => D.two_tiny hP hx₂ (hsa e) (hsτ e) (by omega) hb₄ (hl₄ e he).1
      (hl₄ e he).2 a τ
  have hupd : ∀ e, e < X.nc → ∀ a τ i, h₄ - D.J₀ - D.K ≤ i →
      digitAt β (y e a τ) i = digitAt β x₂ i := by
    intro e he a τ i hi
    by_cases hi' : h₄ - D.J₀ ≤ i
    · exact (hup e he a τ).2 i hi'
    · obtain ⟨-, hz1⟩ := D.window hP (hy0 e a τ) (by omega) (hup e he a τ).1
      obtain ⟨-, hz2⟩ := D.window hP hx₂ (by omega) (D.nearBox_mono hb₄ (by linarith))
      have e1 := hz1 (i - (h₄ - D.J₀ - D.K)) (by omega)
      have e2 := hz2 (i - (h₄ - D.J₀ - D.K)) (by omega)
      rw [show h₄ - D.J₀ - D.K + (i - (h₄ - D.J₀ - D.K)) = i by omega] at e1 e2
      rw [e1, e2]
  have hag2 : ∀ e, e < X.nc → ∀ a τ,
      AgreeThirds C₀ (bandWord β x₂ k C₀) (bandWord β (y e a τ) k C₀) := by
    intro e he a τ
    refine agreeThirds_bandWord (fun i hi => ?_) (fun i hi hi' => ?_)
    · exact low_eq_of_rh_eq hβ hx₂ (hy0 e a τ) (hlow e he a τ).symm (by omega)
    · exact (hupd e he a τ _ (by omega)).symm
  -- the class members
  have hcls : ∀ e, e < X.nc → ∀ a τ, ClassRel M p q C₀
      (X.word L R baseSel, bandWord β x₂ k C₀)
      (X.word L R (varSel e a τ), bandWord β (y e a τ) k C₀) := by
    intro e he a τ
    have hag1 : AgreeThirds C₀ (X.word L R baseSel) (X.word L R (varSel e a τ)) :=
      X.agreeThirds_word _ _ hlen hL hR
    have hs1' := X.bandSplit_word (varSel e a τ) hlen hg hL hR
    have hs2' := hsplit2.of_agree (hag2 e he a τ)
    refine ⟨hw, ⟨(X.fullLegal_word hP L R _).legalLF, legalLF_bandWord hβ (hy0 e a τ) k C₀,
      ⟨_, _, hs1'⟩, ⟨_, _, hs2'⟩⟩, hag1, hag2 e he a τ, fun U hU => ⟨?_, ?_⟩, δK e a τ,
      hδi e a τ, hδp e he a τ, ?_⟩
    · show (lowFirst M).image U (mid e₁ f₁ (X.word L R (varSel e a τ))) =
        (lowFirst M).image U (mid e₁ f₁ (X.word L R baseSel))
      rw [X.mid_word _ (by omega) (by omega) (by omega),
        X.mid_word _ (by omega) (by omega) (by omega), X.image_mid hP hU, X.image_mid hP hU]
    · show (lowFirst M).image U (mid e₂ f₂ (bandWord β (y e a τ) k C₀)) =
        (lowFirst M).image U (mid e₂ f₂ (bandWord β x₂ k C₀))
      refine second_image Fr hP (legalLF_bandWord hβ hx₂ k C₀)
        (legalLF_bandWord hβ (hy0 e a τ) k C₀) (c := h₄ - D.J₀ - D.K - Fr.z.length - (k - C₀))
        (by omega) (by omega) ?_ ?_ ?_ U hU
      · exact band_window hP D hx₂ (by omega) (by omega) (D.nearBox_mono hb₄ (by linarith))
      · exact band_window hP D (hy0 e a τ) (by omega) (by omega) (hup e he a τ).1
      · refine mid_band_congr (by omega) fun i hi hi' => ?_
        exact hupd e he a τ _ (by omega)
    · have hY : Yh β (y e a τ) (k + C₀) = Yh β x₂ (k + C₀) :=
        Yh_eq_of_digits hβ (hy0 e a τ) hx₂ fun i hi => hupd e he a τ i (by omega)
      have hr : rh β (y e a τ) (k - C₀) = rh β x₂ (k - C₀) :=
        rh_eq_of_le hβ (hy0 e a τ) hx₂ (hlow e he a τ) (by omega)
      rw [valLF_band_sub hβ hx₂ (hy0 e a τ) hk hY hr]
      have hsub : y e a τ - x₂ = q * β ^ (k - C₀) * (δK e a τ : ℝ) := by
        rw [hy]; simp only [add_sub_cancel_left]; exact hδs e a τ
      rw [hsub]
      field_simp
  -- the second-factor quotient
  have htau : ∀ U₂, MinImage (lowFirst M) β U₂ → ∀ e : Fin X.nc,
      Fr.toPerm (Fr.gAct U₂ (mid e₂ f₂ (bandWord β (y e true true) k C₀))) *
          (Fr.toPerm (Fr.gAct U₂ (mid e₂ f₂ (bandWord β (y e true false) k C₀))))⁻¹ =
        Fr.toPerm (Fr.gAct U₂ (mid e₂ f₂ (bandWord β (y e false true) k C₀))) *
          (Fr.toPerm (Fr.gAct U₂ (mid e₂ f₂ (bandWord β (y e false false) k C₀))))⁻¹ := by
    intro U₂ hU₂ e
    have he := e.2
    have hpi := pin e he
    have hpi' := pin' e he
    have htl := fun a τ => D.tiny_lattice hP hx₂ (hsa e) (hsτ e) (by omega) (hbin e he)
      (hlin e he).1 (hlin e he).2 a τ
    refine second_tau Fr hP (w := fun a τ => bandWord β (y e a τ) k C₀)
      (c := hin e - D.J₀ - D.K - Fr.z.length - (k - C₀))
      (fun a τ => legalLF_bandWord hβ (hy0 e a τ) k C₀)
      (fun a τ => (bandSplit_canon ⟨_, _, hsplit2⟩).of_agree (hag2 e he a τ)) (by omega) (by omega)
      (fun a τ => ?_) (fun a τ => ?_) (fun a τ => ?_) U₂ hU₂
    · obtain ⟨c'', hc''⟩ := (htl a τ).1
      exact band_window hP D (hy0 e a τ) (by omega) (by omega) hc''
    · refine mid_band_congr (by omega) fun i hi hi' => ?_
      exact (htl a τ).2.1 _ (by omega)
    · refine mid_band_congr (by omega) fun i hi hi' => ?_
      by_cases hi'' : hin e - D.J₀ ≤ k - C₀ + i
      · exact (htl a τ).2.2 _ hi''
      · obtain ⟨c₁', hc₁'⟩ := (htl a τ).1
        obtain ⟨c₂', hc₂'⟩ := (htl false τ).1
        obtain ⟨-, hz1⟩ := D.window hP (hy0 e a τ) (by omega) hc₁'
        obtain ⟨-, hz2⟩ := D.window hP (hy0 e false τ) (by omega) hc₂'
        have e1 := hz1 (k - C₀ + i - (hin e - D.J₀ - D.K)) (by omega)
        have e2 := hz2 (k - C₀ + i - (hin e - D.J₀ - D.K)) (by omega)
        rw [show hin e - D.J₀ - D.K + (k - C₀ + i - (hin e - D.J₀ - D.K)) = k - C₀ + i by omega]
          at e1 e2
        rw [e1, e2]
  -- the first-factor double quotients
  set t := f₁ - (L + 2 * Fr.z.length + (X.regions baseSel).length) with ht
  have hKq : ∀ U₁, MinImage (lowFirst M) β U₁ → Fr.frameK ≤ Subgroup.closure (Set.range
      fun e : Fin X.nc =>
        Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ (X.word L R (varSel e true true)))) *
          (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ (X.word L R (varSel e true false)))))⁻¹ *
        (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ (X.word L R (varSel e false true)))) *
          (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ (X.word L R (varSel e false false)))))⁻¹)⁻¹) := by
    intro U₁ hU₁
    have hfun : (fun e : Fin X.nc =>
        Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ (X.word L R (varSel e true true)))) *
          (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ (X.word L R (varSel e true false)))))⁻¹ *
        (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ (X.word L R (varSel e false true)))) *
          (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ (X.word L R (varSel e false false)))))⁻¹)⁻¹) =
        fun e : Fin X.nc => Fr.toPerm (Fr.gAct Fr.V0 (zs β t)) * Fr.certGen (X.Y e) *
          (Fr.toPerm (Fr.gAct Fr.V0 (zs β t)))⁻¹ := by
      funext e
      simp only [X.mid_word _ (show e₁ ≤ L by omega) (show L + 2 * Fr.z.length +
        (X.regions baseSel).length ≤ f₁ by omega) (show f₁ ≤ L + 2 * Fr.z.length +
        (X.regions baseSel).length + R by omega)]
      exact X.dq_mid hP hU₁ e.2 _ _
    rw [hfun]
    exact Fr.frameK_le_conj _ (Fr.toPerm_gAct_mem Fr.V0_minImage
      (fullLegal_zeros hβ0 _ _)) hK
  -- the quadruples
  obtain ⟨ε₁, hε₁, hc⟩ := contracts_of_quads (M := M) (p := p) (q := q) (C₀ := C₀) hP hp Fr hw
    (Ec := Fin X.nc)
    (fun e a τ => (X.word L R (varSel e a τ), bandWord β (y e a τ) k C₀))
    (fun e a τ => hcls e e.2 a τ)
    (fun e => by
      show valLF β (X.word L R (varSel e true true)) + valLF β (X.word L R (varSel e false false)) =
        valLF β (X.word L R (varSel e true false)) + valLF β (X.word L R (varSel e false true))
      rw [varSel_ff]; exact hadd e e.2)
    htau hKq
  exact ⟨ε₁, hε₁, hc⟩

end

end GelfondSarnak.Pisot
