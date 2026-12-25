import GelfondSarnak.Pisot.TrialDesign

/-!
# Lemma `d:pisot-trial` (Appendix E): assembly

"Fix the first word `D₁` and its reset box. Its `p^{−1}ℤ^d`-translates cut the box of `x` into
`p^d` boxes. For every shift `z` and center `k`, the second points at the test levels of the boxes
form a translated mesh; a box passing every test exists. On it the first band word is `D₁`, the
second is reset at the protected cuts, and the class contracts."

* `box_contracts`: for fixed `(p, q)`, design and layout, every `(z, k)` has a contracting box.
* `trial_for_pq`: the conclusion of `PisotTrial` for fixed `(p, q)`.
* `pisotTrial_of`: Lemma `d:pisot-trial` from the weak finiteness property.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]
variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The depths of the tests: lower zero-run, upper zero-run, lower cut, upper cut and the inner
cuts. -/
def testTop {Fr : PisotFrame (lowFirst M) β} (X : Design Fr) (b J K Lt L Gs G₂ W : ℕ) :
    ℕ → ℕ
  | 0 => b + J + K + Fr.z.length + W
  | 1 => b + J + K + 4 * Lt + g0 β + W
  | 2 => b + L - Gs
  | 3 => b + X.top L + G₂ + W
  | t + 4 => b + X.slot L t + (X.Y t false false).length - Gs

open Classical in
/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: for fixed `(p, q)`, a design `X` with
certificate data and the layout `C₀ = 3L_t`, `L = 2L_t + G`, every shift `z` and center `k ≥ C₀`
have a box among the `p^d` translates of the reset box of `D₁` on which the band pair contracts. -/
theorem box_contracts (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) (X : Design Fr)
    {p q : ℕ} (hp : 0 < p) (hqp : q < p) (hpq : Nat.Coprime q p) {η : ℝ} {Ds : Finset (Fld β)}
    (Cd : CertData X p η Ds) (D₂ : ResetData β (Fr.z.map Fin.val).reverse)
    {Elat Cw Cδ εc Ephys A₀ εm ηm : ℝ} {Gs G₂ W T g₀ : ℕ}
    (hc : LatCheck (β := β) Elat Cw Cδ εc Gs)
    (hEphys : ∀ (t : ℝ) (k : Fin (dimP β)), |physPoint β t k| ≤ Ephys * |t|) (hE0 : 0 ≤ Ephys)
    (hCδ : ∀ e, e < X.nc → ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (Cd.δ e)‖ ≤ Cδ)
    (hMΔ : ∀ e, e < X.nc → ∀ g, Gs ≤ g → β ^ g * (Cd.δ e : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ))
    (hlat : Elat * (εc * ((2 * Cw + Cδ) * (X.nr + 1))) < D₂.ε / 8)
    (htiny : Ephys * (η * β ^ (Gs + W)) < D₂.ε / 8) (hG₂ : Ephys < D₂.ε / 8 * β ^ G₂)
    (hA : ∀ (n : ℕ) (l : Fin (dimP β) → ℝ) (r : ℝ), (∀ k, |l k| ≤ r) →
      ∀ j, |(Amul^[n] l) j| ≤ A₀ ^ n * r) (hA₀ : 1 ≤ A₀)
    (hεm : εm ≤ D₂.ε / 8)
    (hcount : ∀ (n : ℕ) (y₀ : Fin (dimP β) → ℝ),
      ((((Finset.univ : Finset (Fin (dimP β) → Fin p)).filter fun c =>
        ∀ i : Fin T, ∃ j, εm ≤ dZ ((Amul^[n + (i : ℕ) * g₀] (meshV p y₀ c)) j - D₂.ctr j)).card :
          ℕ) : ℝ) ≤ ηm * (p : ℝ) ^ dimP β)
    (hNη : ((X.nc + 4 : ℕ) : ℝ) * ηm < 1) (hWT : T * g₀ ≤ W)
    {C₀ L R Lt Gl : ℕ} (hC₀ : C₀ = 3 * Lt) (hLdef : L = 2 * Lt + Gl)
    (hGl : D₂.J₀ + D₂.K + Fr.z.length + Gs + W + g0 β ≤ Gl)
    (hLt : Gl + 2 * Fr.z.length + (X.regions baseSel).length + G₂ + W ≤ Lt)
    (hRdef : L + 2 * Fr.z.length + (X.regions baseSel).length + R = 2 * C₀)
    (D₁ : ResetData β ((X.word L R baseSel ++ zs β (D₂.J₀ + D₂.K)).map Fin.val).reverse)
    {B : ℕ} (hB : B = C₀ + D₁.J₀ + D₁.K + (D₂.J₀ + D₂.K))
    {εb : ℝ} (hεb0 : 0 < εb) (hεb1 : p * εb ≤ D₁.ε)
    (hεb2 : q * (A₀ ^ (B + C₀) * εb) ≤ D₂.ε / 8)
    (hK : Fr.frameK ≤ Subgroup.closure (Set.range fun e : Fin X.nc => Fr.certGen (X.Y e)))
    (z : ℝ) {k : ℕ} (hk : C₀ ≤ k) :
    ∃ P ∈ (Finset.univ : Finset (Fin (dimP β) → Fin p)).image
        (fun c₀ => fun j => (D₁.ctr j + ((c₀ j : ℕ) : ℝ)) / p),
      ∀ x : ℝ, 0 ≤ x → 0 ≤ q * x + z →
        (∀ j, dZ (physPoint β (-(x / β ^ (k + B))) j - P j) < εb) →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ Contracts Fr p q C₀ ε₁ (bandCls M p q C₀)
          (bandWord β (p * x) k C₀, bandWord β (q * x + z) k C₀) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  set b := k - C₀ with hb
  set H := k + B with hH
  set topd := testTop X b D₂.J₀ D₂.K Lt L Gs G₂ W with htopd
  set y₀ : Fin (dimP β) → ℝ := fun j => q * D₁.ctr j / p + physPoint β (-(z / β ^ H)) j with hy₀
  obtain ⟨c', hc'⟩ := exists_good_mesh hp hcount hNη (fun t => H - topd t) y₀
  obtain ⟨c₀, hcc⟩ := exists_residue hp hpq c'
  refine ⟨fun j => (D₁.ctr j + ((c₀ j : ℕ) : ℝ)) / p,
    Finset.mem_image.2 ⟨c₀, Finset.mem_univ _, rfl⟩, ?_⟩
  intro x hx hx₂ hbox
  -- the first word
  have hpx : 0 ≤ (p : ℝ) * x := by positivity
  obtain ⟨c₁, hc₁⟩ := D₁.nearBox_mul hp (fun j => ((c₀ j : ℕ) : ℤ)) (by
    intro j; simp only [Int.cast_natCast]; exact hbox j) hεb1
  have hw1 : bandWord β (p * x) k C₀ = X.word L R baseSel := by
    refine bandWord_of_window hP D₁ hpx hk (by rw [X.length_word]; omega) (c := c₁) ?_
    rw [show k + C₀ + D₁.J₀ + D₁.K + (D₂.J₀ + D₂.K) = H by omega]
    exact hc₁
  -- the tests of the second word
  have htest : ∀ t, t < X.nc + 4 → topd t ≤ H → W ≤ topd t → b ≤ topd t - W →
      ∃ h c, topd t - W ≤ h ∧ h ≤ topd t ∧ D₂.NearBox (q * x + z) h c (D₂.ε / 4) := by
    intro t ht htH htW hbt
    obtain ⟨i, hi⟩ := hc' t ht
    have hig : (i : ℕ) * g₀ ≤ W := (Nat.mul_le_mul_right g₀ i.2.le).trans hWT
    have hHh : H - (topd t - (i : ℕ) * g₀) = H - topd t + (i : ℕ) * g₀ := by omega
    obtain ⟨c, hcn⟩ := D₂.nearBox_affine hβ hp (h := topd t - (i : ℕ) * g₀) (by omega) D₁.ctr c₀
      c' hcc hbox hA (by
        refine le_trans ?_ hεb2
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hA₀ (by omega)) hεb0.le) (Nat.cast_nonneg q)) (by
        intro j; rw [hHh]; exact (hi j).trans_le hεm)
    exact ⟨_, c, by omega, by omega, hcn⟩
  have hz := Fr.padded.1
  have htop : X.top L = L + 2 * Fr.z.length + (X.regions baseSel).length := rfl
  obtain ⟨h₁, c₁', h₁lo, h₁hi, hb₁⟩ := htest 0 (by omega) (by simp only [htopd, testTop]; omega)
    (by simp only [htopd, testTop]; omega) (by simp only [htopd, testTop]; omega)
  obtain ⟨h₅, c₅, h₅lo, h₅hi, hb₅⟩ := htest 1 (by omega) (by simp only [htopd, testTop]; omega)
    (by simp only [htopd, testTop]; omega) (by simp only [htopd, testTop]; omega)
  obtain ⟨h₂, c₂, h₂lo, h₂hi, hb₂⟩ := htest 2 (by omega) (by simp only [htopd, testTop]; omega)
    (by simp only [htopd, testTop]; omega) (by simp only [htopd, testTop]; omega)
  obtain ⟨h₄, c₄, h₄lo, h₄hi, hb₄⟩ := htest 3 (by omega) (by simp only [htopd, testTop]; omega)
    (by simp only [htopd, testTop]; omega) (by simp only [htopd, testTop]; omega)
  have hinner : ∀ e, ∃ h c, e < X.nc → topd (e + 4) - W ≤ h ∧ h ≤ topd (e + 4) ∧
      D₂.NearBox (q * x + z) h c (D₂.ε / 4) := by
    intro e
    by_cases he : e < X.nc
    · have h1 := X.slot_add_le he L
      have h2 := X.le_slot L e
      obtain ⟨h, c, hlo, hhi, hbn⟩ := htest (e + 4) (by omega)
        (by simp only [htopd, testTop]; omega) (by simp only [htopd, testTop]; omega)
        (by simp only [htopd, testTop]; omega)
      exact ⟨h, c, fun _ => ⟨hlo, hhi, hbn⟩⟩
    · exact ⟨0, 0, fun h => absurd h he⟩
  choose hin cin hhin using hinner
  simp only [htopd, testTop] at h₁lo h₁hi h₅lo h₅hi h₂lo h₂hi h₄lo h₄hi hhin
  obtain ⟨ε, hε, hcon⟩ := contracts_of_windows X Cd hP hp hqp.le D₂ hc hEphys hE0 hCδ hMΔ hlat
    htiny hG₂ hk hRdef (by omega) (by omega) (by omega) hx₂ hb₁ hb₂ hb₄ hb₅
    (fun e he => (hhin e he).2.2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun e he => by have := hhin e he; have := X.slot_add_le he L; have := X.le_slot L e; omega)
    (fun e he => by have := hhin e he; have := X.slot_add_le he L; have := X.le_slot L e; omega)
    (fun e he => by have := hhin e he; have := X.slot_add_le he L; have := X.le_slot L e; omega)
    (fun e he => by have := hhin e he; have := X.slot_add_le he L; have := X.le_slot L e; omega)
    hK
  exact ⟨ε, hε, by rw [hw1]; exact hcon⟩

/-- A common shift making `β^g δ` integral for all `δ` of a finite set. -/
theorem exists_shift_integral {Ds : Finset (Fld β)}
    (hDs : ∀ δ ∈ Ds, ∃ M : ℕ, β ^ M * (δ : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    ∃ MΔ : ℕ, ∀ δ ∈ Ds, ∀ g, MΔ ≤ g → β ^ g * (δ : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  classical
  choose! Mf hMf using hDs
  refine ⟨Ds.sup Mf, fun δ hδ g hg => ?_⟩
  have h1 : Mf δ ≤ g := (Finset.le_sup hδ).trans hg
  rw [show g = (g - Mf δ) + Mf δ by omega, pow_add, mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ beta_mem_adjoin _) (hMf δ hδ)

/-- A common bound for the conjugates of a finite set. -/
theorem exists_conj_bound (Ds : Finset (Fld β)) :
    ∃ Cδ : ℝ, 0 ≤ Cδ ∧ ∀ δ ∈ Ds, ∀ σ : Emb β, σ ≠ realEmb β → ‖σ δ‖ ≤ Cδ := by
  classical
  refine ⟨∑ δ ∈ Ds, ∑ σ : Emb β, ‖σ δ‖, by positivity, fun δ hδ σ _ => ?_⟩
  calc ‖σ δ‖ ≤ ∑ σ' : Emb β, ‖σ' δ‖ :=
        Finset.single_le_sum (f := fun σ' : Emb β => ‖σ' δ‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ σ)
    _ ≤ ∑ δ' ∈ Ds, ∑ σ' : Emb β, ‖σ' δ'‖ :=
        Finset.single_le_sum (f := fun δ' => ∑ σ' : Emb β, ‖σ' δ'‖)
          (fun _ _ => by positivity) hδ

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, Appendix E, Lemma `d:pisot-trial` ("A successful finite class"): from the weak
finiteness property. -/
theorem pisotTrial_of (hW : WeakFiniteness) : PisotTrial := by
  intro β hP hβZ
  intro S _ _ M Fr
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  -- the constants independent of `p`
  obtain ⟨D₂⟩ := exists_resetData hW hP (ω := (Fr.z.map Fin.val).reverse) Fr.legal
  have hε₂ := D₂.hε
  obtain ⟨Ds, hDs, hfam⟩ := Fr.frameK_le_family hW hP (Nat.lt_succ_self ⌊β⌋₊)
  obtain ⟨MΔ, hMΔ⟩ := exists_shift_integral (fun δ hδ => (hDs δ hδ).2)
  obtain ⟨Cδ, hCδ0, hCδ⟩ := exists_conj_bound Ds
  obtain ⟨Elat, hElat0, hElat⟩ := lattice_coords (β := β)
  obtain ⟨Ephys, hEphys0, hEphys⟩ := physPoint_abs_le (β := β)
  obtain ⟨Cw, hCw0, hCw⟩ := conj_valK_le hP
  obtain ⟨A₀, hA₀, hA⟩ := Amul_iterate_abs_le (β := β)
  obtain ⟨G₂, hG₂'⟩ := pow_unbounded_of_one_lt (Ephys * 8 / D₂.ε) hβ
  have hG₂ : Ephys < D₂.ε / 8 * β ^ G₂ := by
    rw [div_lt_iff₀ hε₂] at hG₂'; linarith
  set N₁ := Nat.card (Equiv.Perm Fr.V0) with hN₁
  have hN₁0 : 0 < N₁ := Nat.card_pos
  set εm : ℝ := min (D₂.ε / 8) (1 / 2) with hεm
  have hεm0 : 0 < εm := lt_min (by positivity) (by norm_num)
  set ηm : ℝ := 1 / (2 * ((N₁ : ℝ) + 4)) with hηm
  have hηm0 : 0 < ηm := by positivity
  obtain ⟨T, g₀, p₁, hmesh⟩ := mesh_trials_deep hβ D₂.ctr hεm0 (min_le_right _ _) hηm0
  set W := T * g₀ with hWdef
  obtain ⟨N₀, hN₀⟩ := inv_mod_p hP
  refine ⟨N₀ + p₁ + N₁, fun p q hp hp₀ _ hqp hpq => ?_⟩
  have hp0 : 0 < p := hp.pos
  have hinv := hN₀ p hp (by omega)
  obtain ⟨n, hn0, hpn, hNn⟩ := copies_count hp hN₁0 (by omega : N₁ < p)
  -- the constants depending on `p`
  set εc : ℝ := D₂.ε / (16 * (Elat + 1) * ((2 * Cw + Cδ + 1) * ((n : ℝ) + 1))) with hεcdef
  have hεc : 0 < εc := by positivity
  obtain ⟨G₀, hG₀⟩ := conj_pow_small hP hεc
  set Gs := max G₀ MΔ with hGs
  set η : ℝ := D₂.ε / (16 * (Ephys + 1) * β ^ (Gs + W)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨nc, hnc, m, Y, hcert, hK⟩ := hfam p hp0 hinv η hη
  obtain ⟨X, hXnc, hXnr, ⟨Cd⟩, hK'⟩ := exists_design hP Fr (fun δ hδ => (hDs δ hδ).1) hp0 hn0
    hpn hNn hinv hη m Y hcert hK
  -- the layout
  set Gl := D₂.J₀ + D₂.K + Fr.z.length + Gs + W + g0 β with hGl
  set Lt := Gl + 2 * Fr.z.length + (X.regions baseSel).length + G₂ + W with hLt
  set C₀ := 3 * Lt with hC₀
  set L := 2 * Lt + Gl with hL
  set R := 2 * C₀ - (L + 2 * Fr.z.length + (X.regions baseSel).length) with hR
  have hRdef : L + 2 * Fr.z.length + (X.regions baseSel).length + R = 2 * C₀ := by omega
  obtain ⟨D₁⟩ := exists_resetData hW hP
    (ω := ((X.word L R baseSel ++ zs β (D₂.J₀ + D₂.K)).map Fin.val).reverse)
    (legalLF_append_zeros hβ _ (X.fullLegal_word hP L R baseSel).legalLF _)
  have hε₁' := D₁.hε
  set B := C₀ + D₁.J₀ + D₁.K + (D₂.J₀ + D₂.K) with hB
  have hA0 : (0 : ℝ) < A₀ ^ (B + C₀) := by positivity
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  set εb : ℝ := min (D₁.ε / (2 * p)) (D₂.ε / (16 * ((q : ℝ) + 1) * A₀ ^ (B + C₀))) with hεb
  have hεb0 : 0 < εb := lt_min (by positivity) (by positivity)
  have hεb1 : p * εb ≤ D₁.ε := by
    have h1 : εb ≤ D₁.ε / (2 * p) := min_le_left _ _
    have h2 : (p : ℝ) * (D₁.ε / (2 * p)) = D₁.ε / 2 := by field_simp
    nlinarith
  have hεb2 : q * (A₀ ^ (B + C₀) * εb) ≤ D₂.ε / 8 := by
    have h1 : εb ≤ D₂.ε / (16 * ((q : ℝ) + 1) * A₀ ^ (B + C₀)) := min_le_right _ _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h2 : (q : ℝ) * (A₀ ^ (B + C₀) * (D₂.ε / (16 * ((q : ℝ) + 1) * A₀ ^ (B + C₀)))) =
        D₂.ε * q / (16 * ((q : ℝ) + 1)) := by field_simp
    have h3 : D₂.ε * q / (16 * ((q : ℝ) + 1)) ≤ D₂.ε / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc (q : ℝ) * (A₀ ^ (B + C₀) * εb) ≤
        q * (A₀ ^ (B + C₀) * (D₂.ε / (16 * ((q : ℝ) + 1) * A₀ ^ (B + C₀)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA0.le) hq0
      _ ≤ D₂.ε / 8 := by rw [h2]; exact h3
  -- the remaining inequalities
  have hnr : ((X.nr : ℕ) : ℝ) + 1 = n := by
    rw [hXnr, Nat.cast_sub hn0, Nat.cast_one]; ring
  have hlat : Elat * (εc * ((2 * Cw + Cδ) * (X.nr + 1))) < D₂.ε / 8 := by
    rw [hnr]
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hQ : (2 * Cw + Cδ) * (n : ℝ) ≤ (2 * Cw + Cδ + 1) * ((n : ℝ) + 1) := by nlinarith
    have hQ0 : 0 ≤ (2 * Cw + Cδ) * (n : ℝ) := by positivity
    have heq : (Elat + 1) * (εc * ((2 * Cw + Cδ + 1) * ((n : ℝ) + 1))) = D₂.ε / 16 := by
      rw [hεcdef]; field_simp
    calc Elat * (εc * ((2 * Cw + Cδ) * n)) ≤ (Elat + 1) * (εc * ((2 * Cw + Cδ + 1) * (n + 1))) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hQ hεc.le) (by positivity)
            (by linarith)
      _ = D₂.ε / 16 := heq
      _ < D₂.ε / 8 := by linarith
  have htiny : Ephys * (η * β ^ (Gs + W)) < D₂.ε / 8 := by
    have heq : η * β ^ (Gs + W) = D₂.ε / (16 * (Ephys + 1)) := by
      rw [hηdef]; field_simp
    rw [heq]
    have : Ephys * (D₂.ε / (16 * (Ephys + 1))) ≤ D₂.ε / 16 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact lt_of_le_of_lt this (by linarith only [hε₂])
  have hNη : ((X.nc + 4 : ℕ) : ℝ) * ηm < 1 := by
    have h1 : ((X.nc : ℕ) : ℝ) ≤ N₁ := by rw [hXnc]; exact_mod_cast hnc
    have h2 : ((X.nc + 4 : ℕ) : ℝ) = (X.nc : ℝ) + 4 := by push_cast; ring
    have h3 : ηm * (2 * ((N₁ : ℝ) + 4)) = 1 := by
      simp only [hηm]; field_simp
    have h4 := mul_le_mul_of_nonneg_right h1 hηm0.le
    rw [h2]
    nlinarith
  have hc : LatCheck (β := β) Elat Cw Cδ εc Gs :=
    ⟨hElat, hCw, hCw0, hCδ0, hεc.le, fun g hg σ hσ => hG₀ g (le_trans (le_max_left _ _) hg) σ hσ⟩
  -- one gap for all classes
  obtain ⟨ε₁, hε₁, hunif⟩ := uniform_eps ((wordsN β (2 * C₀)) ×ˢ (wordsN β (2 * C₀)))
    (fun ε w => Contracts Fr p q C₀ ε (bandCls M p q C₀) w)
    (fun _ _ _ _ hle h => Contracts.mono hle h)
  refine ⟨C₀, B, ε₁, εb, bandCls M p q C₀, (Finset.univ : Finset (Fin (dimP β) → Fin p)).image
    (fun c₀ => fun j => (D₁.ctr j + ((c₀ j : ℕ) : ℝ)) / p), hε₁, hεb0, isBandPartition_bandCls,
    fun z k hk => ?_⟩
  obtain ⟨P, hPmem, hPc⟩ := box_contracts hP Fr X hp0 hqp hpq.symm Cd D₂ hc hEphys hEphys0.le
    (fun e he σ hσ => hCδ _ (Cd.hδ e he) σ hσ)
    (fun e he g hg => hMΔ _ (Cd.hδ e he) g (le_trans (le_max_right _ _) hg))
    hlat htiny hG₂ hA hA₀ (min_le_left _ _) (hmesh p (by omega) hinv) hNη le_rfl rfl rfl le_rfl
    le_rfl hRdef D₁ rfl hεb0 hεb1 hεb2 hK' z hk
  refine ⟨P, hPmem, fun x hx hx₂ hbox => ?_⟩
  obtain ⟨ε, hε, hcon⟩ := hPc x hx hx₂ hbox
  exact hunif _ (Finset.mem_product.2 ⟨mem_wordsN (length_bandWord _ _ _),
    mem_wordsN (length_bandWord _ _ _)⟩) ⟨ε, hε, hcon⟩

end

end GelfondSarnak.Pisot
