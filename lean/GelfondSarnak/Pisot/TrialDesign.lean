import GelfondSarnak.Pisot.TrialCheck

/-!
# The design of the first word from fine certificates (Appendix E, proof of Lemma
`d:pisot-trial`)

"Each region is `w_π z Y(a, τ) z (0^j z Y(0, τ) z)^{n−1} z` with `g(V₀, w_π) = g(V₀, Y(0, 0))⁻¹`;
the copy spacing is a multiple of the order `L'` of `β` modulo `p`, and `n = p^{φ(N₁)}`, so that
the copies act trivially and the copy sum `∑_{i<n} β^{iΛ} ≡ n ≡ 0` modulo `p`."

* `certData_of`: the integral data of the certificates.
* `exists_design`: the design built from a family of fine certificates.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]
variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: certificates in the first `nc` regions,
empty words beyond, copy spacings divisible by the order `L'` of `β` modulo `p` and `p ∣ n`
give the integral certificate data. -/
theorem certData_of {Fr : PisotFrame (lowFirst M) β} (X : Design Fr) {p : ℕ}
    {η : ℝ} (hη : 0 < η) {Ds : Finset (Fld β)} (hDs : ∀ δ ∈ Ds, 0 ≤ (δ : ℝ)) {L' : ℕ} {u' : ℝ}
    (hu' : u' ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) (hL'eq : β ^ L' = 1 + p * u')
    (hΛ : ∀ e, L' ∣ X.Λ e) (hn : p ∣ X.nr + 1)
    (hcert : ∀ e, e < X.nc → IsCert p η (Ds : Set (Fld β)) (X.Y e false false).length (X.Y e))
    (hnil : ∀ e, X.nc ≤ e → ∀ a τ, X.Y e a τ = []) :
    Nonempty (CertData X p η Ds) := by
  classical
  -- `u_e`
  have hU : ∀ e, ∃ uK : Fld β, ((uK : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) ∧
      (p : Fld β) * uK = PisotFrame.valK (X.Y e true false) -
        PisotFrame.valK (X.Y e false false) := by
    intro e
    by_cases he : e < X.nc
    · obtain ⟨-, -, -, -, u, hu, hdiff⟩ := hcert e he
      obtain ⟨y, -, hy⟩ := exists_fld_of_adjoin hu
      refine ⟨y, hy ▸ hu, Subtype.ext ?_⟩
      show ((((p : Fld β) * y : Fld β)) : ℝ) = (((PisotFrame.valK (X.Y e true false) -
        PisotFrame.valK (X.Y e false false) : Fld β)) : ℝ)
      push_cast [coe_valK]
      rw [hy, hdiff]
    · refine ⟨0, by simp, ?_⟩
      rw [hnil e (by omega), hnil e (by omega), sub_self, mul_zero]
  -- `w_e`
  have hWK : ∀ e, ∃ wK : Fld β, ((wK : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) ∧
      (p : Fld β) * wK = ∑ i ∈ Finset.range (X.nr + 1), gen β ^ (i * X.Λ e) := by
    intro e
    obtain ⟨c, hc⟩ := hΛ e
    obtain ⟨w₁, hw₁, hw₁eq⟩ := one_add_mul_pow (p := p) hu' c
    obtain ⟨w₂, hw₂, hw₂eq⟩ := geom_sum_eq (p := p) hw₁ (X.nr + 1)
    obtain ⟨t, ht⟩ := hn
    have hmem : (t : ℝ) + w₂ ∈ Algebra.adjoin ℤ ({β} : Set ℝ) :=
      Subalgebra.add_mem _ (Subalgebra.natCast_mem _ t) hw₂
    obtain ⟨y, -, hy⟩ := exists_fld_of_adjoin hmem
    refine ⟨y, hy ▸ hmem, Subtype.ext ?_⟩
    show ((((p : Fld β) * y : Fld β)) : ℝ) =
      (((∑ i ∈ Finset.range (X.nr + 1), gen β ^ (i * X.Λ e) : Fld β)) : ℝ)
    push_cast [coe_gen]
    have hsum : ∑ i ∈ Finset.range (X.nr + 1), β ^ (i * X.Λ e) =
        ∑ i ∈ Finset.range (X.nr + 1), (1 + (p : ℝ) * w₁) ^ i :=
      Finset.sum_congr rfl fun i _ => by rw [hc, mul_comm i, pow_mul, pow_mul, hL'eq, hw₁eq]
    rw [hsum, hw₂eq, hy]
    have : ((X.nr + 1 : ℕ) : ℝ) = p * t := by rw [ht]; push_cast; ring
    rw [this]; ring
  -- `δ_e`
  have hD : ∀ e, ∃ δ : Fld β, (e < X.nc → δ ∈ Ds) ∧ 0 ≤ ((δ : Fld β) : ℝ) ∧ ∀ a,
      PisotFrame.valK (X.Y e a true) - PisotFrame.valK (X.Y e a false) =
        gen β ^ (X.Y e false false).length * δ := by
    intro e
    by_cases he : e < X.nc
    · obtain ⟨-, ⟨δ, hδ, hδa⟩, -⟩ := hcert e he
      refine ⟨δ, fun _ => hδ, hDs δ hδ, fun a => Subtype.ext ?_⟩
      show (((PisotFrame.valK (X.Y e a true) - PisotFrame.valK (X.Y e a false) : Fld β)) : ℝ) =
        (((gen β ^ (X.Y e false false).length * δ : Fld β)) : ℝ)
      push_cast [coe_valK, coe_gen]
      exact hδa a
    · refine ⟨0, fun h => absurd h he, by simp, fun a => ?_⟩
      rw [hnil e (by omega), hnil e (by omega), sub_self, mul_zero]
  choose uK huKm huK using hU
  choose wK hwKm hwK using hWK
  choose δ hδD hδ0 hδΔ using hD
  refine ⟨⟨uK, wK, δ, huK, huKm, hwK, hwKm, hδD, hδ0, hδΔ, fun e => ?_, fun e => ?_⟩⟩
  · by_cases he : e < X.nc
    · exact (hcert e he).2.2.1
    · rw [hnil e (by omega), hnil e (by omega), sub_self]
  · by_cases he : e < X.nc
    · exact (hcert e he).2.2.2.1
    · rw [hnil e (by omega), hnil e (by omega), sub_self, List.length_nil, pow_zero, mul_one]
      exact hη

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: a family of `nc` fine certificates gives a
design with `nc` regions, the integral certificate data and the generation of `K` by the
certificate generators. -/
theorem exists_design (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) {Ds : Finset (Fld β)}
    (hDs : ∀ δ ∈ Ds, 0 ≤ (δ : ℝ)) {p : ℕ} (hp : 0 < p) {n : ℕ} (hn0 : 0 < n) (hpn : p ∣ n)
    (hNn : Nat.card (Equiv.Perm Fr.V0) ∣ n - 1)
    (hinv : ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v)
    {η : ℝ} (hη : 0 < η) {nc : ℕ} (m : Fin nc → ℕ) (Y : Fin nc → Bool → Bool → List (Dig β))
    (hcert : ∀ e, IsCert p η (Ds : Set (Fld β)) (m e) (Y e))
    (hK : Fr.frameK ≤ Subgroup.closure (Set.range fun e => Fr.certGen (Y e))) :
    ∃ X : Design Fr, X.nc = nc ∧ X.nr = n - 1 ∧ Nonempty (CertData X p η Ds) ∧
      Fr.frameK ≤ Subgroup.closure (Set.range fun e : Fin X.nc => Fr.certGen (X.Y e)) := by
  classical
  obtain ⟨L', hL', u', hu', hL'eq⟩ := pow_eq_one_add_mul hp hinv
  set Yn : ℕ → Bool → Bool → List (Dig β) :=
    fun e => if h : e < nc then Y ⟨e, h⟩ else fun _ _ => [] with hYn
  have hYn_lt : ∀ e (h : e < nc), Yn e = Y ⟨e, h⟩ := fun e h => by rw [hYn]; exact dif_pos h
  have hYn_ge : ∀ e, ¬ e < nc → Yn e = fun _ _ => [] := fun e h => by rw [hYn]; exact dif_neg h
  have hYleg : ∀ e a τ, FullLegal β (Yn e a τ) := by
    intro e a τ
    by_cases h : e < nc
    · rw [hYn_lt e h]
      obtain ⟨-, hl, hpd⟩ := (hcert ⟨e, h⟩).1 a τ
      exact fullLegal_of_padded hP hl hpd
    · rw [hYn_ge e h]; exact fullLegal_nil β
  have hYlen : ∀ e a τ, (Yn e a τ).length = (Yn e false false).length := by
    intro e a τ
    by_cases h : e < nc
    · rw [hYn_lt e h, ((hcert ⟨e, h⟩).1 a τ).1, ((hcert ⟨e, h⟩).1 false false).1]
    · rw [hYn_ge e h]
  have hwπ : ∀ e, ∃ s : List (Dig β), FullLegal β s ∧ Fr.toPerm (Fr.gAct Fr.V0 s) =
      (Fr.toPerm (Fr.gAct Fr.V0 (Yn e false false)))⁻¹ := fun e =>
    Fr.exists_word_of_mem (Fr.frameGroup.inv_mem (Fr.toPerm_gAct_V0_mem (hYleg e false false)))
  choose wπ hwπl hwπa using hwπ
  have hnr : ∀ σ : Equiv.Perm Fr.V0, σ ^ (n - 1) = 1 := by
    intro σ
    obtain ⟨t, ht⟩ := hNn
    rw [ht, pow_mul, pow_card_eq_one', one_pow]
  set X : Design Fr := ⟨nc, Yn, wπ, fun e => (L' - 1) * (2 * Fr.z.length + (Yn e false false).length),
    n - 1, hYleg, hYlen, hwπl, hwπa, hnr⟩ with hX
  refine ⟨X, rfl, rfl, certData_of X hη hDs hu' hL'eq (fun e => ?_) ?_ (fun e he => ?_)
    (fun e he a τ => ?_), ?_⟩
  · refine ⟨2 * Fr.z.length + (Yn e false false).length, ?_⟩
    show (Design.unit X e false ++ Fr.z).length = _
    simp only [Design.unit, List.length_append, zs, zeros_length]
    show (L' - 1) * (2 * Fr.z.length + (Yn e false false).length) + Fr.z.length +
      (Yn e false false).length + Fr.z.length = _
    obtain ⟨L'', rfl⟩ : ∃ L'', L' = L'' + 1 := ⟨L' - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  · show p ∣ n - 1 + 1
    rw [Nat.sub_add_cancel hn0]; exact hpn
  · show IsCert p η (Ds : Set (Fld β)) (Yn e false false).length (Yn e)
    have he' : e < nc := he
    rw [hYn_lt e he', ((hcert ⟨e, he'⟩).1 false false).1]
    exact hcert ⟨e, he'⟩
  · show Yn e a τ = []
    rw [hYn_ge e (by have : nc ≤ e := he; omega)]
  · have hf : (fun e : Fin X.nc => Fr.certGen (X.Y e)) = fun e => Fr.certGen (Y e) := by
      funext e
      show Fr.certGen (Yn e) = Fr.certGen (Y e)
      rw [hYn_lt e e.2]
    rw [hf]; exact hK

end

end GelfondSarnak.Pisot
