import GelfondSarnak.PisotNumeration.CMatKGeom

/-!
# Uniform constants for the class construction (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: the `τ`-changes `δ` range over a
finite set `Ds` fixed before the precision `η` of the certificates, so all constants of their
robust families are bounded in advance; the `a`-changes are handled by the uniform window
offset `U'` of `cmatK_rob_unif`.

* `cmatK_fin_unif`, `cmatK_fin_min`: uniform bounds over a finite set.
* `cmatK_Tdata`: the conjugate bound `B₀`, the uniform offset `U'` and the robust `τ`-families.
* `cmatK_Adata`: the robust `a`-family of a certificate with its window lower bound.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

theorem cmatK_fin_unif {α γ : Type*} [LinearOrder γ] (S : Finset α) (b₀ : γ)
    (P : α → γ → Prop) (hmono : ∀ a N N', P a N → N ≤ N' → P a N')
    (h : ∀ a ∈ S, ∃ N, P a N) : ∃ N, b₀ ≤ N ∧ ∀ a ∈ S, P a N := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨b₀, le_rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨N₁, h₁⟩ := h a (Finset.mem_insert_self a S)
    obtain ⟨N₂, h₂, h₂'⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨max N₁ N₂, le_max_of_le_right h₂, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hmono _ _ _ h₁ (le_max_left _ _)
    · exact hmono _ _ _ (h₂' b hb) (le_max_right _ _)

theorem cmatK_fin_min {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∃ dm : ℝ, 0 < dm ∧ ∀ a ∈ S, 0 < f a → dm ≤ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨d₂, hd₂, h₂⟩ := ih
    by_cases hfa : 0 < f a
    · refine ⟨min (f a) d₂, lt_min hfa hd₂, fun b hb hb0 => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (h₂ b hb hb0)
    · refine ⟨d₂, hd₂, fun b hb hb0 => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd hb0 hfa
      · exact h₂ b hb hb0

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:matrix-cube (the constants of the `τ`-families, fixed before `η`). -/
theorem cmatK_Tdata (hW : WeakFiniteness) (hP : IsPisot β) {ι : Type*} (Ds : Finset ι)
    (val : ι → ℝ) (hDs : ∀ δ ∈ Ds, 0 ≤ val δ ∧
      ∃ M : ℕ, β ^ M * val δ ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ U' : ℕ, (∀ Δ : ℝ, 1 ≤ Δ → ∀ cz : Fin (dimP β) → ℤ, phys β (fun k => (cz k : ℝ)) = Δ →
      (∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (cz k : ℝ))‖ ≤ 2 * ccubeLBc β) →
      ∃ (k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ : ℝ),
        CMatKRob β n₀ E₀ O σ (Δ / β ^ k₀) ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧
        ∀ e ∈ E₀, β ^ k₀ ≤ Δ * β ^ (e.1 + U')) ∧
      ∃ NT : ℕ, ∀ δ ∈ Ds, 0 < val δ → ∃ (j k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ))
        (O : Set (CTorV β)) (σ : ℝ), CMatKRob β n₀ E₀ O σ (β ^ j * val δ / β ^ k₀) ∧
        volume Oᶜ ≤ ENNReal.ofReal a₀ ∧ j + k₀ + n₀ ≤ NT := by
  classical
  have hβ : 1 < β := hP.2.1
  have hLBc : 0 ≤ ccubeLBc β := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the conjugate bound of the normalized `τ`-changes
  obtain ⟨BT, hBT0, hBT⟩ := cmatK_fin_unif Ds (2 * ccubeLBc β)
    (fun δ B => 0 < val δ → ∃ (j : ℕ) (cz : Fin (dimP β) → ℤ), 1 ≤ β ^ j * val δ ∧
      phys β (fun k => (cz k : ℝ)) = β ^ j * val δ ∧
      ∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (cz k : ℝ))‖ ≤ B)
    (fun δ N N' h hNN' hδ => by
      obtain ⟨j, cz, h1, h2, h3⟩ := h hδ
      exact ⟨j, cz, h1, h2, fun σ hσ => (h3 σ hσ).trans hNN'⟩)
    (fun δ hδ => by
      by_cases hδ0 : 0 < val δ
      · obtain ⟨M, hM⟩ := (hDs δ hδ).2
        obtain ⟨j, cz, B, h1, h2, -, h3⟩ := cmatK_norm_vec hβ hδ0 hM
        exact ⟨B, fun _ => ⟨j, cz, h1, h2, h3⟩⟩
      · exact ⟨0, fun h => absurd h hδ0⟩)
  have hBT00 : 0 ≤ BT := le_trans (by positivity) hBT0
  obtain ⟨U', hU'⟩ := cmatK_rob_unif hW hP ha₀ hBT00
  refine ⟨U', fun Δ hΔ cz hcz hconj => hU' Δ hΔ cz hcz fun σ hσ => (hconj σ hσ).trans hBT0, ?_⟩
  obtain ⟨NT, -, hNT⟩ := cmatK_fin_unif Ds 0
    (fun δ N => 0 < val δ → ∃ (j k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ))
      (O : Set (CTorV β)) (σ : ℝ), CMatKRob β n₀ E₀ O σ (β ^ j * val δ / β ^ k₀) ∧
      volume Oᶜ ≤ ENNReal.ofReal a₀ ∧ j + k₀ + n₀ ≤ N)
    (fun δ N N' h hNN' hδ => by
      obtain ⟨j, k₀, n₀, E₀, O, σ, h1, h2, h3⟩ := h hδ
      exact ⟨j, k₀, n₀, E₀, O, σ, h1, h2, h3.trans hNN'⟩)
    (fun δ hδ => by
      by_cases hδ0 : 0 < val δ
      · obtain ⟨j, cz, h1, h2, h3⟩ := hBT δ hδ hδ0
        obtain ⟨k₀, n₀, E₀, O, σ, hR, hv, -⟩ := hU' _ h1 cz h2 h3
        exact ⟨j + k₀ + n₀, fun _ => ⟨j, k₀, n₀, E₀, O, σ, hR, hv, le_rfl⟩⟩
      · exact ⟨0, fun h => absurd h hδ0⟩)
  exact ⟨NT, hNT⟩

/-- Paper: c:matrix-cube (the robust `a`-family of a certificate). -/
theorem cmatK_Adata (hP : IsPisot β) {U' : ℕ} {a₀ : ℝ} (ha₀1 : a₀ < 1)
    (hU' : ∀ Δ : ℝ, 1 ≤ Δ → ∀ cz : Fin (dimP β) → ℤ, phys β (fun k => (cz k : ℝ)) = Δ →
      (∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (cz k : ℝ))‖ ≤ 2 * ccubeLBc β) →
      ∃ (k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ : ℝ),
        CMatKRob β n₀ E₀ O σ (Δ / β ^ k₀) ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧
        ∀ e ∈ E₀, β ^ k₀ ≤ Δ * β ^ (e.1 + U'))
    {Y₁ Y₀ : List (Dig β)} (h₁ : LegalLF β Y₁) (h₀ : LegalLF β Y₀) {A : ℝ}
    (hA : valLF β Y₁ - valLF β Y₀ = A) (hApos : 0 < A) {m Kη : ℕ}
    (hAη : A * β ^ Kη < β ^ m) :
    ∃ (j k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ : ℝ),
      CMatKRob β n₀ E₀ O σ (β ^ j * A / β ^ k₀) ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧
      (∀ e ∈ E₀, k₀ + Kη < m + j + e.1 + U') ∧ k₀ + Kη < m + j + n₀ + U' := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / A) hβ
  have hjA : 1 ≤ β ^ j * A := by
    have : 1 / A * A = 1 := by field_simp
    nlinarith
  have hd : ∀ (Z : List (Dig β)), LegalLF β Z →
      ∀ d ∈ (Z.map Fin.val).reverse ++ List.replicate j 0, d ≤ ⌊β⌋₊ := by
    intro Z hZ d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact ctorTor_legal_digit_le hβ0 hZ d hd
    · rw [List.eq_of_mem_replicate hd]; exact Nat.zero_le _
  obtain ⟨cz, hcz, hconj⟩ := cmatK_diffVec hP (hd Y₁ h₁) (hd Y₀ h₀)
  rw [cmatK_hornerR_zeros, cmatK_hornerR_zeros, ← valLF_eq_hornerR, ← valLF_eq_hornerR, ← mul_sub,
    hA] at hcz
  obtain ⟨k₀, n₀, E₀, O, σ, hR, hv, hlow⟩ := hU' _ hjA cz hcz hconj
  have hlt : ∀ e ∈ E₀, k₀ + Kη < m + j + e.1 + U' := by
    intro e he
    have h1 := hlow e he
    have h2 : β ^ (k₀ + Kη) < β ^ (m + j + e.1 + U') := by
      rw [pow_add]
      calc β ^ k₀ * β ^ Kη ≤ β ^ j * A * β ^ (e.1 + U') * β ^ Kη := by gcongr
        _ = β ^ j * β ^ (e.1 + U') * (A * β ^ Kη) := by ring
        _ < β ^ j * β ^ (e.1 + U') * β ^ m := by gcongr
        _ = β ^ (m + j + e.1 + U') := by rw [← pow_add, ← pow_add]; ring_nf
    exact (pow_lt_pow_iff_right₀ hβ).1 h2
  refine ⟨j, k₀, n₀, E₀, O, σ, hR, hv, hlt, ?_⟩
  -- the family is not empty
  by_cases hE : E₀ = ∅
  · exfalso
    have hO : O = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      obtain ⟨e, he, -⟩ := hR.2.2.2 p hp
      rw [hE] at he
      exact absurd he (Finset.notMem_empty e)
    rw [hO, Set.compl_empty, measure_univ] at hv
    have : (1 : ENNReal) < 1 := hv.trans_lt (by rw [ENNReal.ofReal_lt_one]; exact ha₀1)
    exact lt_irrefl _ this
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hE
    have h1 := hlt e he
    have h2 := (hR.2.2.1 e he).1.2.2.2
    omega

end GelfondSarnak.PisotNumeration

/-!
# The class construction (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: choice of the certificates, of
the reference window and of the robust window families of the other factors, so that the local
data are valid.

* `cmatK_g0_pos`: for nonintegral `β` the padding length `g₀` is positive.
* `CMatKCondFam`: a robust family for a condition of a nonreference factor.
* `cmatK_setup`: the local data, the certificates, the reference box and the robust families.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory

variable {β : ℝ}

theorem cmatK_g0_pos (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m) : 1 ≤ g0 β := by
  by_contra h
  have h0 : g0 β = 0 := by omega
  have hfl : (⌊β⌋₊ : ℝ) < β := by
    refine lt_of_le_of_ne (Nat.floor_le (by linarith [hP.2.1])) fun h' => hβ ⌊β⌋₊ ?_
    rw [← h']; simp
  have hc : capAfter β 1 [⌊β⌋₊] ∈ caps β := ⟨[⌊β⌋₊], ⟨by simpa using hfl, trivial⟩, rfl⟩
  have h1 := g0_spec hP _ hc
  rw [h0, pow_zero, one_mul] at h1
  have h2 : capAfter β 1 [⌊β⌋₊] < 1 := by
    simp only [capAfter, List.foldl_cons, List.foldl_nil, capStep, mul_one]
    exact min_lt_of_right_lt (by linarith [Nat.lt_floor_add_one β])
  linarith

variable [Fact (IsIntegral ℤ β)]

variable (β) in
/-- A robust family for the condition `k` of a nonreference factor: the shifted changes are
alternatives of the condition at the base state. -/
def CMatKCondFam {ne : ℕ} (L : CMatKLoc ne) (a₀ : ℝ) (k : Option (Fin ne × Fin 3)) : Prop :=
  ∃ (h n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ d : ℝ),
    CMatKRob β n₀ E₀ O σ d ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧ h + n₀ ≤ L.len ∧
    ∀ e ∈ E₀, ∃ a ∈ (cmatKExtC L k).alts, a.1 = h + e.1 ∧ a.2 (fun _ => (false, false)) = e.2.1

variable {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β)

/-- Paper: c:matrix-cube (the class construction). -/
theorem cmatK_setup (hW : WeakFiniteness) (hP : IsPisot β) (hβi : ∀ m : ℤ, β ≠ m) {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha₀1 : a₀ < 1) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) (hε : 0 < ε) :
    ∃ ne ≤ Nat.card (Equiv.Perm F.V0), ∃ (L : CMatKLoc ne)
      (Y : Fin ne → Bool → Bool → List (Dig β)) (t : Fin ne → List (Dig β))
      (Zg Zk : List (Dig β)) (ξr : Fin (dimP β) → ℝ) (rr : ℝ),
      CMatKLocOK β L ∧ (∀ e a b, FullLegal β (Y e a b)) ∧
      F.frameK ≤ Subgroup.closure (Set.range fun e => F.certGen (Y e)) ∧
      (∀ e, FullLegal β (t e)) ∧
      (∀ e : Fin ne, CMatKComp F (t e) ((List.ofFn fun e => (Y e false false, t e)).drop (e + 1))) ∧
      (∀ s, cmatLetters β (L.rword s) = Zg ++ cmatKLay F Y t s ++ cmatReset F ++ Zk) ∧
      cmatLetters β L.rhf = cmatReset F ∧ 0 < rr ∧
      (∀ (q : CTorV β) (m n : ℕ), (ctorA β)^[m] q ∈ ctorProj '' ctorBox ξr rr →
        m + L.len ≤ n → ∀ w ∈ ccubeWords n q,
          CCubeHas (m + L.rpos) (L.rword fun _ => (false, false)) w) ∧
      ∀ k, CMatKCondFam β L a₀ k := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hz1 : 1 ≤ F.z.length := (cmatK_g0_pos hP hβi).trans F.padded.1
  obtain ⟨Ds, hDs, hcert⟩ := cmatK_certs F hW hP
  obtain ⟨U', hU', NT, hNT⟩ := cmatK_Tdata hW hP Ds (fun δ => (δ : ℝ)) hDs ha₀
  set X : List ℕ := ((cmatReset F).map Fin.val).reverse with hXd
  have hX : CCubeGuarded β X := cmatK_reset_guarded F hP
  obtain ⟨nR, ER, OR, σR, hRobR, hvolR, hpatR⟩ := cmatK_rob_reset hW hP hX ha₀
  obtain ⟨dm, hdm, hdmD⟩ := cmatK_fin_min Ds (fun δ => (δ : ℝ))
  set Kη := U' + NT + nR + 1 with hKη
  set ηc : ℝ := min (1 / β ^ Kη) dm with hηc
  have hηc0 : 0 < ηc := lt_min (by positivity) hdm
  obtain ⟨ne, hne, m, Y, A, δ, hYl, hYf, hδ, hA, hval, hK⟩ := hcert ηc hηc0
  -- the `τ`-families
  have hTd : ∀ e : Fin ne, ∃ (j k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ))
      (O : Set (CTorV β)) (σ : ℝ), CMatKRob β n₀ E₀ O σ (β ^ j * (δ e : ℝ) / β ^ k₀) ∧
      volume Oᶜ ≤ ENNReal.ofReal a₀ ∧ j + k₀ + n₀ ≤ NT := fun e =>
    hNT (δ e) (hδ e).1 (hδ e).2
  choose jT kT nT ET OT σT hRobT hvolT hNTe using hTd
  -- the `a`-families
  have hAη : ∀ e, A e * β ^ Kη < β ^ m e := by
    intro e
    have h1 := (hA e).2.1
    have h2 : ηc * β ^ Kη ≤ 1 := by
      have := min_le_left (1 / β ^ Kη) dm
      calc ηc * β ^ Kη ≤ 1 / β ^ Kη * β ^ Kη := by gcongr
        _ = 1 := by field_simp
    calc A e * β ^ Kη < ηc * β ^ m e * β ^ Kη := by gcongr
      _ = ηc * β ^ Kη * β ^ m e := by ring
      _ ≤ 1 * β ^ m e := by gcongr
      _ = β ^ m e := one_mul _
  have hAd : ∀ e : Fin ne, ∃ (j k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ))
      (O : Set (CTorV β)) (σ : ℝ), CMatKRob β n₀ E₀ O σ (β ^ j * A e / β ^ k₀) ∧
      volume Oᶜ ≤ ENNReal.ofReal a₀ ∧ (∀ ch ∈ E₀, k₀ + Kη < m e + j + ch.1 + U') ∧
      k₀ + Kη < m e + j + n₀ + U' := fun e =>
    cmatK_Adata hP ha₀1 hU' (hYf e true false).legalLF (hYf e false false).legalLF
      (by rw [hval e true false]; simp) (hA e).1 (hAη e)
  choose jA kA nA EA OA σA hRobA hvolA hlowA hneA using hAd
  -- the compensating words, padded
  obtain ⟨t₀, ht₀, hcomp₀⟩ := cmatK_comp_exists F hP (fun e => Y e false false)
    (fun e => hYf e false false)
  set NA : ℕ := ∑ e, (jA e + nA e) with hNA
  set SA : ℕ := ∑ e, kA e with hSA
  have hNAe : ∀ e, jA e + nA e ≤ NA := fun e =>
    Finset.single_le_sum (f := fun e => jA e + nA e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  have hSAe : ∀ e, kA e ≤ SA := fun e =>
    Finset.single_le_sum (f := kA) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  set kp : ℕ := NA + NT + 1 with hkp
  set t : Fin ne → List (Dig β) := fun e => cmatKPad F (t₀ e) kp with htd
  have ht : ∀ e, FullLegal β (t e) := fun e => cmatK_pad_fullLegal F (ht₀ e) kp
  have hcomp : ∀ e : Fin ne,
      CMatKComp F (t e) ((List.ofFn fun e => (Y e false false, t e)).drop (e + 1)) :=
    fun e => cmatK_comp_pad F t₀ hcomp₀ kp e
  have hkpz : kp ≤ kp * F.z.length := Nat.le_mul_of_pos_right _ hz1
  -- the reference word and its box
  set K : ℕ := nR + NT + SA + 1 with hKd
  have hYl' : ∀ e a b a' b', (Y e a' b').length = (Y e a b).length := fun e a b a' b' => by
    rw [hYl, hYl]
  set X₀ := cmatKRW F Y t K (fun _ => (false, false)) with hX₀d
  have hX₀ : CCubeGuarded β X₀ := cmatK_RW_guarded F Y t K hP hYf ht _
  obtain ⟨ξr, rr, nzr, hrr, hbox⟩ := cmatK_word_box hP hmark hε hX₀
  set rpos := J₀ + nzr with hrpos
  set len := rpos + X₀.length + NA + nR + 1 with hlen
  set Pm : CMatKPar ne := ⟨K, rpos, len, A, fun e => (δ e : ℝ), jT, kT, nT, ET, jA, kA, nA, EA,
    nR, ER, nR, ER⟩ with hPm
  -- positions
  have hPIe := cmatK_PI_le F Y t Pm
  have hPA : ∀ e, m e + g0 β + K ≤ cmatKPA F Y t Pm e ∧
      cmatKPA F Y t Pm e + cmatKPI F Y t e = rpos + X₀.length := by
    intro e
    have h1 := hPIe e
    have h2 := hYl e false false
    change cmatKPI F Y t e + (Y e false false).length + g0 β + K ≤ X₀.length at h1
    change m e + g0 β + K ≤ rpos + X₀.length - cmatKPI F Y t e ∧
      rpos + X₀.length - cmatKPI F Y t e + cmatKPI F Y t e = rpos + X₀.length
    omega
  have hPT : ∀ e, cmatKPT F Y t Pm e + m e = cmatKPA F Y t Pm e := by
    intro e
    have h1 := (hPA e).1
    have h2 := hYl e false false
    change cmatKPA F Y t Pm e - (Y e false false).length + m e = cmatKPA F Y t Pm e
    omega
  have hgap : ∀ e e' : Fin ne, e < e' → cmatKPA F Y t Pm e' + kp ≤ cmatKPT F Y t Pm e := by
    intro e e' hee'
    have h1 := cmatK_off_mono F Y t hee'
    rw [cmatK_seg_len_eq, hYl, cmatK_pad_length] at h1
    have h2 := hPA e
    have h3 := hPA e'
    have h4 := hPT e
    have e1 : cmatKPI F Y t e = g0 β + cmatKOff F Y t e + (cmatReset F).length := rfl
    have e2 : cmatKPI F Y t e' = g0 β + cmatKOff F Y t e' + (cmatReset F).length := rfl
    omega
  -- the shifts
  have eHT : ∀ e, cmatKHT F Y t Pm e = cmatKPT F Y t Pm e + jT e - kT e := fun e => rfl
  have eHA : ∀ e, cmatKHA F Y t Pm e = cmatKPA F Y t Pm e + jA e - kA e := fun e => rfl
  have eHM : ∀ e, cmatKHM F Y t Pm e = cmatKHT F Y t Pm e + nT e := fun e => rfl
  have hKη' : Kη = U' + NT + nR + 1 := rfl
  have hPTK : ∀ e, K ≤ cmatKPT F Y t Pm e := fun e => by
    have := hPA e; have := hPT e; omega
  have hkT : ∀ e, kT e ≤ cmatKPT F Y t Pm e + jT e := fun e => by
    have := hNTe e; have := hPTK e; omega
  have hkA : ∀ e, kA e ≤ cmatKPA F Y t Pm e + jA e := fun e => by
    have := hSAe e; have := hPA e; omega
  have hAlow : ∀ e, ∀ ch ∈ EA e, cmatKHM F Y t Pm e + nR ≤ cmatKHA F Y t Pm e + ch.1 := by
    intro e ch hch
    have := hlowA e ch hch; have := hNTe e; have := hPT e; have := hkA e
    rw [eHM, eHT, eHA]; omega
  have hAne : ∀ e, cmatKHM F Y t Pm e + nR ≤ cmatKHA F Y t Pm e + nA e := by
    intro e
    have := hneA e; have := hNTe e; have := hPT e; have := hkA e
    rw [eHM, eHT, eHA]; omega
  have hER : ∀ ch ∈ ER, ch.1 + X.length ≤ nR := by
    intro ch hch
    have h1 := (hRobR.2.2.1 ch hch).1.2.2.2
    rwa [hpatR ch hch] at h1
  have htop : ∀ e, nR ≤ cmatKHT F Y t Pm e := by
    intro e
    have := hPTK e; have := hNTe e
    rw [eHT]; omega
  have hslot : ∀ e e' : Fin ne, e < e' →
      cmatKHA F Y t Pm e' + nA e' ≤ cmatKHT F Y t Pm e := by
    intro e e' hee'
    have := hgap e e' hee'; have := hNAe e'; have := hNTe e
    rw [eHA, eHT]; omega
  have hlen1 : rpos + cmatKRL F Y t Pm ≤ len := by
    change rpos + X₀.length ≤ len; omega
  have hlen2 : ∀ e, cmatKHA F Y t Pm e + nA e ≤ len := by
    intro e
    have := hPA e; have := hNAe e
    rw [eHA]; omega
  have hval' : ∀ e a b, valLF β (Y e a b) = valLF β (Y e false false) +
      (if a then Pm.A e else 0) + (if b then β ^ (Y e false false).length * Pm.δ e else 0) := by
    intro e a b
    rw [hYl e false false]
    exact hval e a b
  have hAlt : ∀ e, Pm.A e < β ^ (Y e false false).length * Pm.δ e := by
    intro e
    change A e < β ^ (Y e false false).length * (δ e : ℝ)
    rw [hYl e false false]
    have h1 := (hA e).2.1
    have h2 : ηc ≤ (δ e : ℝ) := (min_le_right _ _).trans (hdmD (δ e) (hδ e).1 (hδ e).2)
    calc A e < ηc * β ^ m e := h1
      _ ≤ (δ e : ℝ) * β ^ m e := by gcongr
      _ = β ^ m e * (δ e : ℝ) := by ring
  have hLok := cmatK_mkLoc_ok F Y t Pm hP hYf ht hYl' hval' (fun e => (hA e).1) hAlt
    (fun e ch hch => (hRobT e).2.2.1 ch hch) (fun e ch hch => (hRobA e).2.2.1 ch hch)
    hkT hkA hAlow hAne hER hER htop hslot hlen1 hlen2 (by change nR ≤ len; omega)
  refine ⟨ne, hne, cmatKMkLoc F Y t Pm, Y, t, cmatKZeros β (g0 β), cmatKZeros β (g0 β + K), ξr,
    rr, hLok, hYf, hK, ht, hcomp, fun s => cmatK_RW_letters F Y t K s, cmatK_letters_val _, hrr,
    fun q m' n hq hn w hw => ?_, fun k => ?_⟩
  · have h := hbox q m' n hq (by change m' + len ≤ n at hn; omega) w hw
    change CCubeHas (m' + rpos) X₀ w
    rwa [hrpos, ← Nat.add_assoc]
  · unfold CMatKCondFam
    rcases k with _ | ⟨e, j⟩
    · refine ⟨0, nR, ER, OR, σR, 0, hRobR, hvolR, by change 0 + nR ≤ len; omega,
        fun ch hch => ⟨(ch.1, fun _ => X), ?_, by simp, (hpatR ch hch).symm⟩⟩
      simp only [cmatKExtC, Finset.mem_image]
      exact ⟨ch.1, Finset.mem_image.2 ⟨ch, hch, rfl⟩, rfl⟩
    · fin_cases j
      · refine ⟨cmatKHT F Y t Pm e, nT e, ET e, OT e, σT e, _, hRobT e, hvolT e, ?_,
          fun ch hch => ⟨(cmatKHT F Y t Pm e + ch.1,
            fun s => if (s e).2 then ch.2.2 else ch.2.1), ?_, rfl, by simp⟩⟩
        · have := hAne e; have := hlen2 e
          change cmatKHT F Y t Pm e + nT e ≤ len
          rw [eHM] at *; omega
        · simp only [cmatKExtC, Fin.zero_eta, Fin.isValue, ↓reduceIte, Finset.mem_image]
          exact ⟨ccubeLSh (cmatKHT F Y t Pm e) ch, Finset.mem_image.2 ⟨ch, hch, rfl⟩, rfl⟩
      · refine ⟨cmatKHM F Y t Pm e, nR, ER, OR, σR, 0, hRobR, hvolR, ?_,
          fun ch hch => ⟨(cmatKHM F Y t Pm e + ch.1, fun _ => X), ?_, rfl,
            (hpatR ch hch).symm⟩⟩
        · have := hAne e; have := hlen2 e
          change cmatKHM F Y t Pm e + nR ≤ len; omega
        · simp only [cmatKExtC, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Finset.mem_image]
          exact ⟨cmatKHM F Y t Pm e + ch.1, Finset.mem_image.2 ⟨ch, hch, rfl⟩, rfl⟩
      · refine ⟨cmatKHA F Y t Pm e, nA e, EA e, OA e, σA e, _, hRobA e, hvolA e, hlen2 e,
          fun ch hch => ⟨(cmatKHA F Y t Pm e + ch.1,
            fun s => if (s e).1 then ch.2.2 else ch.2.1), ?_, rfl, by simp⟩⟩
        simp only [cmatKExtC, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Finset.mem_image]
        exact ⟨ccubeLSh (cmatKHA F Y t Pm e) ch, Finset.mem_image.2 ⟨ch, hch, rfl⟩, rfl⟩


end GelfondSarnak.PisotNumeration
