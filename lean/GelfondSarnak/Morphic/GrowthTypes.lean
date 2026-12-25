import GelfondSarnak.Morphic.GrowthBlock
import GelfondSarnak.Morphic.PolyPhaseProof
import GelfondSarnak.Morphic.LogFactorsProof

/-!
# Growth types of complete words (`d:word-growth-type`, length part)

Paper, Appendix E: "For every source letter there are `λ_a ≥ 1`, `d_a ≥ 0`, `c_a > 0` … such
that `L_j(a) ∼ c_a j^{d_a} λ_a^j`. To see this restrict to reachable components."

Proof by strong induction on the number of letters reachable from `a` (as in
`polynomialFactorPhase_of`). A transient letter takes the largest type of its children. For a
recurrent letter, its component `K` has a strictly positive incidence block (occurrence
closedness); the letters leaving `K` have fewer reachable letters, and their largest type is the
forcing of the block recurrence, which `block_growth` solves.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- The largest growth type (lexicographic in `(λ, d)`) among finitely many sequences with
growth types: all have growth limits at that type, nonnegative constants, one of them positive. -/
theorem exists_maxType {κ : Type} [DecidableEq κ] (S : Finset κ) (hS : S.Nonempty)
    (f : κ → ℕ → ℝ)
    (h : ∀ k ∈ S, ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ GrowthLim (f k) d lam c) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ, ∃ c : κ → ℝ, (∀ k ∈ S, 0 ≤ c k) ∧ (∃ k ∈ S, 0 < c k) ∧
      ∀ k ∈ S, GrowthLim (f k) d lam (c k) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    obtain ⟨lam, hl, d, c, hc, hg⟩ := h a (Finset.mem_singleton_self a)
    refine ⟨lam, hl, d, fun _ => c, fun k _ => hc.le, ⟨a, Finset.mem_singleton_self a, hc⟩,
      fun k hk => ?_⟩
    rw [Finset.mem_singleton.mp hk]
    exact hg
  | cons a s ha hs ih =>
    obtain ⟨L, hL, D, cs, hcs0, ⟨k0, hk0, hk0'⟩, hcs⟩ :=
      ih fun k hk => h k (Finset.mem_cons_of_mem hk)
    obtain ⟨la, hla, da, ca, hca, hga⟩ := h a (Finset.mem_cons_self a s)
    -- assemble from a common type
    have key : ∀ (lam : ℝ) (d : ℕ) (c : κ → ℝ) (ca' : ℝ), 0 < lam → (∀ k ∈ s, 0 ≤ c k) →
        (∀ k ∈ s, GrowthLim (f k) d lam (c k)) → 0 ≤ ca' → GrowthLim (f a) d lam ca' →
        (0 < ca' ∨ ∃ k ∈ s, 0 < c k) →
        ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ, ∃ c : κ → ℝ, (∀ k ∈ Finset.cons a s ha, 0 ≤ c k) ∧
          (∃ k ∈ Finset.cons a s ha, 0 < c k) ∧
          ∀ k ∈ Finset.cons a s ha, GrowthLim (f k) d lam (c k) := by
      intro lam d c ca' hl hc0 hc hca0 hga' hpos
      have hne : ∀ k ∈ s, k ≠ a := fun k hk hka => ha (hka ▸ hk)
      refine ⟨lam, hl, d, fun k => if k = a then ca' else c k, fun k hk => ?_, ?_,
        fun k hk => ?_⟩
      · rcases Finset.mem_cons.mp hk with rfl | hk
        · simpa using hca0
        · simpa [hne k hk] using hc0 k hk
      · rcases hpos with hp | ⟨k, hk, hp⟩
        · exact ⟨a, Finset.mem_cons_self a s, by simpa using hp⟩
        · exact ⟨k, Finset.mem_cons_of_mem hk, by simpa [hne k hk] using hp⟩
      · rcases Finset.mem_cons.mp hk with rfl | hk
        · simpa using hga'
        · simpa [hne k hk] using hc k hk
    rcases lt_trichotomy la L with hlt | heq | hgt
    · exact key L D cs 0 hL hcs0 hcs le_rfl (hga.lower hla (Or.inl hlt))
        (Or.inr ⟨k0, hk0, hk0'⟩)
    · rcases lt_trichotomy da D with hdlt | hdeq | hdgt
      · exact key L D cs 0 hL hcs0 hcs le_rfl (hga.lower hla (Or.inr ⟨heq, hdlt⟩))
          (Or.inr ⟨k0, hk0, hk0'⟩)
      · subst heq hdeq
        exact key la da cs ca hla hcs0 hcs hca.le hga (Or.inl hca)
      · exact key la da (fun _ => 0) ca hla (fun _ _ => le_rfl)
          (fun k hk => (hcs k hk).lower hL (Or.inr ⟨heq.symm, hdgt⟩)) hca.le hga (Or.inl hca)
    · exact key la da (fun _ => 0) ca hla (fun _ _ => le_rfl)
        (fun k hk => (hcs k hk).lower hL (Or.inl hgt)) hca.le hga (Or.inl hca)

namespace MorphicPresentation

variable {Q : MorphicPresentation}

theorem mem_subst_trans (hcl : Q.OccurrenceClosed) {a b c : Q.Letter} (hb : b ∈ Q.subst a)
    (hc : c ∈ Q.subst b) : c ∈ Q.subst a := by
  refine mem_subst_of_mem_two hcl ?_
  rw [letterIter_two, List.mem_flatMap]
  exact ⟨b, hb, hc⟩

/-- `L_{j+1}(b) = ∑_c M_{bc} L_j(c)` over any finite set containing the children. -/
theorem tileLength_succ_sum [DecidableEq Q.Letter] (j : ℕ) (b : Q.Letter) (T : Finset Q.Letter)
    (hT : ∀ c ∈ Q.subst b, c ∈ T) :
    (Q.tileLength (j + 1) b : ℝ) = ∑ c ∈ T, ((Q.subst b).count c : ℝ) * Q.tileLength j c := by
  have h1 : ((Q.tileLength (j + 1) b : ℕ) : ℝ) =
      ∑ c ∈ (Q.subst b).toFinset, ((Q.subst b).count c : ℝ) * Q.tileLength j c := by
    rw [tileLength_succ, Finset.sum_list_map_count (Q.subst b) (Q.tileLength j)]
    push_cast
    simp
  rw [h1]
  refine Finset.sum_subset (fun c hc => hT c (List.mem_toFinset.mp hc)) fun c _ hc => ?_
  rw [List.count_eq_zero.mpr (fun h => hc (List.mem_toFinset.mpr h))]
  simp

/-- Growth types for any positive sequence satisfying the incidence recurrence
`g_{j+1}(b) = ∑_c M_{bc} g_j(c)` (the tile lengths, and the letter sums shifted by twice the
lengths). -/
theorem exists_growthLim_gen [DecidableEq Q.Letter] (hPF : MorphicInputs.PerronPositive)
    (hne : ∀ a, Q.subst a ≠ []) (hcl : Q.OccurrenceClosed) (g : ℕ → Q.Letter → ℝ)
    (hpos : ∀ j b, 0 < g j b)
    (hgrec : ∀ j b, g (j + 1) b = ∑ c ∈ (Q.subst b).toFinset, ((Q.subst b).count c : ℝ) * g j c)
    (a : Q.Letter) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ GrowthLim (fun j => g j a) d lam c := by
  have tileLength_succ_sum : ∀ (j : ℕ) (b : Q.Letter) (T : Finset Q.Letter),
      (∀ c ∈ Q.subst b, c ∈ T) →
      g (j + 1) b = ∑ c ∈ T, ((Q.subst b).count c : ℝ) * g j c := by
    intro j b T hT
    rw [hgrec]
    refine Finset.sum_subset (fun c hc => hT c (List.mem_toFinset.mp hc)) fun c _ hc => ?_
    rw [List.count_eq_zero.mpr (fun h => hc (List.mem_toFinset.mpr h))]
    simp
  have key : ∀ n, ∀ a : Q.Letter, (Q.reach a).card = n →
      ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧
        GrowthLim (fun j => g j a) d lam c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a hn
    have hch : ∀ c ∈ Q.subst a, c ≠ a → a ∉ Q.subst c →
        ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ, ∃ κ : ℝ, 0 < κ ∧
          GrowthLim (fun j => g j c) d lam κ :=
      fun c hc hca hac => ih _ (hn ▸ card_reach_lt hcl hc hca hac) c rfl
    by_cases haa : a ∈ Q.subst a
    · -- recurrent: the component `K` and the outgoing letters `O`
      set K := (Q.subst a).toFinset.filter (fun b => a ∈ Q.subst b) with hK
      set O := (Q.subst a).toFinset.filter (fun c => a ∉ Q.subst c) with hO
      have haK : a ∈ K := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haa, haa⟩
      have hKmem : ∀ b ∈ K, b ∈ Q.subst a ∧ a ∈ Q.subst b := fun b hb => by
        have := Finset.mem_filter.mp hb
        exact ⟨List.mem_toFinset.mp this.1, this.2⟩
      have hOmem : ∀ c ∈ O, c ∈ Q.subst a ∧ a ∉ Q.subst c := fun c hc => by
        have := Finset.mem_filter.mp hc
        exact ⟨List.mem_toFinset.mp this.1, this.2⟩
      have hKO : ∀ b ∈ K, ∀ c ∈ Q.subst b, c ∈ K ∨ c ∈ O := by
        intro b hb c hc
        have hca : c ∈ Q.subst a := mem_subst_trans hcl (hKmem b hb).1 hc
        by_cases h : a ∈ Q.subst c
        · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hca, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hca, h⟩)
      have hdisj : Disjoint K O := by
        rw [Finset.disjoint_left]
        intro b hb hb'
        exact (hOmem b hb').2 (hKmem b hb).2
      -- the block recurrence on the subtype of `K`
      have : Nonempty K := ⟨⟨a, haK⟩⟩
      set B : K → K → ℝ := fun b c => ((Q.subst b.1).count c.1 : ℝ) with hB
      have hBpos : ∀ b c : K, 0 < B b c := by
        intro b c
        have hc : c.1 ∈ Q.subst b.1 :=
          mem_subst_trans hcl (hKmem b.1 b.2).2 (hKmem c.1 c.2).1
        simp only [hB]
        exact_mod_cast List.count_pos_iff.mpr hc
      set x : ℕ → K → ℝ := fun j b => g j b.1 with hx
      set R : ℕ → K → ℝ := fun j b =>
        ∑ c ∈ O, ((Q.subst b.1).count c : ℝ) * g j c with hR
      have hR0 : ∀ j b, 0 ≤ R j b := fun j b =>
        Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (hpos j c).le
      have hrec : ∀ j b, x (j + 1) b = ∑ c, B b c * x j c + R j b := by
        intro j b
        simp only [hx, hR, hB]
        rw [tileLength_succ_sum j b.1 (K ∪ O) (fun c hc => Finset.mem_union.mpr
          (hKO b.1 b.2 c hc)), Finset.sum_union hdisj]
        congr 1
        exact (Finset.sum_coe_sort K (fun c => ((Q.subst b.1).count c : ℝ) *
          g j c)).symm
      -- the forcing
      have hforce : (∀ j b, R j b = 0) ∨ ∃ μ : ℝ, 0 < μ ∧ ∃ e : ℕ, ∃ C : K → ℝ,
          (∀ b, 0 ≤ C b) ∧ (∃ b, 0 < C b) ∧ ∀ b, GrowthLim (fun j => R j b) e μ (C b) := by
        rcases O.eq_empty_or_nonempty with hOe | hOne
        · left
          intro j b
          simp [hR, hOe]
        · right
          obtain ⟨μ, hμ, e, C', hC'0, ⟨c0, hc0, hc0'⟩, hC'⟩ := exists_maxType O hOne
            (fun c j => g j c) fun c hc => by
              have h := hOmem c hc
              exact hch c h.1 (fun hca => h.2 (hca ▸ haa)) h.2
          refine ⟨μ, hμ, e, fun b => ∑ c ∈ O, ((Q.subst b.1).count c : ℝ) * C' c,
            fun b => Finset.sum_nonneg fun c hc => mul_nonneg (Nat.cast_nonneg _) (hC'0 c hc),
            ⟨⟨a, haK⟩, ?_⟩, fun b => ?_⟩
          · have hcnt : (1 : ℝ) ≤ ((Q.subst a).count c0 : ℝ) := by
              exact_mod_cast List.count_pos_iff.mpr (hOmem c0 hc0).1
            have := Finset.single_le_sum (f := fun c => ((Q.subst a).count c : ℝ) * C' c)
              (fun c hc => mul_nonneg (Nat.cast_nonneg _) (hC'0 c hc)) hc0
            show 0 < ∑ c ∈ O, ((Q.subst a).count c : ℝ) * C' c
            nlinarith
          · exact growthLim_finsetSum O
              (fun c j => ((Q.subst b.1).count c : ℝ) * g j c)
              (fun c => ((Q.subst b.1).count c : ℝ) * C' c) fun c hc => (hC' c hc).const_mul _
      obtain ⟨lam, hlam, d, κ, hκ, hg⟩ := block_growth hPF B hBpos x R
        (fun j b => hpos j b.1) hR0 hrec hforce
      exact ⟨lam, hlam, d, κ ⟨a, haK⟩, hκ _, hg ⟨a, haK⟩⟩
    · -- transient: the largest type among the children
      have hS : ((Q.subst a).toFinset).Nonempty := by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hne a)
        exact ⟨c, List.mem_toFinset.mpr hc⟩
      obtain ⟨μ, hμ, e, C', hC'0, ⟨c0, hc0, hc0'⟩, hC'⟩ := exists_maxType _ hS
        (fun c j => g j c) fun c hc => by
          have hc' := List.mem_toFinset.mp hc
          exact hch c hc' (fun hca => haa (hca ▸ hc'))
            (fun hac => haa (mem_subst_trans hcl hc' hac))
      have hsum := growthLim_finsetSum (Q.subst a).toFinset
        (fun c j => ((Q.subst a).count c : ℝ) * g j c)
        (fun c => ((Q.subst a).count c : ℝ) * C' c) fun c hc => (hC' c hc).const_mul _
      have hsucc : GrowthLim (fun j => g (j + 1) a) e μ
          (∑ c ∈ (Q.subst a).toFinset, ((Q.subst a).count c : ℝ) * C' c) :=
        hsum.congr fun j => (tileLength_succ_sum j a _ fun c hc => List.mem_toFinset.mpr hc).symm
      have hpos' : 0 < ∑ c ∈ (Q.subst a).toFinset, ((Q.subst a).count c : ℝ) * C' c := by
        have hcnt : (1 : ℝ) ≤ ((Q.subst a).count c0 : ℝ) := by
          exact_mod_cast List.count_pos_iff.mpr (List.mem_toFinset.mp hc0)
        have := Finset.single_le_sum (f := fun c => ((Q.subst a).count c : ℝ) * C' c)
          (fun c hc => mul_nonneg (Nat.cast_nonneg _) (hC'0 c hc)) hc0
        nlinarith
      exact ⟨μ, hμ, e, _, div_pos hpos' hμ,
        GrowthLim.unshift (f := fun j => g j a) hsucc hμ⟩
  exact key _ a rfl

/-- Every letter of a nonerasing, occurrence-closed presentation has a growth type. -/
theorem exists_growthLim (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (a : Q.Letter) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧
      GrowthLim (fun j => (Q.tileLength j a : ℝ)) d lam c := by
  classical
  exact exists_growthLim_gen hPF hne.1 hcl (fun j b => (Q.tileLength j b : ℝ))
    (fun j b => by have := one_le_tileLength hne j b; exact_mod_cast this)
    (fun j b => tileLength_succ_sum j b _ fun c hc => List.mem_toFinset.mpr hc) a

end MorphicPresentation

open MorphicPresentation in
/-- Statement, proved. Paper, Appendix E, `d:word-growth-type` (length part): every letter
of a nonerasing, occurrence-closed presentation has `L_j(a) ∼ c j^d λ^j` with `λ ≥ 1`, `c > 0`.
From the Perron theorem for positive matrices (`MorphicInputs.PerronPositive`). -/
theorem wordGrowthType_of (hPF : MorphicInputs.PerronPositive) : WordGrowthType := by
  intro P hne hcl a
  obtain ⟨lam, hlam, d, c, hc, hg⟩ := exists_growthLim hPF hne hcl a
  have h1 : 1 ≤ lam := hg.one_le_lam hlam fun j => by
    have := one_le_tileLength hne j a
    exact_mod_cast this
  refine ⟨lam, h1, d, c, hc, ?_⟩
  have h := hg.const_mul c⁻¹
  rw [inv_mul_cancel₀ hc.ne'] at h
  unfold GrowthLim at h
  refine h.congr fun j => ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

end

end GelfondSarnak.Morphic
