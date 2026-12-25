import GelfondSarnak.Morphic.OAIUnlitClass
import GelfondSarnak.Morphic.OAIGapClass

/-!
# Zero exclusions and the cut count for retained lines

OAI, proof of Lemma 14.3: "An unlit core occurrence makes `K_d = 0`. A primitive specification
supported on `F` and qualifying at a trace vertex makes the corresponding `Y` factor zero for every
remaining coordinate assignment. Discard these configurations. ... Cut every tree edge having an
unlit fixed occurrence. There are fewer than `t₀` such edges."

* `CoreLit`: every core occurrence of the line is lit;
* `lineKernel_eq_zero_of_not_coreLit`: otherwise the kernel `K_d(x)` vanishes;
* `prod_oaiY_eq_zero_of_not_noFixedQual`: if a primitive specification supported on the fixed
  primes qualifies at a tree vertex, the product of the `1_Y` factors vanishes;
* `card_cutEdges_le_unlit`: when all core occurrences are lit, the cut edges are at most the
  unlit repeated center occurrences.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical

/-- Every core occurrence of the line is lit: `p ∣ x + b_i` for each core prime `p ∣ lab i`. -/
def CoreLit (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) (x : ℤ) : Prop :=
  ∀ i < n, ∀ p ∈ (lab i).primeFactors, p ∈ coreBand B → (p : ℤ) ∣ x + pathOff h sg lab i

/-- "An unlit core occurrence makes `K_d = 0`." -/
theorem lineKernel_eq_zero_of_not_coreLit (B : ℝ) (h : ℕ) {n : ℕ} {D : Finset ℕ}
    (w : ℕ → ℤ → ℝ) (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ)
    (hx : ¬ CoreLit h B n (extSgn ε) (extLab e) x) : lineKernel B h w ε e x = 0 := by
  unfold CoreLit at hx
  push Not at hx
  obtain ⟨i, hi, p, hp, hpC, hnd⟩ := hx
  unfold lineKernel
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin n)) ?_
  have hlab : extLab e i = ((e ⟨i, hi⟩ : D) : ℕ) := extLab_of_lt e hi
  have hoff : lineOffset h ε e ((⟨i, hi⟩ : Fin n) : ℕ) = pathOff h (extSgn ε) (extLab e) i :=
    lineOffset_eq_pathOff h ε e hi.le
  have hpd : p ∈ ((e ⟨i, hi⟩ : D) : ℕ).primeFactors ∩ coreBand B := by
    rw [← hlab]; exact Finset.mem_inter.2 ⟨hp, hpC⟩
  have hdiv : (p : ℤ) ∣ (coreDivisor B ((e ⟨i, hi⟩ : D) : ℕ) : ℤ) := by
    unfold coreDivisor
    exact Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ hpd)
  have hcore : ¬ (coreDivisor B ((e ⟨i, hi⟩ : D) : ℕ) : ℤ) ∣
      x + lineOffset h ε e ((⟨i, hi⟩ : Fin n) : ℕ) := by
    rw [hoff]
    exact fun h' => hnd (hdiv.trans h')
  simp [edgeWeight, hcore]

/-- "A primitive specification supported on `F` and qualifying at a trace vertex makes the
corresponding `Y` factor zero." -/
theorem prod_oaiY_eq_zero_of_not_noFixedQual (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ}
    (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) (hx : ¬ NoFixedQual h B D ε e x) :
    ∏ j ∈ Finset.range (n + 1),
      (oaiY B h D).indicator (fun _ => (1 : ℝ)) (x + lineOffset h ε e j) = 0 := by
  unfold NoFixedQual at hx
  push Not at hx
  obtain ⟨τ, hV, hP, -, w, hw, hq⟩ := hx
  have hwn : w ≤ n := (mem_lineTree_V.1 hw).1
  refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le hwn)) ?_
  apply Set.indicator_of_notMem
  intro hY
  rw [lineOffset_eq_pathOff h ε e hwn] at hY
  exact hY τ hV hP hq

/-- With all core occurrences lit, the cut edges inject into the unlit repeated center
occurrences. -/
theorem card_cutEdges_le_unlit (h : ℕ) (B : ℝ) {n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}
    (hlab0 : ∀ i < n, lab i ≠ 0) (hband : ∀ i < n, (lab i).primeFactors ⊆ bandSet B) {x : ℤ}
    (hcore : CoreLit h B n sg lab x) :
    (cutEdges h n sg lab (fixedSet B n lab) x).card ≤
      unlitCount n lab (pathOff h sg lab) (repCenter B n lab) x := by
  set T := lineTree n (pathOff h sg lab)
  set U := (repCenter B n lab).sigma fun p =>
    (occ n lab p).filter fun i => ¬ (p : ℤ) ∣ x + pathOff h sg lab i
  have hU : U.card = unlitCount n lab (pathOff h sg lab) (repCenter B n lab) x := by
    rw [Finset.card_sigma]; rfl
  rw [← hU]
  have hwit : ∀ c ∈ cutEdges h n sg lab (fixedSet B n lab) x, ∃ q ∈ fixedSet B n lab,
      q ∣ lab (c - 1) ∧ ¬ (q : ℤ) ∣ x + pathOff h sg lab (c - 1) := fun c hc =>
    (Finset.mem_filter.1 hc).2
  let qf : ℕ → ℕ := fun c =>
    if hc : c ∈ cutEdges h n sg lab (fixedSet B n lab) x then Classical.choose (hwit c hc) else 0
  have hqf : ∀ c (hc : c ∈ cutEdges h n sg lab (fixedSet B n lab) x), qf c ∈ fixedSet B n lab ∧
      qf c ∣ lab (c - 1) ∧ ¬ (qf c : ℤ) ∣ x + pathOff h sg lab (c - 1) := by
    intro c hc
    simp only [qf, hc, ↓reduceDIte]
    exact Classical.choose_spec (hwit c hc)
  refine Finset.card_le_card_of_injOn (fun c => (⟨qf c, c - 1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
  · intro c hc
    have hc' := Finset.mem_coe.1 hc
    obtain ⟨hqF, hqd, hqu⟩ := hqf c hc'
    have hcV : c ∈ T.V := Finset.mem_of_mem_erase (Finset.mem_filter.1 hc').1
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.1 hc').1
    have hcn : c ≤ n := (mem_lineTree_V.1 hcV).1
    have hi : c - 1 < n := by omega
    have hqsupp := (Finset.mem_filter.1 hqF).1
    obtain ⟨i', hi', hqi'⟩ := Finset.mem_biUnion.1 hqsupp
    have hqprime : (qf c).Prime := Nat.prime_of_mem_primeFactors hqi'
    have hqpf : qf c ∈ (lab (c - 1)).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hqprime, hqd, hlab0 _ hi⟩
    have hqS : qf c ∈ bandSet B := hband _ hi hqpf
    have hqnC : qf c ∉ coreBand B := fun hC => hqu (hcore _ hi _ hqpf hC)
    have hqZ : qf c ∈ centerBand B := by
      rcases Finset.mem_union.1 hqS with h1 | h1
      · exact absurd h1 hqnC
      · exact h1
    have hocc : 2 ≤ (occ n lab (qf c)).card := by
      rcases (Finset.mem_filter.1 hqF).2 with h1 | h1
      · exact absurd h1 hqnC
      · exact h1
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hqsupp, hqZ, hocc⟩, ?_⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hqd⟩, hqu⟩
  · intro c hc c' hc' hcc
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).1
    have hc0' : c' ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).1
    have h2 : c - 1 = c' - 1 := by
      have := (Sigma.mk.inj_iff.1 hcc).2
      exact eq_of_heq this
    omega

end

end GelfondSarnak.Morphic
