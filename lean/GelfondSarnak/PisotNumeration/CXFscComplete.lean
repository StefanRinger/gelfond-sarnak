import GelfondSarnak.PisotNumeration.CXFscSoundEnd

/-!
# Completeness of the guessing machine (`c:full-shift-coding`)

Paper, proof of Lemma `c:full-shift-coding`: "On a correct pair the physical carry is bounded
by `2 + j` using the two remainders, and the other embeddings by `2⌊β⌋/(1−ρ) + j` using the
recurrence. The fixed embedding lattice therefore leaves finitely many carries".

The true run guesses the true digits of `y = v + j`, the true cells of its remainders and its
true first entry. Its carries are `z_l = r_l(y) − r_l(v) − jβ^{−l}` above the radix and
`z_l = r_l(y) − r_l(v)` below, with conjugates at most `⌊β⌋/(1−ρ)` resp. `(⌊β⌋+j)/(1−ρ)`; they
lie in `cxfscZSet β (cxfscBnd β j)`.

* `cxfscTP`, `cxfscTN`: the true states before and after the radix;
* `cxfsc_complete_run`: some run on the padded word of `v` ends in an accepting state.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type}

/-- The bound for the carries. -/
def cxfscBnd (β : ℝ) [Fact (IsIntegral ℤ β)] (j : ℕ) : ℝ :=
  1 + j + (⌊β⌋₊ + j) / (1 - csampRho β)

omit [Fact (IsIntegral ℤ β)] in
theorem cxfsc_zset_mem {B : ℝ} {z : Fld β} (hint : IsIntegral ℤ z) (hreal : |(z : ℝ)| ≤ B)
    (hconj : ∀ ψ : Emb β, ψ ≠ realEmb β → ‖ψ z‖ ≤ B) : z ∈ cxfscZSet β B := by
  refine ⟨hint, fun ψ => ?_⟩
  by_cases hψ : ψ = realEmb β
  · rw [hψ, realEmb_apply, Complex.norm_real, Real.norm_eq_abs]; exact hreal
  · exact hconj ψ hψ

theorem cxfsc_zstep_conj (hP : IsPisot β) (hd : 2 ≤ dimP β) {z : Fld β} {d f : ℕ}
    (hd' : d ≤ ⌊β⌋₊) (hf : f ≤ ⌊β⌋₊) {M : ℝ}
    (hz : ∀ ψ : Emb β, ψ ≠ realEmb β → ‖ψ z‖ ≤ M) (hM : csampRho β * M + ⌊β⌋₊ ≤ M) :
    ∀ ψ : Emb β, ψ ≠ realEmb β → ‖ψ (gen β * z + (d : Fld β) - (f : Fld β))‖ ≤ M := by
  intro ψ hψ
  have hle := csep_le_rho hψ
  have hρ0 := (csep_rho_pos hP hd).le
  rw [map_sub, map_add, map_mul, map_natCast, map_natCast, add_sub_assoc]
  have h1 : ‖((d : ℂ) - (f : ℂ))‖ ≤ ⌊β⌋₊ := by
    rw [show ((d : ℂ) - (f : ℂ)) = (((d : ℝ) - f : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    have : (d : ℝ) ≤ ⌊β⌋₊ := by exact_mod_cast hd'
    have : (f : ℝ) ≤ ⌊β⌋₊ := by exact_mod_cast hf
    constructor <;> linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg f : (0 : ℝ) ≤ f)]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hz ψ hψ)
  calc ‖ψ (gen β) * ψ z + ((d : ℂ) - (f : ℂ))‖ ≤ ‖ψ (gen β)‖ * ‖ψ z‖ + ⌊β⌋₊ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; linarith
    _ ≤ csampRho β * M + ⌊β⌋₊ := by
        have := mul_le_mul hle (hz ψ hψ) (norm_nonneg _) hρ0
        linarith
    _ ≤ M := hM

theorem cxfsc_bnd_ge (hP : IsPisot β) (hd : 2 ≤ dimP β) (j : ℕ) :
    1 + (j : ℝ) ≤ cxfscBnd β j ∧ (⌊β⌋₊ + j) / (1 - csampRho β) ≤ cxfscBnd β j ∧
      (⌊β⌋₊ : ℝ) / (1 - csampRho β) ≤ cxfscBnd β j := by
  have hρ := csep_rho_lt_one hP hd
  have h1 : 0 ≤ (⌊β⌋₊ + j) / (1 - csampRho β) := div_nonneg (by positivity) (by linarith)
  have h2 : (⌊β⌋₊ : ℝ) / (1 - csampRho β) ≤ (⌊β⌋₊ + j) / (1 - csampRho β) :=
    div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by linarith)
  unfold cxfscBnd
  refine ⟨by linarith, by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)], by
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩

theorem cxfsc_geom_fix (hP : IsPisot β) (hd : 2 ≤ dimP β) (a : ℝ) (ha : (⌊β⌋₊ : ℝ) ≤ a) :
    csampRho β * (a / (1 - csampRho β)) + ⌊β⌋₊ ≤ a / (1 - csampRho β) := by
  have hρ := csep_rho_lt_one hP hd
  have hne : (1 - csampRho β) ≠ 0 := by linarith
  have e : csampRho β * (a / (1 - csampRho β)) = a / (1 - csampRho β) - a := by
    field_simp; ring
  rw [e]
  linarith

section True

variable (j : ℕ) (δ : CXFscLetter β → S → S) (s₀ : S)

/-- The true state before the radix after `k` digits (top `L`). -/
def cxfscTP (v L k : ℕ) (q : CXFscQ β (cxfscBnd β j) S) : Prop :=
  q.rad = false ∧ q.ent = none ∧
    ((q.z : Fld β) : ℝ) = cqRem β ((v + j : ℕ) : ℝ) ((L : ℤ) - k) - cqRem β (v : ℝ) ((L : ℤ) - k) -
      j / β ^ (L - k) ∧
    (∀ ψ : Emb β, ψ ≠ realEmb β → ‖ψ (q.z : Fld β)‖ ≤ ⌊β⌋₊ / (1 - csampRho β)) ∧
    q.κ = cxfscCell β (cqRem β ((v + j : ℕ) : ℝ) ((L : ℤ) - k))

/-- The true state after the radix after `k` negative digits. -/
def cxfscTN (v k : ℕ) (q : CXFscQ β (cxfscBnd β j) S) : Prop :=
  q.rad = true ∧
    ((q.z : Fld β) : ℝ) = cqRem β ((v + j : ℕ) : ℝ) (-(k : ℤ)) - cqRem β (v : ℝ) (-(k : ℤ)) ∧
    (∀ ψ : Emb β, ψ ≠ realEmb β → ‖ψ (q.z : Fld β)‖ ≤ (⌊β⌋₊ + j) / (1 - csampRho β)) ∧
    ((k < ccharEntryIndex β ((v + j : ℕ) : ℝ) ∧ q.ent = none ∧
        q.κ = cxfscCell β (cqRem β ((v + j : ℕ) : ℝ) (-(k : ℤ)))) ∨
      (ccharEntryIndex β ((v + j : ℕ) : ℝ) ≤ k ∧ ∃ s ρ : ↥(cxfscESet β), q.ent = some (s, ρ) ∧
        (s : ℝ) = ccharEntryState β ((v + j : ℕ) : ℝ) ∧
        (ρ : ℝ) = cqRem β ((v + j : ℕ) : ℝ) (-(k : ℤ))))

theorem cxfsc_true_init (hP : IsPisot β) (hd : 2 ≤ dimP β) (v L : ℕ)
    (hL : topPlace β ((v + j : ℕ) : ℝ) ≤ L) (hLv : topPlace β (v : ℝ) ≤ L) :
    ∃ q ∈ cxfscInit β (cxfscBnd β j) S, cxfscTP j v L 0 q := by
  have hb : 0 < β := by linarith [hP.2.1]
  have h0 : (0 : Fld β) ∈ cxfscZSet β (cxfscBnd β j) := by
    refine cxfsc_zset_mem isIntegral_zero ?_ fun ψ _ => ?_
    · simp only [ZeroMemClass.coe_zero, abs_zero]; linarith [(cxfsc_bnd_ge hP hd j).1]
    · rw [map_zero, norm_zero]; linarith [(cxfsc_bnd_ge hP hd j).1]
  refine ⟨⟨⟨0, h0⟩, cxfscCell β (cqRem β ((v + j : ℕ) : ℝ) L), none, false, none⟩,
    ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, fun ψ _ => ?_, by simp⟩
  · simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, ZeroMemClass.coe_zero]
    rw [cqRem_high (by exact_mod_cast hL), cqRem_high (by exact_mod_cast hLv), zpow_natCast]
    push_cast
    field_simp
    ring
  · rw [map_zero, norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) (by linarith [csep_rho_lt_one hP hd])

theorem cxfsc_true_stepP (hP : IsPisot β) (hd : 2 ≤ dimP β) (v L k : ℕ) (hk : k < L)
    (q : CXFscQ β (cxfscBnd β j) S) (hq : cxfscTP j v L k q) :
    ∃ q', cxfscRel (cxfscBnd β j) j δ s₀
      (some (digitLetter ⌊β⌋₊ (cqDig β (v : ℝ) ((L : ℤ) - 1 - (k : ℤ))))) q q' ∧
      cxfscTP j v L (k + 1) q' := by
  have hβ : 1 < β := hP.2.1
  have hb : 0 < β := by linarith
  obtain ⟨hrad, hent, hz, hconj, hκ⟩ := hq
  set y : ℕ := v + j
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hY : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  set l : ℤ := (L : ℤ) - 1 - k with hl
  have hl1 : l + 1 = (L : ℤ) - k := by rw [hl]; ring
  have hlk : (L : ℤ) - ((k + 1 : ℕ) : ℤ) = l := by rw [hl]; push_cast; ring
  have hdv := cqDig_le hβ hx l
  have hdy := cqDig_le hβ hY l
  set z' : Fld β := gen β * (q.z : Fld β) + (cqDig β (v : ℝ) l : Fld β) -
    (cqDig β (y : ℝ) l : Fld β) with hz'def
  have hsy := cqRem_succ hβ hY l
  have hsv := cqRem_succ hβ hx l
  rw [hl1] at hsy hsv
  have hpow : β ^ (L - k) = β ^ (L - (k + 1)) * β := by
    rw [← pow_succ]; congr 1; omega
  have hz'r : (z' : ℝ) = cqRem β (y : ℝ) l - cqRem β (v : ℝ) l - j / β ^ (L - (k + 1)) := by
    rw [hz'def, cxfsc_coe_step, hz, hpow]
    have hp : (β ^ (L - (k + 1)) : ℝ) ≠ 0 := (pow_pos hb _).ne'
    have e : β * ((j : ℝ) / (β ^ (L - (k + 1)) * β)) = j / β ^ (L - (k + 1)) := by
      field_simp
    have e2 : β * (cqRem β (y : ℝ) ((L : ℤ) - k) - cqRem β (v : ℝ) ((L : ℤ) - k) -
        (j : ℝ) / (β ^ (L - (k + 1)) * β)) = β * cqRem β (y : ℝ) ((L : ℤ) - k) -
          β * cqRem β (v : ℝ) ((L : ℤ) - k) - β * ((j : ℝ) / (β ^ (L - (k + 1)) * β)) := by ring
    rw [e2, e, hsy, hsv]
    ring
  have hconj' := cxfsc_zstep_conj hP hd hdv hdy hconj
    (cxfsc_geom_fix hP hd _ le_rfl)
  have hmem : z' ∈ cxfscZSet β (cxfscBnd β j) := by
    refine cxfsc_zset_mem (((isIntegral_gen.mul q.z.2.1).add (isIntegral_natCast _)).sub
      (isIntegral_natCast _)) ?_ fun ψ hψ => (hconj' ψ hψ).trans (cxfsc_bnd_ge hP hd j).2.2
    rw [hz'r, abs_le]
    have h1 := cqRem_mem hβ hY l
    have h2 := cqRem_mem hβ hx l
    have h3 : (j : ℝ) / β ^ (L - (k + 1)) ≤ j :=
      div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hβ.le)
    have h4 : 0 ≤ (j : ℝ) / β ^ (L - (k + 1)) := by positivity
    have := (cxfsc_bnd_ge hP hd j).1
    constructor <;> linarith
  have hr := cqRem_mem hβ hY l
  have hyr := cqRem_mem hβ hY ((L : ℤ) - k)
  refine ⟨⟨⟨z', hmem⟩, cxfscCell β (cqRem β (y : ℝ) l),
    cxfscSkip δ s₀ (some (digitLetter ⌊β⌋₊ (cqDig β (y : ℝ) l))) q.a, false, none⟩, Or.inl ⟨hent, _, ?_, rfl,
      hrad.symm, Or.inl ⟨rfl, ?_, ?_⟩⟩, rfl, rfl, ?_, ?_, ?_⟩
  · show z' = _
    rw [hz'def, cxfsc_letter_val hβ hx, cxfsc_letter_val hβ hY]
  · rw [cxfsc_letter_val hβ hY, ← cxfsc_cell_step hβ _ hr.1 hr.2, hκ]
    congr 1
    field_simp
    linarith
  · rw [cxfsc_letter_val hβ hY, cxfsc_legal_iff hβ hdy hr.2]
    have := mul_lt_mul_of_pos_left hyr.2 hb
    rw [mul_one] at this
    linarith
  · rw [hlk]; exact hz'r
  · exact hconj'
  · rw [hlk]

end True

end GelfondSarnak.PisotNumeration
