import GelfondSarnak.PisotNumeration.CQuadTileCoding

/-!
# Lemma `c:quadratic-finiteness`: surjectivity and uniqueness of the coding

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness`, both norms: "Away from the countable
union of greedy cuts and edges at all heights the coding is unique."

* `isLift_step`: the digit step `(r, y) ↦ (βr − e, e + γy)` covers `M = diag(β, γ)` modulo `Γ`;
* `tile_step_pos`, `tile_step_neg`: with `e = ⌊βr⌋` it maps the half-open domain into the half-open domain; for negative
  norm it exchanges the two half-open sides in `y`;
* `code_exists`: hence the half-open lifts of all `M^{−l}P` are the points `(r_l, y_l)` of one legal
  word, which codes `P`;
* `code_unique`: off the exceptional set every `M^{−l}P` has a lift in the interior of `T`, which is
  the only lift in `T`, and the digits are `f_l = βr_{l+1} − r_l`;
* `cQuadTileCoding_holds`: `CQuadTileCodingStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

namespace CQuadData

theorem SideRel.mono {L : ℝ → ℝ → Prop} (hL : SideRel L) {a b a' b' : ℝ} (h : L a b)
    (ha : a' ≤ a) (hb : b ≤ b') : L a' b' := by
  rcases hL with rfl | rfl
  · exact ha.trans (le_trans h hb)
  · exact ha.trans_lt (lt_of_lt_of_le h hb)

theorem SideRel.scale {L : ℝ → ℝ → Prop} (hL : SideRel L) {a b t : ℝ} (ht : 0 < t) :
    L (t * a) (t * b) ↔ L a b := by
  rcases hL with rfl | rfl
  · exact mul_le_mul_iff_right₀ ht
  · exact mul_lt_mul_iff_right₀ ht

theorem SideRel.neg {L : ℝ → ℝ → Prop} (hL : SideRel L) {a b : ℝ} :
    L (-b) (-a) ↔ L a b := by
  rcases hL with rfl | rfl
  · exact neg_le_neg_iff
  · exact neg_lt_neg_iff

theorem SideRel.dual {L : ℝ → ℝ → Prop} (hL : SideRel L) :
    SideRel fun a b => ¬ L b a := by
  rcases hL with rfl | rfl
  · right; funext a b; exact propext not_le
  · left; funext a b; exact propext not_lt

variable {q : CQuadData}

/-! ### The digit step on the half-open domains -/

/-- Paper: c:quadratic-finiteness ("Each allowed digit map fills its half-open subinterval"), in
the plane, positive norm: the digit step maps the half-open domain into itself. -/
theorem tile_step_pos (hσ : q.σ = 1) {L : ℝ → ℝ → Prop} (hL : SideRel L) {r y : ℝ} {e : ℕ}
    (h : q.InCol L r y) (he0 : (e : ℝ) ≤ q.β * r) (he1 : q.β * r < e + 1) :
    q.InCol L (q.β * r - e) (e + q.γ * y) := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  obtain ⟨hg, hbc⟩ := q.tile_pos hσ
  have hg0 : 0 < q.γ := by linarith
  have hgb : q.γ * q.β = 1 := by
    have := q.mul_eq; rw [hσ] at this; push_cast at this; linarith
  have hgb1 : q.γ * (q.β - 1) = q.capC := by rw [mul_sub, hgb, hg]; ring
  have hb := q.beta_pos
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  obtain ⟨r0, r1, hlo, htop⟩ := h
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [q.tile_lowY_pos hσ] at hlo ⊢
    refine hL.mono ((hL.scale hg0).2 hlo) (by simp) (by linarith)
  -- a bound `e + 1 ≤ k` between natural numbers from a strict real bound
  have hnat : ∀ k : ℕ, (e : ℝ) < k → (e : ℝ) + 1 ≤ k := fun k hk => by
    have : e < k := by exact_mod_cast hk
    exact_mod_cast this
  rcases htop with ⟨hrc, ht⟩ | ⟨hrc, ht⟩
  · have h1 : q.β * r < q.β * q.capC := mul_lt_mul_of_pos_left hrc hb
    have ht' : ¬ L 1 (q.γ * y) := by
      rw [← hgb]; exact fun h' => ht ((hL.scale hg0).1 h')
    have hek : (e : ℝ) + 1 ≤ q.digA := hnat _ (by linarith)
    by_cases hc : q.β * r - e < q.capC
    · refine Or.inl ⟨hc, fun h' => ht' ?_⟩
      exact hL.mono ((hL.shift (a' := q.β - e) (b' := q.γ * y) (by ring)).1 h')
        (by linarith) le_rfl
    · push Not at hc
      refine Or.inr ⟨hc, fun h' => ht' ?_⟩
      have hek2 : (e : ℝ) + 2 ≤ q.digA := by
        have h2 : (e : ℝ) + 1 < q.digA := by linarith
        have h3 : e + 1 < q.digA := by exact_mod_cast h2
        exact_mod_cast h3
      exact hL.mono ((hL.shift (a' := q.β - 1 - e) (b' := q.γ * y) (by ring)).1 h')
        (by linarith) le_rfl
  · have h1 : q.β * q.capC ≤ q.β * r := mul_le_mul_of_nonneg_left hrc hb.le
    have h2 : q.β * r < q.β * 1 := mul_lt_mul_of_pos_left r1 hb
    have ht' : ¬ L q.capC (q.γ * y) := by
      rw [← hgb1]; exact fun h' => ht ((hL.scale hg0).1 h')
    by_cases hc : q.β * r - e < q.capC
    · refine Or.inl ⟨hc, fun h' => ht' ?_⟩
      have h3 : (e : ℝ) ≤ q.digA := by
        have h4 : (e : ℝ) < q.digA + 1 := by linarith
        have h5 : e < q.digA + 1 := by exact_mod_cast h4
        exact_mod_cast Nat.lt_succ_iff.1 h5
      exact hL.mono ((hL.shift (a' := q.β - e) (b' := q.γ * y) (by ring)).1 h')
        (by linarith) le_rfl
    · push Not at hc
      refine Or.inr ⟨hc, fun h' => ht' ?_⟩
      have hek : (e : ℝ) + 1 ≤ q.digA := hnat _ (by linarith)
      exact hL.mono ((hL.shift (a' := q.β - 1 - e) (b' := q.γ * y) (by ring)).1 h')
        (by linarith) le_rfl

/-- The digit step for negative norm: it maps the half-open domain with side `L` into the
half-open domain with the other side, since `γ < 0`. -/
theorem tile_step_neg (hσ : q.σ = -1) {L : ℝ → ℝ → Prop} (hL : SideRel L) {r y : ℝ} {e : ℕ}
    (h : q.InCol L r y) (he0 : (e : ℝ) ≤ q.β * r) (he1 : q.β * r < e + 1) :
    q.InCol (fun a b => ¬ L b a) (q.β * r - e) (e + q.γ * y) := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  obtain ⟨hg, hbc⟩ := q.tile_neg hσ
  have hb := q.beta_pos
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  obtain ⟨r0, r1, hlo, htop⟩ := h
  have h2 : q.β * r < q.β * 1 := mul_lt_mul_of_pos_left r1 hb
  have hng : q.γ * y = -(q.capC * y) := by rw [hg]; ring
  have hup : L (q.γ * y) q.capC := by
    rw [q.tile_lowY_neg hσ] at hlo
    have := (hL.neg).2 ((hL.scale fc0).2 hlo)
    rw [hng]; simpa using this
  have hbt : ¬ L q.β y := by
    rcases htop with ⟨-, ht⟩ | ⟨-, ht⟩
    · exact ht
    · exact fun h' => ht (hL.mono h' (by linarith) le_rfl)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [q.tile_lowY_neg hσ]
    intro h'
    apply hbt
    have h3 : L (-(q.capC * y)) (-(q.capC * q.β)) := by
      refine hL.mono h' (by rw [hng]; linarith) (by linarith)
    exact (hL.scale fc0).1 ((hL.neg).1 h3)
  have hup' : ∀ t : ℝ, (e : ℝ) + q.capC ≤ t → L (e + q.γ * y) t := by
    intro t ht
    exact hL.mono ((hL.shift (a' := e + q.γ * y) (b' := e + q.capC) (by ring)).1 hup)
      le_rfl ht
  have h3 : e ≤ q.digA := by
    have h4 : (e : ℝ) < q.digA + 1 := by linarith
    have h5 : e < q.digA + 1 := by exact_mod_cast h4
    exact Nat.lt_succ_iff.1 h5
  have h3' : (e : ℝ) ≤ q.digA := by exact_mod_cast h3
  by_cases hc : q.β * r - e < q.capC
  · exact Or.inl ⟨hc, not_not.2 (hup' _ (by linarith))⟩
  · push Not at hc
    have h4 : (e : ℝ) < q.digA := by linarith
    have h5 : e + 1 ≤ q.digA := by exact_mod_cast h4
    have h6 : (e : ℝ) + 1 ≤ q.digA := by exact_mod_cast h5
    exact Or.inr ⟨hc, not_not.2 (hup' _ (by linarith))⟩

/-- The half-open sides at the cuts `l ∈ ℤ`: constant for positive norm, alternating for negative
norm. -/
theorem exists_sides : ∃ Ls : ℤ → ℝ → ℝ → Prop, (∀ l, SideRel (Ls l)) ∧
    ∀ (l : ℤ) (r y : ℝ) (e : ℕ), q.InCol (Ls (l + 1)) r y → (e : ℝ) ≤ q.β * r → q.β * r < e + 1 →
      q.InCol (Ls l) (q.β * r - e) (e + q.γ * y) := by
  rcases q.hσ with hσ | hσ
  · exact ⟨fun _ a b => a ≤ b, fun _ => Or.inl rfl, fun l r y e h h0 h1 =>
      tile_step_pos hσ (Or.inl rfl) h h0 h1⟩
  · refine ⟨fun l a b => if Even l then a ≤ b else a < b, fun l => ?_, fun l r y e h h0 h1 => ?_⟩
    · by_cases hl : Even l
      · left; funext a b; simp [hl]
      · right; funext a b; simp [hl]
    · by_cases hl : Even l
      · have hl' : ¬ Even (l + 1) := by rw [Int.even_add_one]; exact not_not.2 hl
        simp only [hl', hl, ite_true, ite_false] at h ⊢
        have := tile_step_neg hσ (L := fun a b => a < b) (Or.inr rfl) h h0 h1
        simpa only [not_lt] using this
      · have hl' : Even (l + 1) := by rw [Int.even_add_one]; exact hl
        simp only [hl', hl, ite_true, ite_false] at h ⊢
        have := tile_step_neg hσ (L := fun a b => a ≤ b) (Or.inl rfl) h h0 h1
        simpa only [not_le] using this

/-! ### The digit step covers `M` -/

theorem gamma_ne_zero : q.γ ≠ 0 := by
  intro h
  have := q.mul_eq
  rw [h, mul_zero] at this
  rcases q.hσ with hσ | hσ <;> rw [hσ] at this <;> norm_num at this

/-- Paper: c:quadratic-finiteness ("`p_l = M^{−l}p_0`. In lattice coordinates `M` is integral and
invertible over `ℤ`"): `(r', y')` is a lift of `P` exactly when `(βr' − e, e + γy')` is a lift of
`MP`. -/
theorem isLift_step (P p : ℝ × ℝ) (e : ℤ) :
    q.IsLift (q.β * P.1, q.γ * P.2) (q.β * p.1 - e, e + q.γ * p.2) ↔ q.IsLift P p := by
  have hb := q.beta_pos.ne'
  have hg := gamma_ne_zero (q := q)
  have s1 := q.sq_eq
  have s2 := q.gamma_sq
  have hs : (q.σ : ℝ) * q.σ = 1 := by
    rcases q.hσ with hσ | hσ <;> rw [hσ] <;> norm_num
  rw [isLift_iff, isLift_iff]
  constructor
  · rintro ⟨M, K, h1, h2⟩
    simp only at h1 h2
    refine ⟨K + q.a * q.σ * (M - e), -(q.σ * (M - e)), ?_, ?_⟩
    · apply mul_left_cancel₀ hb
      push_cast
      linear_combination h1 - (q.σ * (M - e)) * s1 + (M - e) * hs
    · apply mul_left_cancel₀ hg
      push_cast
      linear_combination h2 + (q.σ * (M - e)) * s2 - (M - e) * hs
  · rintro ⟨M, K, h1, h2⟩
    refine ⟨e - q.σ * K, M + q.a * K, ?_, ?_⟩
    · simp only
      rw [h1]; push_cast
      linear_combination -(K : ℝ) * s1
    · simp only
      rw [h2]; push_cast
      linear_combination (K : ℝ) * s2

theorem hyp_succ (l : ℤ) (P : ℝ × ℝ) :
    q.hyp (l + 1) P = (q.β * (q.hyp l P).1, q.γ * (q.hyp l P).2) := by
  unfold hyp
  rw [zpow_add_one₀ q.beta_pos.ne', zpow_add_one₀ gamma_ne_zero]
  ext <;> simp only <;> ring

theorem hyp_zero (P : ℝ × ℝ) : q.hyp 0 P = P := by simp [hyp]

theorem hyp_neg_cancel (l : ℤ) (P : ℝ × ℝ) : q.hyp l (q.hyp (-l) P) = P := by
  unfold hyp
  have h1 : q.β ^ l * q.β ^ (-l) = 1 := by
    rw [← zpow_add₀ q.beta_pos.ne', add_neg_cancel, zpow_zero]
  have h2 : q.γ ^ l * q.γ ^ (-l) = 1 := by
    rw [← zpow_add₀ gamma_ne_zero, add_neg_cancel, zpow_zero]
  ext <;> simp only
  · rw [← mul_assoc, h1, one_mul]
  · rw [← mul_assoc, h2, one_mul]

/-- For a sequence of points related by digit steps, all `p_l` are lifts of `M^{−l}P` as soon as
one of them is. -/
theorem isLift_orbit {p : ℤ → ℝ × ℝ} {e : ℤ → ℤ}
    (hp : ∀ l, p l = (q.β * (p (l + 1)).1 - e l, e l + q.γ * (p (l + 1)).2)) {P : ℝ × ℝ}
    (h0 : q.IsLift P (p 0)) (l : ℤ) : q.IsLift (q.hyp (-l) P) (p l) := by
  have step : ∀ l : ℤ, q.IsLift (q.hyp (-l) P) (p l) ↔
      q.IsLift (q.hyp (-(l + 1)) P) (p (l + 1)) := by
    intro l
    rw [show -l = -(l + 1) + 1 by ring, hyp_succ, hp l]
    exact isLift_step _ _ _
  induction l using Int.induction_on with
  | zero => rw [neg_zero, hyp_zero]; exact h0
  | succ i ih => exact (step _).1 ih
  | pred i ih => exact (step _).2 (by rwa [sub_add_cancel])

/-- The coding points of a legal word are related by digit steps. -/
theorem codeP_step {f : ℤ → ℕ} (hf : q.Legal f) (l : ℤ) :
    q.codeP f l = (q.β * (q.codeP f (l + 1)).1 - (f l : ℤ),
      (f l : ℤ) + q.γ * (q.codeP f (l + 1)).2) := by
  have h1 := codeR_succ (legal_le hf) l
  have h2 := codeY_succ (legal_le hf) l
  ext
  · simp only [codeP, Int.cast_natCast]; linarith
  · simp only [codeP, Int.cast_natCast]; exact h2

/-- Paper: c:quadratic-finiteness ("one has `p_l = M^{−l}p_0`"). -/
theorem codes_orbit {f : ℤ → ℕ} {P : ℝ × ℝ} (h : q.Codes f P) (l : ℤ) :
    q.IsLift (q.hyp (-l) P) (q.codeP f l) :=
  isLift_orbit (codeP_step h.1) h.2 l

/-! ### Surjectivity -/

/-- Paper: c:quadratic-finiteness (surjectivity of the coding map). Every point of the plane is
coded by a legal word. -/
theorem code_exists (P : ℝ × ℝ) : ∃ f : ℤ → ℕ, q.Codes f P := by
  obtain ⟨Ls, hLs, hstep⟩ := exists_sides (q := q)
  have hb := q.beta_pos
  -- the half-open lifts of all `M^{−l}P`
  have hex : ∀ l : ℤ, ∃ p : ℝ × ℝ, q.InCol (Ls l) p.1 p.2 ∧ q.IsLift (q.hyp (-l) P) p := by
    intro l
    obtain ⟨M, K, h⟩ := tile_exists_lift (q := q) (hLs l) (-(q.hyp (-l) P).1) (q.hyp (-l) P).2
    exact ⟨(_, _), h, q.isLift_iff.2 ⟨M, K, rfl, rfl⟩⟩
  choose p hp hl using hex
  set f : ℤ → ℕ := fun l => ⌊q.β * (p (l + 1)).1⌋₊ with hf
  have hrec : ∀ l, p l = (q.β * (p (l + 1)).1 - (f l : ℤ), (f l : ℤ) + q.γ * (p (l + 1)).2) := by
    intro l
    have h0 : 0 ≤ q.β * (p (l + 1)).1 := mul_nonneg hb.le (hp (l + 1)).1
    have h1 := hstep l _ _ (f l) (hp (l + 1)) (Nat.floor_le h0) (Nat.lt_floor_add_one _)
    have h2 := (isLift_step (q := q) _ (p (l + 1)) (f l : ℤ)).2 (hl (l + 1))
    rw [← hyp_succ, show -(l + 1) + 1 = -l by ring] at h2
    obtain ⟨M, K, h3, h4⟩ := q.isLift_diff h2 (hl l)
    simp only [Int.cast_natCast] at h3 h4 ⊢
    obtain ⟨hM, hK⟩ := tile_unique_lift (hLs l) h1 (hp l) M K h3 h4
    subst hM; subst hK
    ext
    · rw [h3]; simp
    · rw [h4]; simp
  have hrs : ∀ l, q.β * (p (l + 1)).1 = f l + (p l).1 := fun l => by
    have := congrArg Prod.fst (hrec l)
    simp only [Int.cast_natCast] at this; linarith
  have hys : ∀ l, (p l).2 = f l + q.γ * (p (l + 1)).2 := fun l => by
    have := congrArg Prod.snd (hrec l)
    simpa only [Int.cast_natCast] using this
  have hleg : q.Legal f := (legal_of_rem (r := fun l => (p l).1) (fun l => (hp l).1)
    (fun l => (hp l).2.1) hrs).1
  refine ⟨f, hleg, ?_⟩
  have hbd : ∀ l, |(p l).1| ≤ q.β ∧ |(p l).2| ≤ q.β := by
    intro l
    have h1 := q.inCol_mem_tile (hLs l) (hp l)
    obtain ⟨a1, a2, a3, a4, -⟩ := q.tile_mem.1 h1
    have := q.one_lt
    have := (q.tile_facts).2.2.2.2.2.2.2.1
    simp only at a1 a2 a3 a4
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨e1, e2⟩ := code_eq_of_rec (legal_le hleg) (fun l => (hbd l).1) (fun l => (hbd l).2)
    hrs hys 0
  have e : q.codeP f 0 = p 0 := Prod.ext e1 e2
  rw [e]
  have := hl 0
  rwa [neg_zero, hyp_zero] at this

/-- At a point of the interior of `T` every code has `(r_0, y_0)` equal to that point. -/
theorem codes_interior {p : ℝ × ℝ} (hp : p ∈ interior q.Tile) {f : ℤ → ℕ}
    (hf : q.Codes f (-p.1, p.2)) : q.codeP f 0 = p :=
  (q.tile_interior_excludes (q.isLift_reflect p) hf.2 hp (code_bounds hf.1 0).1).symm

/-! ### The edges and the exceptional set -/

variable (q)

/-- The six edges form the boundary of `T`. -/
theorem tile_diff_interior : q.Tile \ interior q.Tile = ⋃₀ q.tileEdges := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  have hlt := q.tile_lowY_lt
  have hb := q.one_lt
  ext p
  rw [Set.mem_sdiff, tile_mem, tile_mem_interior]
  simp only [tileEdges, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h⟩
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have d1 : 0 < p.1 := lt_of_le_of_ne h1 (fun h' => absurd (c1 h'.symm h3) (not_lt.2 h4))
    have d3 : q.lowY < p.2 := lt_of_le_of_ne h3 (fun h' => c4 ⟨h1, h2⟩ h'.symm)
    have d2 : p.1 < 1 := by
      refine lt_of_le_of_ne h2 (fun h' => ?_)
      have := c2 h' h3
      rcases h5 with h5 | h5 <;> linarith
    have d4 : p.2 < q.β := by
      refine lt_of_le_of_ne h4 (fun h' => ?_)
      rcases h5 with h5 | h5
      · exact c6 ⟨h1, h5⟩ h'
      · linarith
    refine h ⟨d1, d2, d3, d4, ?_⟩
    by_contra hc'
    push Not at hc'
    obtain ⟨e1, e2⟩ := hc'
    rcases h5 with h5 | h5
    · exact absurd (c3 (le_antisymm h5 e1) e2) (not_lt.2 h4)
    · exact c5 ⟨e1, h2⟩ (le_antisymm h5 e2)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ |
      ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨by linarith, by linarith, h2, h3, Or.inl (by linarith)⟩, fun h => by linarith [h.1]⟩
    · exact ⟨⟨by linarith, by linarith, h2, by linarith, Or.inr h3⟩, fun h => by linarith [h.2.1]⟩
    · refine ⟨⟨by linarith, by linarith, by linarith, h3, Or.inl h1.le⟩, fun h => ?_⟩
      rcases h.2.2.2.2 with h' | h' <;> linarith
    · refine ⟨⟨h1, h2, h3.ge, by linarith, Or.inr (by linarith)⟩, fun h => by linarith [h.2.2.1]⟩
    · refine ⟨⟨by linarith, h2, by linarith, by linarith, Or.inr h3.le⟩, fun h => ?_⟩
      rcases h.2.2.2.2 with h' | h' <;> linarith
    · exact ⟨⟨h1, by linarith, by linarith, h3.le, Or.inl h2⟩, fun h => by linarith [h.2.2.2.1]⟩

theorem frontier_tile : frontier q.Tile = ⋃₀ q.tileEdges := by
  rw [frontier, q.tile_isClosed.closure_eq, q.tile_diff_interior]

theorem tileEdges_finite : q.tileEdges.Finite := by
  unfold tileEdges
  simp

theorem tileEdges_axis : ∀ e ∈ q.tileEdges, IsAxisSegment e := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  have hlt := q.tile_lowY_lt
  have hb := q.one_lt
  intro e he
  simp only [tileEdges, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, _, _, by linarith, rfl⟩
  · exact Or.inl ⟨_, _, _, hlt.le, rfl⟩
  · exact Or.inl ⟨_, _, _, by linarith, rfl⟩
  · exact Or.inr ⟨_, _, _, zero_le_one, rfl⟩
  · exact Or.inr ⟨_, _, _, fc1.le, rfl⟩
  · exact Or.inr ⟨_, _, _, fc0.le, rfl⟩

end CQuadData

/-- The image of a compact interval under an affine map is a compact interval. -/
theorem image_affine_Icc_eq (s t : ℝ) {v w : ℝ} (hvw : v ≤ w) :
    ∃ v' w' : ℝ, v' ≤ w' ∧ (fun u : ℝ => s * u + t) '' Set.Icc v w = Set.Icc v' w' := by
  refine ⟨min (s * v + t) (s * w + t), max (s * v + t) (s * w + t), min_le_max, ?_⟩
  have h : (fun u : ℝ => s * u + t) = (fun u => u + t) ∘ (fun u => s * u) := rfl
  rw [← Set.uIcc_of_le hvw, h, Set.image_comp, Set.image_const_mul_uIcc, Set.image_add_const_uIcc]
  rfl

/-- Axis-parallel segments are preserved by diagonal affine maps. -/
theorem IsAxisSegment.image {e : Set (ℝ × ℝ)} (he : IsAxisSegment e) (s t s' t' : ℝ) :
    IsAxisSegment ((fun p : ℝ × ℝ => (s * p.1 + t, s' * p.2 + t')) '' e) := by
  have hprod : ∀ I J : Set ℝ, (fun p : ℝ × ℝ => (s * p.1 + t, s' * p.2 + t')) '' (I ×ˢ J) =
      ((fun u => s * u + t) '' I) ×ˢ ((fun u => s' * u + t') '' J) := fun I J =>
    (Set.prod_image_image_eq (m₁ := fun u => s * u + t) (m₂ := fun u => s' * u + t')).symm
  rcases he with ⟨u, v, w, hvw, rfl⟩ | ⟨u, v, w, hvw, rfl⟩
  · obtain ⟨v', w', h1, h2⟩ := image_affine_Icc_eq s' t' hvw
    exact Or.inl ⟨s * u + t, v', w', h1, by rw [hprod, Set.image_singleton, h2]⟩
  · obtain ⟨v', w', h1, h2⟩ := image_affine_Icc_eq s t hvw
    exact Or.inr ⟨s' * u + t', v', w', h1, by rw [hprod, Set.image_singleton, h2]⟩

theorem IsAxisSegment.volume_eq_zero {e : Set (ℝ × ℝ)} (he : IsAxisSegment e) : volume e = 0 := by
  rcases he with ⟨u, v, w, -, rfl⟩ | ⟨u, v, w, -, rfl⟩ <;>
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton] <;> simp

namespace CQuadData

variable (q : CQuadData)

/-- `E` is a countable union of compact axis-parallel segments. -/
theorem excSet_segments :
    ∃ S : Set (Set (ℝ × ℝ)), S.Countable ∧ (∀ s ∈ S, IsAxisSegment s) ∧ q.excSet = ⋃₀ S := by
  refine ⟨⋃ (l : ℤ) (M : ℤ) (K : ℤ),
    (fun e => (fun p : ℝ × ℝ => q.hyp l ((-p.1, p.2) + q.lat M K)) '' e) '' q.tileEdges, ?_, ?_, ?_⟩
  · exact Set.countable_iUnion fun l => Set.countable_iUnion fun M => Set.countable_iUnion fun K =>
      (q.tileEdges_finite.image _).countable
  · intro s hs
    simp only [Set.mem_iUnion, Set.mem_image] at hs
    obtain ⟨l, M, K, e, he, rfl⟩ := hs
    have := (q.tileEdges_axis e he).image (-q.β ^ l) (q.β ^ l * (q.lat M K).1) (q.γ ^ l)
      (q.γ ^ l * (q.lat M K).2)
    have e1 : (fun p : ℝ × ℝ => q.hyp l ((-p.1, p.2) + q.lat M K)) = fun p : ℝ × ℝ =>
        (-q.β ^ l * p.1 + q.β ^ l * (q.lat M K).1, q.γ ^ l * p.2 + q.γ ^ l * (q.lat M K).2) := by
      funext p
      ext <;> simp only [hyp, Prod.fst_add, Prod.snd_add] <;> ring
    rw [e1]; exact this
  · ext P
    simp only [excSet, Set.sUnion_iUnion, Set.sUnion_image]

theorem excSet_volume : volume q.excSet = 0 := by
  obtain ⟨S, hS, hax, h⟩ := q.excSet_segments
  rw [h]
  exact measure_sUnion_null_iff hS |>.2 fun s hs => (hax s hs).volume_eq_zero

variable {q}

/-- Off `E` every `M^{−l}P` has a lift in the interior of `T`. -/
theorem exists_interior_lift {P : ℝ × ℝ} (hP : P ∉ q.excSet) (l : ℤ) :
    ∃ p ∈ interior q.Tile, q.IsLift (q.hyp (-l) P) p := by
  obtain ⟨p, hp, hl⟩ := q.tileHO_exists (q.hyp (-l) P)
  refine ⟨p, ?_, hl⟩
  by_contra hc
  have h1 : p ∈ ⋃₀ q.tileEdges := by
    rw [← q.tile_diff_interior]; exact ⟨q.tileHO_subset hp, hc⟩
  obtain ⟨e, he, hpe⟩ := h1
  obtain ⟨M, K, h⟩ := hl
  refine hP ?_
  simp only [excSet, Set.mem_iUnion]
  refine ⟨l, -M, -K, e, he, p, hpe, ?_⟩
  simp only
  rw [h]
  conv_rhs => rw [← hyp_neg_cancel (q := q) l P]
  congr 1
  ext <;> simp only [lat, Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

/-- Paper: c:quadratic-finiteness ("Away from the countable union of greedy cuts and edges at all
heights the coding is unique"). -/
theorem code_unique {P : ℝ × ℝ} (hP : P ∉ q.excSet) {f f' : ℤ → ℕ} (hf : q.Codes f P)
    (hf' : q.Codes f' P) : f = f' := by
  have key : ∀ l, q.codeP f l = q.codeP f' l := by
    intro l
    obtain ⟨p, hp, hl⟩ := exists_interior_lift hP l
    rw [← q.tile_interior_excludes hl (codes_orbit hf l) hp (code_bounds hf.1 l).1,
      ← q.tile_interior_excludes hl (codes_orbit hf' l) hp (code_bounds hf'.1 l).1]
  funext l
  have h1 := codeR_succ (legal_le hf.1) l
  have h2 := codeR_succ (legal_le hf'.1) l
  have e1 : q.codeR f (l + 1) = q.codeR f' (l + 1) := congrArg Prod.fst (key (l + 1))
  have e2 : q.codeR f l = q.codeR f' l := congrArg Prod.fst (key l)
  rw [e1, e2, h2] at h1
  exact_mod_cast (add_right_cancel h1).symm

end CQuadData

/-- Paper: c:quadratic-finiteness (the coding rectangles, surjectivity, and uniqueness of the
coding off the exceptional set), both norms. -/
theorem cQuadTileCoding_holds : CQuadTileCodingStatement := by
  intro q
  refine ⟨fun f hf l => ?_, fun f P h l => CQuadData.codes_orbit h l, CQuadData.code_exists,
    fun P hP => ?_, q.frontier_tile, q.excSet_segments, q.excSet_volume⟩
  · have hle := CQuadData.legal_le hf
    obtain ⟨h1, h2, h3⟩ := CQuadData.code_bounds hf l
    exact ⟨CQuadData.codeR_summable hle l, CQuadData.codeY_summable hle l, h1, h2, h3,
      CQuadData.codeR_succ hle l, CQuadData.codeY_succ hle l⟩
  · obtain ⟨f, hf⟩ := CQuadData.code_exists (q := q) P
    exact ⟨f, hf, fun f' hf' => CQuadData.code_unique hP hf' hf⟩

end GelfondSarnak.PisotNumeration
