import GelfondSarnak.PisotNumeration.CQuadTileUnique

/-!
# Lemma `c:quadratic-finiteness`: the stable projections

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness`, both norms: "Its stable projections
are the displayed intervals, with finitely many endpoints after any fixed refinement." Proof:
"their interiors are attained by surjectivity, and then one takes closures."

* `legal_isCompact`, `codeP_continuousOn`: the legal language is compact and the coding map is
  continuous on it ("Compactness of the closed legal language");
* `code_image_free`, `code_image_restricted`: the points with free and with restricted cut are
  dense in the two rectangles;
* `legal_glue`: a legal upper part can be put on a legal lower part unless a restricted upper part
  meets a lower part that does not allow it;
* `cQuadTileProjection_holds`: `CQuadTileProjectionStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

namespace CQuadData

variable (q : CQuadData)

/-! ### Compactness -/

theorem isClosed_digits (P : ℕ → ℕ → Prop) (l l' : ℤ) :
    IsClosed {f : ℤ → ℕ | P (f l) (f l')} := by
  have hc : Continuous fun f : ℤ → ℕ => (f l, f l') :=
    (continuous_apply l).prodMk (continuous_apply l')
  exact (isClosed_discrete {x : ℕ × ℕ | P x.1 x.2}).preimage hc

theorem isOpen_digit (P : ℕ → Prop) (l : ℤ) : IsOpen {f : ℤ → ℕ | P (f l)} :=
  (isOpen_discrete {x : ℕ | P x}).preimage (continuous_apply l)

theorem legal_pos_iff {q : CQuadData} (hσ : q.σ = 1) {f : ℤ → ℕ} :
    q.Legal f ↔ cqLegal q.digA f := by
  have hn : ¬ q.σ = -1 := by rw [hσ]; decide
  exact ⟨fun h => (h.resolve_left fun h => hn h.1).2, fun h => Or.inr ⟨hσ, h⟩⟩

theorem legal_neg_iff {q : CQuadData} (hσ : q.σ = -1) {f : ℤ → ℕ} :
    q.Legal f ↔ (∀ l, f l ≤ q.digA) ∧ ∀ l, f l = q.digA → f (l - 1) = 0 := by
  have hn : ¬ q.σ = 1 := by rw [hσ]; decide
  exact ⟨fun h => (h.resolve_right fun h => hn h.1).2, fun h => Or.inl ⟨hσ, h⟩⟩

/-- The legality rule is a closed condition. -/
theorem legal_isClosed : IsClosed {f : ℤ → ℕ | q.Legal f} := by
  have hA : IsClosed {f : ℤ → ℕ | ∀ l, f l ≤ q.digA} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_digits (fun a _ => a ≤ q.digA) l l
  rcases q.hσ with hσ | hσ
  · have e : {f : ℤ → ℕ | q.Legal f} = {f | ∀ l, f l ≤ q.digA} ∩ ⋂ (p : ℤ) (j : ℕ),
        {f | f p = q.digA ∧ (∀ i ∈ Finset.range j, f (p + 1 + i) = q.digA - 1) ∧
          f (p + 1 + j) = q.digA}ᶜ := by
      ext f
      refine (legal_pos_iff hσ).trans (and_congr_right fun _ => ?_)
      rw [Set.mem_iInter₂]
      exact ⟨fun h p j ⟨h1, h2, h3⟩ => h p h1 ⟨j, fun i hi => h2 i (Finset.mem_range.2 hi), h3⟩,
        fun h p h1 ⟨j, h2, h3⟩ => h p j ⟨h1, fun i hi => h2 i (Finset.mem_range.1 hi), h3⟩⟩
    rw [e]
    refine hA.inter (isClosed_iInter fun p => isClosed_iInter fun j => ?_)
    rw [isClosed_compl_iff]
    refine (isOpen_digit (fun a => a = q.digA) p).inter (IsOpen.inter ?_
      (isOpen_digit (fun a => a = q.digA) (p + 1 + j)))
    have : {f : ℤ → ℕ | ∀ i ∈ Finset.range j, f (p + 1 + i) = q.digA - 1} =
        ⋂ i ∈ Finset.range j, {f | f (p + 1 + i) = q.digA - 1} := by
      ext f; simp
    change IsOpen {f : ℤ → ℕ | ∀ i ∈ Finset.range j, f (p + 1 + i) = q.digA - 1}
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_digit (fun a => a = q.digA - 1) _
  · have e : {f : ℤ → ℕ | q.Legal f} = {f | ∀ l, f l ≤ q.digA} ∩ ⋂ l : ℤ,
        {f | f l = q.digA → f (l - 1) = 0} := by
      ext f
      refine (legal_neg_iff hσ).trans (and_congr_right fun _ => ?_)
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [e]
    exact hA.inter (isClosed_iInter fun l =>
      isClosed_digits (fun a b => a = q.digA → b = 0) l (l - 1))

/-- Paper: c:quadratic-finiteness ("Compactness of the closed legal language"). -/
theorem legal_isCompact : IsCompact {f : ℤ → ℕ | q.Legal f} := by
  refine (isCompact_univ_pi (fun _ : ℤ => (Set.finite_Iic q.digA).isCompact)).of_isClosed_subset
    q.legal_isClosed ?_
  intro f hf l _
  exact legal_le hf l

variable {q}

theorem codeR_continuousOn (l : ℤ) : ContinuousOn (fun f => q.codeR f l) {f | q.Legal f} := by
  refine continuousOn_tsum (fun k => ?_) (codeR_majorant (q := q)) fun k f hf =>
    codeR_bound (legal_le hf) l k
  exact ((continuous_of_discreteTopology (f := fun a : ℕ => (a : ℝ))).comp
    (continuous_apply (l - 1 - (k : ℤ)))).continuousOn.mul continuousOn_const

theorem codeY_continuousOn (l : ℤ) : ContinuousOn (fun f => q.codeY f l) {f | q.Legal f} := by
  refine continuousOn_tsum (fun k => ?_) (codeY_majorant (q := q)) fun k f hf =>
    codeY_bound (legal_le hf) l k
  exact ((continuous_of_discreteTopology (f := fun a : ℕ => (a : ℝ))).comp
    (continuous_apply (l + (k : ℤ)))).continuousOn.mul continuousOn_const

theorem codeP_continuousOn (l : ℤ) : ContinuousOn (fun f => q.codeP f l) {f | q.Legal f} :=
  (codeR_continuousOn l).prodMk (codeY_continuousOn l)

/-! ### The points of the legal words -/

/-- Points of the interior of `T` are points of legal words. -/
theorem exists_code_point {p : ℝ × ℝ} (hp : p ∈ interior q.Tile) :
    ∃ f, q.Legal f ∧ q.codeP f 0 = p := by
  obtain ⟨f, hf⟩ := code_exists (q := q) (-p.1, p.2)
  exact ⟨f, hf.1, codes_interior hp hf⟩

/-- Above the height `β − 1` the cut is restricted. -/
theorem restricted_of_lt {f : ℤ → ℕ} (hf : q.Legal f) {l : ℤ} (h : q.β - 1 < q.codeY f l) :
    q.Restricted f l := by
  by_contra hR
  have : q.codeY f l ≤ q.β - 1 := ((code_bounds hf l).2.2 hR).2.2
  linarith

/-- Below the height `β − 1` the cut is free. -/
theorem free_of_lt {f : ℤ → ℕ} (hf : q.Legal f) {l : ℤ} (h : q.codeY f l < q.β - 1) :
    ¬ q.Restricted f l := by
  intro hR
  have := codeY_restricted hf hR
  linarith

variable (q)

theorem code_image : {p | ∃ f, q.Legal f ∧ q.codeP f 0 = p} = q.Tile := by
  have hc : IsClosed ((fun f => q.codeP f 0) '' {f | q.Legal f}) :=
    (q.legal_isCompact.image_of_continuousOn (codeP_continuousOn 0)).isClosed
  have e : {p | ∃ f, q.Legal f ∧ q.codeP f 0 = p} = (fun f => q.codeP f 0) '' {f | q.Legal f} := rfl
  refine Set.Subset.antisymm ?_ ?_
  · rintro p ⟨f, hf, rfl⟩; exact (code_bounds hf 0).1
  · rw [e, ← q.tile_mem_closure]
    exact closure_minimal (fun p hp => exists_code_point hp) hc

/-- The points `(r_0, y_0)` of the legal words with a free cut at `0`. -/
theorem wide_open_free : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo q.lowY (q.β - 1) ⊆
    {p | ∃ f, q.Legal f ∧ ¬ q.Restricted f 0 ∧ q.codeP f 0 = p} := by
  intro p hp
  obtain ⟨f, hf, rfl⟩ := exists_code_point (q.wide_open_subset hp)
  exact ⟨f, hf, free_of_lt hf hp.2.2, rfl⟩

/-- The points `(r_0, y_0)` of the legal words with a restricted cut at `0`. -/
theorem narrow_open_restricted : Set.Ioo (0 : ℝ) q.capC ×ˢ Set.Ioo (q.β - 1) q.β ⊆
    {p | ∃ f, q.Legal f ∧ q.Restricted f 0 ∧ q.codeP f 0 = p} := by
  intro p hp
  obtain ⟨f, hf, rfl⟩ := exists_code_point (q.narrow_open_subset hp)
  exact ⟨f, hf, restricted_of_lt hf hp.2.1, rfl⟩

theorem code_image_free :
    closure {p | ∃ f, q.Legal f ∧ ¬ q.Restricted f 0 ∧ q.codeP f 0 = p} = q.wideRect := by
  refine Set.Subset.antisymm (closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)) ?_
  · rintro p ⟨f, hf, hR, rfl⟩; exact (code_bounds hf 0).2.2 hR
  · rw [← q.wideRect_closure]; exact closure_mono q.wide_open_free

theorem code_image_restricted :
    closure {p | ∃ f, q.Legal f ∧ q.Restricted f 0 ∧ q.codeP f 0 = p} = q.narrowRect := by
  refine Set.Subset.antisymm (closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)) ?_
  · rintro p ⟨f, hf, hR, rfl⟩; exact (code_bounds hf 0).2.1 hR
  · rw [← q.narrowRect_closure]; exact closure_mono q.narrow_open_restricted

/-- Paper: c:quadratic-finiteness ("The stable intervals are exactly the stated projections: their
interiors are attained by surjectivity, and then one takes closures"; "The two cap lengths are
`1, c`"). -/
theorem code_projections :
    closure {y | ∃ f, q.Legal f ∧ ¬ q.Restricted f 0 ∧ q.codeY f 0 = y} =
        Set.Icc q.lowY (q.β - 1) ∧
      closure {y | ∃ f, q.Legal f ∧ q.Restricted f 0 ∧ q.codeY f 0 = y} =
        Set.Icc (q.β - 1) q.β ∧
      closure {r | ∃ f, q.Legal f ∧ ¬ q.Restricted f 0 ∧ q.codeR f 0 = r} = Set.Icc 0 1 ∧
      closure {r | ∃ f, q.Legal f ∧ q.Restricted f 0 ∧ q.codeR f 0 = r} = Set.Icc 0 q.capC := by
  obtain ⟨fA, fc0, fc1, -⟩ := q.tile_facts
  have hlt := q.tile_lowY_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
    · rintro y ⟨f, hf, hR, rfl⟩; exact ((code_bounds hf 0).2.2 hR).2
    · rw [← closure_Ioo hlt.ne]
      refine closure_mono fun y hy => ?_
      obtain ⟨f, hf, hR, h⟩ := q.wide_open_free (show ((1 / 2 : ℝ), y) ∈ _ from
        ⟨⟨by norm_num, by norm_num⟩, hy⟩)
      exact ⟨f, hf, hR, congrArg Prod.snd h⟩
  · refine Set.Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
    · rintro y ⟨f, hf, hR, rfl⟩; exact ((code_bounds hf 0).2.1 hR).2
    · rw [← closure_Ioo (by linarith : q.β - 1 ≠ q.β)]
      refine closure_mono fun y hy => ?_
      obtain ⟨f, hf, hR, h⟩ := q.narrow_open_restricted (show (q.capC / 2, y) ∈ _ from
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, hy⟩)
      exact ⟨f, hf, hR, congrArg Prod.snd h⟩
  · refine Set.Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
    · rintro r ⟨f, hf, hR, rfl⟩; exact ((code_bounds hf 0).2.2 hR).1
    · rw [← closure_Ioo (zero_ne_one' ℝ)]
      refine closure_mono fun r hr => ?_
      obtain ⟨f, hf, hR, h⟩ := q.wide_open_free (show (r, (q.lowY + (q.β - 1)) / 2) ∈ _ from
        ⟨hr, by simp only; linarith, by simp only; linarith⟩)
      exact ⟨f, hf, hR, congrArg Prod.fst h⟩
  · refine Set.Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
    · rintro r ⟨f, hf, hR, rfl⟩; exact ((code_bounds hf 0).2.1 hR).1
    · rw [← closure_Ioo fc0.ne]
      refine closure_mono fun r hr => ?_
      obtain ⟨f, hf, hR, h⟩ := q.narrow_open_restricted (show (r, q.β - 1 / 2) ∈ _ from
        ⟨hr, by simp only; linarith, by simp only; linarith⟩)
      exact ⟨f, hf, hR, congrArg Prod.fst h⟩

/-! ### Gluing and the projections of digit cells -/

/-- The word with the digits of `f` below the place `n` and the digits of `g`, moved up by `n`, from
there on. -/
def glue (n : ℕ) (f g : ℤ → ℕ) (l : ℤ) : ℕ := if l < n then f l else g (l - n)

variable {q}

theorem glue_low {n : ℕ} {f g : ℤ → ℕ} {l : ℤ} (h : l < n) : glue n f g l = f l := by
  simp [glue, h]

theorem glue_high {n : ℕ} {f g : ℤ → ℕ} {l : ℤ} (h : (n : ℤ) ≤ l) :
    glue n f g l = g (l - n) := by
  simp [glue, not_lt.2 h]

/-- Two legal words can be glued if a restricted upper part meets only a lower part that allows
it. -/
theorem legal_glue {n : ℕ} {f g : ℤ → ℕ} (hf : q.Legal f) (hg : q.Legal g)
    (h : q.Restricted g 0 → q.Restricted f n) : q.Legal (glue n f g) := by
  have hle : ∀ l, glue n f g l ≤ q.digA := by
    intro l
    rcases lt_or_ge l (n : ℤ) with hl | hl
    · rw [glue_low hl]; exact legal_le hf l
    · rw [glue_high hl]; exact legal_le hg _
  rcases q.hσ with hσ | hσ
  · have hf2 := ((legal_pos_iff hσ).1 hf).2
    have hg2 := ((legal_pos_iff hσ).1 hg).2
    refine Or.inr ⟨hσ, hle, ?_⟩
    rintro p hp ⟨j, hj1, hj2⟩
    rcases lt_or_ge p (n : ℤ) with hpn | hpn
    · rw [glue_low hpn] at hp
      rcases lt_or_ge (p + 1 + j) (n : ℤ) with hjn | hjn
      · refine hf2 p hp ⟨j, fun i hi => ?_, ?_⟩
        · have := hj1 i hi; rwa [glue_low (by omega)] at this
        · rwa [glue_low hjn] at hj2
      · -- the factor crosses the place `n`
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n - (p + 1) := ⟨(n - (p + 1)).toNat, by omega⟩
        have hgR : q.Restricted g 0 := by
          refine (restricted_pos hσ).2 ⟨j - m, fun i hi => ?_, ?_⟩
          · have := hj1 (m + i) (by omega)
            rw [glue_high (by push_cast; omega)] at this
            rwa [show p + 1 + ((m + i : ℕ) : ℤ) - n = 0 + i by push_cast; omega] at this
          · rw [glue_high hjn] at hj2
            rwa [show p + 1 + (j : ℤ) - n = 0 + ((j - m : ℕ) : ℤ) by
              rw [Nat.cast_sub (by omega)]; omega] at hj2
        obtain ⟨j', hj1', hj2'⟩ := (restricted_pos hσ).1 (h hgR)
        refine hf2 p hp ⟨m + j', fun i hi => ?_, ?_⟩
        · rcases lt_or_ge i m with him | him
          · have := hj1 i (by omega); rwa [glue_low (by omega)] at this
          · have := hj1' (i - m) (by omega)
            rwa [show (n : ℤ) + ((i - m : ℕ) : ℤ) = p + 1 + i by
              rw [Nat.cast_sub him]; omega] at this
        · rwa [show (n : ℤ) + (j' : ℤ) = p + 1 + ((m + j' : ℕ) : ℤ) by push_cast; omega] at hj2'
    · rw [glue_high hpn] at hp
      refine hg2 (p - n) hp ⟨j, fun i hi => ?_, ?_⟩
      · have := hj1 i hi
        rw [glue_high (by omega)] at this
        rwa [show p + 1 + (i : ℤ) - n = p - n + 1 + i by ring] at this
      · rw [glue_high (by omega)] at hj2
        rwa [show p + 1 + (j : ℤ) - n = p - n + 1 + j by ring] at hj2
  · have hf2 := ((legal_neg_iff hσ).1 hf).2
    have hg2 := ((legal_neg_iff hσ).1 hg).2
    refine Or.inl ⟨hσ, hle, fun l hl => ?_⟩
    rcases lt_trichotomy l (n : ℤ) with hln | hln | hln
    · rw [glue_low hln] at hl
      rw [glue_low (by omega)]; exact hf2 l hl
    · rw [glue_high hln.ge, hln, sub_self] at hl
      have := (restricted_neg hσ).1 (h ((restricted_neg hσ).2 hl))
      rw [glue_low (by omega), hln]; exact hf2 _ this
    · rw [glue_high hln.le] at hl
      rw [glue_high (by omega), show l - 1 - n = l - n - 1 by ring]; exact hg2 _ hl

theorem codeY_glue (n : ℕ) (f g : ℤ → ℕ) : q.codeY (glue n f g) n = q.codeY g 0 := by
  unfold codeY
  refine tsum_congr fun k => ?_
  rw [glue_high (by omega), show (n : ℤ) + k - n = 0 + k by ring]

/-- `y_0 = ∑_{i<n} f_iγ^i + γ^ny_n`. -/
theorem codeY_window {f : ℤ → ℕ} (hf : q.Legal f) (n : ℕ) :
    q.codeY f 0 = ∑ i ∈ range n, (f i : ℝ) * q.γ ^ i + q.γ ^ n * q.codeY f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, codeY_succ (legal_le hf) n, pow_succ]
    push_cast; ring

/-- Paper: c:quadratic-finiteness ("with finitely many endpoints after any fixed refinement"). The
stable projection of a nonempty digit cell is one compact interval. -/
theorem digitCell_projection {n : ℕ} {w : ℤ → ℕ} (hne : (q.digitCell n w).Nonempty) :
    ∃ top : ℝ, (top = q.β - 1 ∨ top = q.β) ∧
      Prod.snd '' q.digitCell n w =
        (fun u : ℝ => ∑ i ∈ range n, (w i : ℝ) * q.γ ^ i + q.γ ^ n * u) '' Set.Icc q.lowY top := by
  have hlt := q.tile_lowY_lt
  -- the words of the cell, and their stable coordinates at the upper end of the window
  set F : Set (ℤ → ℕ) := {f | q.Legal f} ∩ {f | ∀ l : ℤ, -(n : ℤ) ≤ l → l < n → f l = w l} with hF
  set Q : Set ℝ := (fun f => q.codeY f n) '' F with hQ
  have hFc : IsCompact F := by
    refine q.legal_isCompact.inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_digits (fun a _ => a = w l) l l
  have hQc : IsClosed Q :=
    (hFc.image_of_continuousOn ((codeY_continuousOn (n : ℤ)).mono Set.inter_subset_left)).isClosed
  have himg : Prod.snd '' q.digitCell n w =
      (fun u : ℝ => ∑ i ∈ range n, (w i : ℝ) * q.γ ^ i + q.γ ^ n * u) '' Q := by
    have hval : ∀ f ∈ F, q.codeY f 0 =
        ∑ i ∈ range n, (w i : ℝ) * q.γ ^ i + q.γ ^ n * q.codeY f n := by
      intro f hf
      rw [codeY_window hf.1 n]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [hf.2 i (by omega) (by exact_mod_cast mem_range.1 hi)]
    ext y
    constructor
    · rintro ⟨p, ⟨f, hf, hfw, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, ⟨hf, hfw⟩, rfl⟩, (hval f ⟨hf, hfw⟩).symm⟩
    · rintro ⟨u, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, hf.1, hf.2, rfl⟩, hval f hf⟩
  -- gluing an upper part on a word of the cell
  have hglue : ∀ f ∈ F, ∀ g, q.Legal g → (q.Restricted g 0 → q.Restricted f n) →
      q.codeY g 0 ∈ Q := by
    intro f hf g hg h
    refine ⟨glue n f g, ⟨legal_glue hf.1 hg h, fun l h1 h2 => ?_⟩, codeY_glue n f g⟩
    rw [glue_low h2]; exact hf.2 l h1 h2
  obtain ⟨p, f₀, hf₀, hf₀w, -⟩ := hne
  have hlow : Set.Icc q.lowY (q.β - 1) ⊆ Q := by
    rw [← q.code_projections.1]
    refine closure_minimal ?_ hQc
    rintro y ⟨g, hg, hR, rfl⟩
    exact hglue f₀ ⟨hf₀, hf₀w⟩ g hg fun h => absurd h hR
  by_cases hex : ∃ f ∈ F, q.Restricted f n
  · obtain ⟨f₁, hf₁, hR₁⟩ := hex
    have hhigh : Set.Icc (q.β - 1) q.β ⊆ Q := by
      rw [← q.code_projections.2.1]
      refine closure_minimal ?_ hQc
      rintro y ⟨g, hg, -, rfl⟩
      exact hglue f₁ hf₁ g hg fun _ => hR₁
    refine ⟨q.β, Or.inr rfl, ?_⟩
    rw [himg]
    congr 1
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨f, hf, rfl⟩
      have := codeY_bounds hf.1 (n : ℤ)
      exact ⟨this.1, this.2.trans (topAt_bounds f _).2⟩
    · rw [← Set.Icc_union_Icc_eq_Icc hlt.le (by linarith : q.β - 1 ≤ q.β)]
      exact Set.union_subset hlow hhigh
  · refine ⟨q.β - 1, Or.inl rfl, ?_⟩
    rw [himg]
    congr 1
    refine Set.Subset.antisymm ?_ hlow
    rintro y ⟨f, hf, rfl⟩
    exact ((code_bounds hf.1 (n : ℤ)).2.2 fun hR => hex ⟨f, hf, hR⟩).2

end CQuadData

/-- Paper: c:quadratic-finiteness ("Its stable projections are the displayed intervals, with
finitely many endpoints after any fixed refinement"), both norms. -/
theorem cQuadTileProjection_holds : CQuadTileProjectionStatement := fun q =>
  ⟨⟨q.code_image, q.code_image_free, q.code_image_restricted⟩, q.code_projections,
    fun _ _ hne => CQuadData.digitCell_projection hne⟩

end GelfondSarnak.PisotNumeration
