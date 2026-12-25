import GelfondSarnak.LocalLaws.BergmanTwoTrack

/-!
# The sequential readings are two-track readings

Paper, `cllt:bgtrans`: "Any finite-state test on the pair of padded halves may now be included
in the graph, by storing its states or transition maps, including the effects of deleting
initial zeros separately. This handles for instance a reading of the positive half followed by
the central digit and the negative half in reverse order, by storing a transition map on the
latter half."

A sequential reading of `w₊ · d₀ · reverse(w₋)` (`BgSequentialReading`) is a two-track reading
(`bg_seq_twoTrack`): the two-track automaton keeps, for each half, a flag for the suppressed high
zeros of that half and the transition map of the letters read so far (composed on the left or on
the right according to the direction); at the end the maps of the two halves and of the central
letter are composed. Hence `bgSequential_holds` and `bergmanOrbitB_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration

/-- The opposite direction. -/
def ttFlip : CReadDir → CReadDir
  | .highFirst => .lowFirst
  | .lowFirst => .highFirst

section Seq

variable {S : Type} (δ : Fin 3 × Bool → S → S) (s₀ : S) (dir : CReadDir) (o : S → ℂ)

/-- Letters of the positive half. -/
def ttPosδ : Bool → S → S := fun b => δ ((0 : Fin 3), b)

/-- Letters of the negative half. -/
def ttNegδ : Bool → S → S := fun b => δ ((2 : Fin 3), b)

/-- The two-track step: for each half a flag (high zeros of that half) and a transition map; the
positive half is composed in the reading direction, the negative half, which is read in reverse,
in the opposite one. -/
def ttSeqδ (c : Bool × Bool) (x : (Bool × (S → S)) × (Bool × (S → S))) :
    (Bool × (S → S)) × (Bool × (S → S)) :=
  (ttFlag (fun b => !b) (ttMap (ttPosδ δ) dir) x.1 c.1,
    ttFlag (fun b => !b) (ttMap (ttNegδ δ) (ttFlip dir)) x.2 c.2)

/-- The output: the maps of the halves and of the central letter, composed in the order of
`w₊ · d₀ · reverse(w₋)`. -/
def ttSeqOut (x : (Bool × (S → S)) × (Bool × (S → S))) (d0 : Bool) : ℂ :=
  match dir with
  | .highFirst => o ((x.2.2 ∘ δ ((1 : Fin 3), d0) ∘ x.1.2) s₀)
  | .lowFirst => o ((x.1.2 ∘ δ ((1 : Fin 3), d0) ∘ x.2.2) s₀)

theorem tt_seq_eq (v : ℕ) :
    ttSeqOut δ s₀ dir o (cxstmtRead (ttSeqδ δ dir) ((false, id), (false, id)) .highFirst
      (bgTwoTrackWord v)) (bgCentral v) = o (cxstmtRead δ s₀ dir (bgSeqWord v)) := by
  -- the suppressed common zero pairs do not change the start
  have hfix : ∀ e : Bool × Bool, ttZero e = true →
      ttSeqδ δ dir e ((false, id), (false, id)) = ((false, id), (false, id)) := by
    intro e he
    have he' : e = (false, false) := of_decide_eq_true he
    subst he'
    simp [ttSeqδ, ttFlag]
  have hread : cxstmtRead (ttSeqδ δ dir) ((false, id), (false, id)) .highFirst (bgTwoTrackWord v) =
      ((bgPWord v (2 * v + 8)).foldl (ttFlag (fun b => !b) (ttMap (ttPosδ δ) dir)) (false, id),
        (bgRWord v (2 * v + 8)).foldl (ttFlag (fun b => !b) (ttMap (ttNegδ δ) (ttFlip dir)))
          (false, id)) := by
    unfold bgTwoTrackWord
    simp only [cxstmtRead]
    rw [show (fun c : Bool × Bool => decide (c = (false, false))) = ttZero from rfl,
      tt_fold_dropWhile ttZero (fun s e => ttSeqδ δ dir e s) _ hfix]
    unfold bgPairWordH
    exact tt_fold_zip _ _ _ _ _ _ (by simp [bgPWord, bgRWord])
  rw [hread]
  have hP := tt_flag_drop (fun b => !b) (ttMap (ttPosδ δ) dir) (bgPWord v (2 * v + 8)) id
  have hN := tt_flag_drop (fun b => !b) (ttMap (ttNegδ δ) (ttFlip dir)) (bgRWord v (2 * v + 8)) id
  unfold ttSeqOut
  rw [hP, hN]
  change _ = o (cxstmtRead δ s₀ dir ((bgPosHalf v).map (fun b => ((0 : Fin 3), b)) ++
    [((1 : Fin 3), bgCentral v)] ++ (bgNegHalf v).reverse.map fun b => ((2 : Fin 3), b)))
  unfold bgPosHalf bgNegHalf
  set P := (bgPWord v (2 * v + 8)).dropWhile fun b => !b
  set N := (bgRWord v (2 * v + 8)).dropWhile fun b => !b
  cases dir with
  | highFirst =>
    simp only [cxstmtRead, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil,
      List.foldl_reverse]
    congr 1
    show (N.foldl (fun g e => g ∘ ttNegδ δ e) id) (δ ((1 : Fin 3), bgCentral v)
        ((P.foldl (fun g e => ttPosδ δ e ∘ g) id) s₀)) =
      id (N.foldr (ttNegδ δ) (δ ((1 : Fin 3), bgCentral v)
        (P.foldl (fun s e => ttPosδ δ e s) (id s₀))))
    rw [show P.foldl (fun s e => ttPosδ δ e s) (id s₀) =
      (P.foldl (fun g e => ttPosδ δ e ∘ g) id) s₀ from tt_read_high _ _ _ _]
    exact (tt_read_low (ttNegδ δ) N id _).symm
  | lowFirst =>
    simp only [cxstmtRead, List.foldr_append, List.foldr_map, List.foldr_cons, List.foldr_nil,
      List.foldr_reverse]
    congr 1
    show (P.foldl (fun g e => g ∘ ttPosδ δ e) id) (δ ((1 : Fin 3), bgCentral v)
        ((N.foldl (fun g e => ttNegδ δ e ∘ g) id) s₀)) =
      id (P.foldr (ttPosδ δ) (δ ((1 : Fin 3), bgCentral v)
        (N.foldl (fun s e => ttNegδ δ e s) (id s₀))))
    rw [show N.foldl (fun s e => ttNegδ δ e s) (id s₀) =
      (N.foldl (fun g e => ttNegδ δ e ∘ g) id) s₀ from tt_read_high _ _ _ _]
    exact (tt_read_low (ttPosδ δ) P id _).symm

end Seq

/-- Paper, `cllt:bgtrans` ("This handles for instance a reading of the positive half followed
by the central digit and the negative half in reverse order, by storing a transition map on the
latter half"): every sequential reading is a two-track reading. -/
theorem bg_seq_twoTrack {a : ℕ → ℂ} (ha : BgSequentialReading a) : BgTwoTrackReading a := by
  obtain ⟨S, hF, hD, δ, s₀, dir, o, z, ha⟩ := ha
  refine ⟨(Bool × (S → S)) × (Bool × (S → S)), inferInstance, inferInstance, ttSeqδ δ dir,
    fun _ => ((false, id), (false, id)), .highFirst, ttSeqOut δ s₀ dir o, z, ?_⟩
  rw [ha]
  congr 1
  funext v
  exact (tt_seq_eq δ s₀ dir o v).symm

/-- Paper: `cllt:bg`, last paragraph, for the sequential readings
`w₊ · d₀ · reverse(w₋)`. -/
theorem bgSequential_holds : BgSequentialStatement := fun a ha =>
  bgTwoTrack_holds a (bg_seq_twoTrack ha)

/-- Paper: `cllt:bg`, last paragraph: readings A and B and the sequential readings. -/
theorem bergmanOrbitB_holds : BergmanOrbitBStatement :=
  ⟨bergmanOrbit_holds, bgTwoTrack_holds, bgSequential_holds⟩

end GelfondSarnak.LocalLaws
