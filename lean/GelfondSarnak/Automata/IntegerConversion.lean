import GelfondSarnak.Automata.FixedNaturalOutputs

/-!
# Small representatives (`b:integer-conversion`)

Paper, Appendix B, Lemma `b:integer-conversion` ("Small representatives"): "For every
automatic sequence `a` and every `H ≥ 1`, every length-`H` factor in its orbit closure already
occurs at a position `b ≤ C_a H`."

The lemma is used by `d:integral-pair`. We prove the statement for the factors of the
sequence itself (`small_representatives`); the passage from the orbit closure to the
sequence ("every finite factor in a closure occurs in the generating sequence by
discreteness") is done where the closure is defined (`Morphic/IntegralMachine.lean`). The
clause on tuples of sequences in multiplicatively dependent bases is not used in
`d:integral-pair` and not treated here.

Proof as in the paper, for the least-significant-digit-first automata of `Automata/`:
the block `[h q^W, (h+1) q^W)` of the output is determined by the transition map
`φ_h = run(lsdDigits h)` and `W` (`output_block`); a factor of length `H ≤ q^W` lies above
two adjacent blocks; the pairs `(φ_h, φ_{h+1})` take finitely many values, each with a first
occurrence below a fixed `N₀`; substituting it gives the same factor at a position below
`(N₀ + 1) q^W ≤ (N₀ + 1) q H`. Padding invariance is used in the form of the paper (at the
initial state, for appended high zeros).
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

namespace Automaton

variable {q : ℕ} {S A : Type*} (M : Automaton q S)

/-- Padding invariance at the initial state extends to any number of high zeros. -/
theorem output_run_append_replicate (hq : 2 ≤ q) (o : S → A)
    (hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial)) (w : List (Fin q)) (k : ℕ) :
    o (M.run (w ++ List.replicate k ⟨0, by omega⟩) M.initial) = o (M.run w M.initial) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc, hpad, ih]

/-- Every input word, with any high zeros, reads the output of its numerical value. -/
theorem output_eq_lsdOutput_value (hq : 2 ≤ q) (o : S → A)
    (hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial)) (w : List (Fin q)) :
    o (M.run w M.initial) = M.lsdOutput hq o (lsdWordValue w) := by
  have hlt : lsdWordValue w < q ^ w.length := lsdWordValue_lt hq w
  have h1 : fixedLSDWord (q := q) (by omega) w.length (lsdWordValue w) = w :=
    fixedLSDWord_eq_of_exact_value hq w.length (lsdWordValue w) w rfl rfl
  calc o (M.run w M.initial)
      = o (M.run (fixedLSDWord (q := q) (by omega) w.length (lsdWordValue w)) M.initial) := by
        rw [h1]
    _ = M.lsdOutput hq o (lsdWordValue w) := by
        rw [fixedLSDWord_eq_lsdDigits_append_zeroes hq _ _ hlt,
          M.output_run_append_replicate hq o hpad]
        rfl

/-- The transition map of the digits of `h`. -/
def blockMap (hq : 2 ≤ q) (h : ℕ) : S → S := M.run (lsdDigits hq h)

/-- The output on the block `[h q^W, (h+1) q^W)` through the transition map of `h`. -/
theorem output_block (hq : 2 ≤ q) (o : S → A)
    (hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial)) (W h t : ℕ) (ht : t < q ^ W) :
    M.lsdOutput hq o (h * q ^ W + t) =
      o (M.blockMap hq h (M.run (fixedLSDWord (q := q) (by omega) W t) M.initial)) := by
  have hval : lsdWordValue (fixedLSDWord (q := q) (by omega) W t ++ lsdDigits hq h) =
      h * q ^ W + t := by
    rw [lsdWordValue_append, fixedLSDWord_value_of_lt _ _ _ ht, fixedLSDWord_length]
    have : lsdWordValue (lsdDigits hq h) = h := lsdDigits_value hq h
    rw [this]
    ring
  rw [← hval, ← M.output_eq_lsdOutput_value hq o hpad, M.run_append]
  rfl

/-- Finitely many values of a sequence are all attained below a fixed bound. -/
theorem exists_bound_of_finite {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ N₀ : ℕ, ∀ h, ∃ h' < N₀, f h' = f h := by
  classical
  have hfin : (Set.range f).Finite := Set.toFinite _
  choose g hg using fun p : Set.range f => p.2
  set gg : β → ℕ := fun p => if hp : p ∈ Set.range f then g ⟨p, hp⟩ else 0 with hgg
  set T := hfin.toFinset
  refine ⟨T.sup gg + 1, fun h => ⟨gg (f h), ?_, ?_⟩⟩
  · have hmem : f h ∈ T := hfin.mem_toFinset.mpr ⟨h, rfl⟩
    have := Finset.le_sup (f := gg) hmem
    omega
  · have hp : f h ∈ Set.range f := ⟨h, rfl⟩
    rw [hgg]
    simp only [dif_pos hp]
    exact hg ⟨f h, hp⟩

/-- Paper, Lemma b:integer-conversion ("Small representatives"), for the factors of the
sequence: every length-`H` factor of an automatic sequence occurs at a position
`b ≤ C H`. -/
theorem small_representatives (hq : 2 ≤ q) [Finite S] (o : S → A)
    (hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial)) :
    ∃ C : ℕ, ∀ H n : ℕ, 1 ≤ H → ∃ b : ℕ, b ≤ C * H ∧
      ∀ i < H, M.lsdOutput hq o (b + i) = M.lsdOutput hq o (n + i) := by
  obtain ⟨N₀, hN₀⟩ := exists_bound_of_finite fun h => (M.blockMap hq h, M.blockMap hq (h + 1))
  refine ⟨(N₀ + 1) * q, fun H n hH => ?_⟩
  -- the minimal power covering `H`
  have hex : ∃ W, H ≤ q ^ W := ⟨H, (Nat.lt_pow_self (by omega)).le⟩
  classical
  set W := Nat.find hex with hWdef
  have hW : H ≤ q ^ W := Nat.find_spec hex
  have hWle : q ^ W ≤ q * H := by
    rcases Nat.eq_zero_or_pos W with h0 | hpos
    · rw [h0, pow_zero]; nlinarith
    · obtain ⟨W', hW'⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
      have hmin : ¬ H ≤ q ^ W' := Nat.find_min hex (by omega)
      rw [hW', pow_succ]
      push Not at hmin
      nlinarith
  set Q := q ^ W with hQ
  have hQpos : 0 < Q := pow_pos (by omega) W
  set h := n / Q
  set r := n % Q
  have hr : r < Q := Nat.mod_lt _ hQpos
  have hn : n = h * Q + r := by rw [mul_comm]; exact (Nat.div_add_mod n Q).symm
  obtain ⟨h', hh', hpair⟩ := hN₀ h
  have hpair1 : M.blockMap hq h' = M.blockMap hq h := congrArg Prod.fst hpair
  have hpair2 : M.blockMap hq (h' + 1) = M.blockMap hq (h + 1) := congrArg Prod.snd hpair
  refine ⟨h' * Q + r, ?_, fun i hi => ?_⟩
  · calc h' * Q + r ≤ h' * Q + Q := by omega
      _ = (h' + 1) * Q := by ring
      _ ≤ N₀ * Q := Nat.mul_le_mul_right _ (by omega)
      _ ≤ N₀ * (q * H) := Nat.mul_le_mul_left _ hWle
      _ ≤ (N₀ + 1) * q * H := by nlinarith
  · rw [hn]
    rcases Nat.lt_or_ge (r + i) Q with hlt | hge
    · rw [show h' * Q + r + i = h' * Q + (r + i) by ring,
        show h * Q + r + i = h * Q + (r + i) by ring,
        M.output_block hq o hpad W h' (r + i) hlt, M.output_block hq o hpad W h (r + i) hlt,
        hpair1]
    · have hlt : r + i - Q < Q := by omega
      rw [show h' * Q + r + i = (h' + 1) * Q + (r + i - Q) by
          rw [add_mul, one_mul]; omega,
        show h * Q + r + i = (h + 1) * Q + (r + i - Q) by
          rw [add_mul, one_mul]; omega,
        M.output_block hq o hpad W (h' + 1) (r + i - Q) hlt,
        M.output_block hq o hpad W (h + 1) (r + i - Q) hlt, hpair2]

end Automaton

end

end GelfondSarnak.Automata
