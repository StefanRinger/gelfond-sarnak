import GelfondSarnak.Automata.UniformPaths
import GelfondSarnak.Automata.FiniteDynamics
import Mathlib.Tactic.Ring

/-!
# Reachable residue products at arbitrary moduli

After a fixed zero suffix, residues lie in the stable image of multiplication by the base. Every
padded word acts bijectively on this stable image. Thus the actual reachable product is primitive at
every positive modulus, including moduli sharing prime factors with the base. This gives a
finite-state alternative to the argument with suffixes and the Chinese remainder theorem.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

section ResidueRead

variable {q R : ℕ}

/-- Read a most-significant-digit word in the residue ring. -/
def residueRead : List (Fin q) → ZMod R → ZMod R
  | [], t => t
  | d :: w, t => residueRead w ((q : ZMod R) * t + (d.val : ZMod R))

@[simp] theorem residueRead_nil (t : ZMod R) : residueRead (q := q) [] t = t := rfl

@[simp] theorem residueRead_cons (d : Fin q) (w : List (Fin q)) (t : ZMod R) :
    residueRead (d :: w) t = residueRead w ((q : ZMod R) * t + (d.val : ZMod R)) := rfl

theorem residueRead_append (u v : List (Fin q)) (t : ZMod R) :
    residueRead (u ++ v) t = residueRead v (residueRead u t) := by
  induction u generalizing t with
  | nil => rfl
  | cons d u ih => simpa only [List.cons_append, residueRead_cons] using ih _

/-- The linear part of residue reading is independent of every digit. -/
theorem residueRead_affine (w : List (Fin q)) (t : ZMod R) :
    residueRead w t = (q : ZMod R) ^ w.length * t + residueRead w 0 := by
  induction w generalizing t with
  | nil => simp
  | cons d w ih =>
    simp only [residueRead_cons, List.length_cons, mul_zero, zero_add]
    rw [ih, ih (d.val : ZMod R), pow_succ]
    ring

/-- Multiplication by the base iterates to multiplication by its power. -/
theorem iterate_base_mul (n : ℕ) (t : ZMod R) :
    ((fun x : ZMod R => (q : ZMod R) * x)^[n]) t = (q : ZMod R) ^ n * t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; exact (mul_assoc _ _ _).symm

theorem residueRead_zeroes (hq : 0 < q) (n : ℕ) (t : ZMod R) :
    residueRead (List.replicate n (⟨0, hq⟩ : Fin q)) t =
      ((fun x : ZMod R => (q : ZMod R) * x)^[n]) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, residueRead_cons, Nat.cast_zero, add_zero,
      Function.iterate_succ_apply, ih]

variable [NeZero R]

theorem stableBasePerm_pow_apply (n : ℕ)
    (t : stableImage (fun x : ZMod R => (q : ZMod R) * x)) :
    (((stablePerm (fun x : ZMod R => (q : ZMod R) * x)) ^ n) t : ZMod R) =
      (q : ZMod R) ^ n * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, stablePerm_apply_coe, ih, pow_succ']
    exact (mul_assoc _ _ _).symm

/-- Every residue word is injective on the stable image, even when the
base is not a unit in the full residue ring. -/
theorem residueRead_injectiveOn_stable (w : List (Fin q)) :
    Set.InjOn (residueRead (R := R) w)
      (↑(stableImage (fun x : ZMod R => (q : ZMod R) * x)) : Set (ZMod R)) := by
  intro s hs t ht heq
  rw [residueRead_affine w s, residueRead_affine w t] at heq
  have hlin : (q : ZMod R) ^ w.length * s = (q : ZMod R) ^ w.length * t :=
    add_right_cancel heq
  let p := stablePerm (fun x : ZMod R => (q : ZMod R) * x)
  have hp : (p ^ w.length) ⟨s, hs⟩ = (p ^ w.length) ⟨t, ht⟩ := by
    apply Subtype.ext
    simpa only [p, stableBasePerm_pow_apply] using hlin
  exact congrArg Subtype.val ((p ^ w.length).injective hp)

/-- A word followed by the number-of-residues zero suffix. -/
def padResidueWord (hq : 0 < q) (w : List (Fin q)) : List (Fin q) :=
  w ++ List.replicate (Fintype.card (ZMod R)) (⟨0, hq⟩ : Fin q)

theorem residueRead_pad_mem (hq : 0 < q) (w : List (Fin q)) (t : ZMod R) :
    residueRead (padResidueWord (R := R) hq w) t ∈
      stableImage (fun x : ZMod R => (q : ZMod R) * x) := by
  rw [padResidueWord, residueRead_append, residueRead_zeroes]
  exact iterate_mem_stableImage _ _

/-- Paper: b:aut-primitive-means. Every padded word is an affine
permutation of the stable residue image. -/
noncomputable def paddedResiduePerm (hq : 0 < q) (w : List (Fin q)) :
    Equiv.Perm (stableImage (fun x : ZMod R => (q : ZMod R) * x)) := by
  let f : stableImage (fun x : ZMod R => (q : ZMod R) * x) →
      stableImage (fun x : ZMod R => (q : ZMod R) * x) := fun t =>
    ⟨residueRead (padResidueWord (R := R) hq w) (t : ZMod R),
      residueRead_pad_mem (R := R) hq w (t : ZMod R)⟩
  have hf : Function.Injective f := by
    intro s t h
    exact Subtype.ext (residueRead_injectiveOn_stable (R := R) _ s.property t.property
      (congrArg Subtype.val h))
  exact Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

@[simp] theorem paddedResiduePerm_apply_coe (hq : 0 < q) (w : List (Fin q))
    (t : stableImage (fun x : ZMod R => (q : ZMod R) * x)) :
    ((paddedResiduePerm (R := R) hq w t) : ZMod R) =
      residueRead (padResidueWord (R := R) hq w) t := rfl

theorem paddedResiduePerm_pow_apply_coe (hq : 0 < q) (w : List (Fin q)) (n : ℕ)
    (t : stableImage (fun x : ZMod R => (q : ZMod R) * x)) :
    (((paddedResiduePerm (R := R) hq w) ^ n) t : ZMod R) =
      residueRead (repeatWord (padResidueWord (R := R) hq w) n) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, paddedResiduePerm_apply_coe, ih,
      repeatWord_succ, residueRead_append]

end ResidueRead

namespace Automaton

variable {q R : ℕ} {S : Type*} (M : Automaton q S)

theorem residueProduct_run_snd_read (w : List (Fin q)) (s : S × ZMod R) :
    ((M.residueProduct R).run w s).2 = residueRead w s.2 := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih =>
    rw [run_cons, ih]
    rfl

/-- Paper: b:aut-primitive-means. Every reachable pair has a return
word at an arbitrary positive modulus; the common-factor part is removed
by a fixed zero suffix before using the finite permutation order. -/
theorem residueProduct_exists_return_general [NeZero R]
    (hM : M.PrimitivePresentation) (s : S × ZMod R)
    (hs : (M.residueProduct R).Reachable s) :
    ∃ w : List (Fin q), (M.residueProduct R).run w s = (M.residueProduct R).initial := by
  classical
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := hM.connected s.1 M.initial
  have hq : 0 < q := by have := hM.base_ge_two; omega
  let z := padResidueWord (R := R) hq (u ++ v)
  let p := paddedResiduePerm (R := R) hq (u ++ v)
  have hp : 0 < orderOf p := orderOf_pos p
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hz : M.run z M.initial = M.initial := by
    dsimp [z, padResidueWord]
    rw [M.run_append, M.run_append]
    have hu' := congrArg Prod.fst hu
    rw [M.residueProduct_run_fst] at hu'
    change M.run u M.initial = s.1 at hu'
    rw [hu', hv]
    exact M.run_replicate_fixed _ (hM.zero_loop _ rfl) _
  have hzero : (0 : ZMod R) ∈ stableImage (fun x : ZMod R => (q : ZMod R) * x) :=
    mem_stableImage_of_fixed _ 0 (mul_zero _)
  have hfull : (M.residueProduct R).run (repeatWord z (n + 1))
      (M.residueProduct R).initial = (M.residueProduct R).initial := by
    apply Prod.ext
    · simpa only [M.residueProduct_run_fst, residueProduct_initial] using
        M.run_repeatWord_fixed hz (n + 1)
    · rw [M.residueProduct_run_snd_read]
      have h := paddedResiduePerm_pow_apply_coe (R := R) hq (u ++ v) (orderOf p) ⟨0, hzero⟩
      rw [show (paddedResiduePerm hq (u ++ v)) ^ orderOf p = 1 from pow_orderOf_eq_one p] at h
      simpa only [hn, Nat.succ_eq_add_one, Equiv.Perm.one_apply, z,
        residueProduct_initial] using h.symm
  refine ⟨v ++ List.replicate (Fintype.card (ZMod R)) (⟨0, hq⟩ : Fin q) ++
    repeatWord z n, ?_⟩
  rw [← hu, ← (M.residueProduct R).run_append]
  have hw : u ++ (v ++ List.replicate (Fintype.card (ZMod R)) (⟨0, hq⟩ : Fin q) ++
      repeatWord z n) = repeatWord z (n + 1) := by
    rw [repeatWord_succ_left]
    simp only [z, padResidueWord, List.append_assoc]
  rw [hw]
  exact hfull

/-- Paper: b:aut-primitive-means. The reachable product is strongly
connected at every positive modulus. -/
theorem residueProduct_reachablePart_connected_general [NeZero R]
    (hM : M.PrimitivePresentation) : (M.residueProduct R).reachablePart.StronglyConnected := by
  intro s t
  obtain ⟨u, hu⟩ := M.residueProduct_exists_return_general (R := R) hM s.val s.property
  obtain ⟨v, hv⟩ := t.property
  refine ⟨u ++ v, Subtype.ext ?_⟩
  rw [(M.residueProduct R).reachablePart_run_val, (M.residueProduct R).run_append, hu, hv]

/-- Paper: b:aut-primitive-means. Every reachable residue product of
a primitive presentation is primitive, including the noncoprime moduli. -/
theorem residueProduct_reachablePart_primitive_general [NeZero R]
    (hM : M.PrimitivePresentation) :
    (M.residueProduct R).reachablePart.PrimitivePresentation :=
  ⟨hM.base_ge_two, M.residueProduct_reachablePart_zero_loop hM,
    M.residueProduct_reachablePart_connected_general hM⟩

end Automaton
end GelfondSarnak.Automata
