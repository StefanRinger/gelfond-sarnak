import GelfondSarnak.AutomaticOrbits.OrbitBase

/-!
# Lemma `b:integer-conversion` for tuples in dependent bases

Paper, Lemma `b:integer-conversion` ("Small representatives"): "The same holds for a tuple of
sequences in multiplicatively dependent integer bases." Proof: pairwise dependent bases form one
class of `orbitClassDecompStrong_holds`; the tuple is then the vector output of one LSD
automaton, and `Automata.small_representatives` applies to it. A point of the tuple orbit
closure agrees on every finite prefix with a shift of the tuple (`tuple_prefix`).

* `integerConversion_holds : IntegerConversionStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration

namespace OrbitIntConv

/-- A point of the orbit closure of a finitely valued sequence agrees on every prefix with a
shift of the sequence (as `PisotNumeration.cfOrb_prefix`, for values in a `T1` space). -/
theorem tuple_prefix {Y : Type*} [TopologicalSpace Y] [T1Space Y] {τ : ℕ → Y}
    (hτ : (Set.range τ).Finite) {x : ℕ → Y}
    (hx : x ∈ closure (Set.range fun b : ℕ => fun i : ℕ => τ (b + i))) (N : ℕ) :
    ∃ b : ℕ, ∀ i < N, x i = τ (b + i) := by
  let f : (ℕ → Y) → (Fin N → Y) := fun y i => y i
  have hf : Continuous f := continuous_pi fun i => continuous_apply (i : ℕ)
  have himg : f '' Set.range (fun b : ℕ => fun i : ℕ => τ (b + i)) ⊆
      Set.pi Set.univ fun _ => Set.range τ := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩ i _
    exact ⟨b + i, rfl⟩
  have hfin : (f '' Set.range (fun b : ℕ => fun i : ℕ => τ (b + i))).Finite :=
    (Set.Finite.pi (t := fun _ : Fin N => Set.range τ) fun _ => hτ).subset himg
  have hx' : f x ∈ f '' Set.range (fun b : ℕ => fun i : ℕ => τ (b + i)) := by
    have := image_closure_subset_closure_image hf ⟨x, hx, rfl⟩
    rwa [hfin.isClosed.closure_eq] at this
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hx'
  refine ⟨b, fun i hi => ?_⟩
  have := congrFun hb ⟨i, hi⟩
  simpa [f] using this.symm

theorem autPres_seq_mem_range (p : AutPres) (n : ℕ) : p.seq n ∈ Set.range p.out := by
  unfold AutPres.seq
  cases p.dir with
  | lowFirst => exact ⟨_, rfl⟩
  | highFirst => exact ⟨_, rfl⟩

theorem tupleSeq_range_finite {t : ℕ} (pres : Fin t → AutPres) :
    (Set.range (tupleSeq pres)).Finite := by
  refine (Set.Finite.pi (t := fun i => Set.range (pres i).out)
    (fun i => Set.finite_range _)).subset ?_
  rintro _ ⟨n, rfl⟩ i _
  exact autPres_seq_mem_range (pres i) n

end OrbitIntConv

open OrbitIntConv

/-- Paper: Lemma `b:integer-conversion` ("Small representatives") for a tuple of automatic
sequences in pairwise multiplicatively dependent bases. -/
theorem integerConversion_holds : IntegerConversionStatement := by
  intro t pres hdep
  have hfin := tupleSeq_range_finite pres
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    refine ⟨0, fun H _ x _ => ⟨0, Nat.zero_le _, fun i _ => funext fun j => j.elim0⟩⟩
  obtain ⟨t', cls, Q, hQ, hind, hpow, S, hSf, hSd, M, o, hzero, hrep⟩ :=
    orbitClassDecompStrong_holds t pres
  let _ : ∀ c, Fintype (S c) := hSf
  let _ : ∀ c, DecidableEq (S c) := hSd
  set c₀ := cls ⟨0, ht⟩
  -- all members lie in one class
  have hcls : ∀ i, cls i = c₀ := by
    intro i
    by_contra hne
    obtain ⟨k, hk, hQk⟩ := hpow i
    obtain ⟨k₀, hk₀, hQk₀⟩ := hpow ⟨0, ht⟩
    obtain ⟨m, n, hm, hn, hmn⟩ := hdep i ⟨0, ht⟩
    have hmn' : (pres i).q ^ m = (pres ⟨0, ht⟩).q ^ n := hmn
    have h := hind (cls i) c₀ hne (m * k₀) (n * k) (by
      calc Q (cls i) ^ (m * k₀) = ((pres i).q ^ k) ^ (m * k₀) := by rw [hQk]
        _ = ((pres i).q ^ m) ^ (k * k₀) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ = ((pres ⟨0, ht⟩).q ^ n) ^ (k * k₀) := by rw [hmn']
        _ = ((pres ⟨0, ht⟩).q ^ k₀) ^ (n * k) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ = Q c₀ ^ (n * k) := by rw [hQk₀])
    have : 1 ≤ m * k₀ := Nat.mul_le_mul hm hk₀
    omega
  have hseq : ∀ n, tupleSeq pres n = (M c₀).lsdOutput (hQ c₀) (o c₀) n := by
    intro n
    funext i
    have key : ∀ c, cls i = c → tupleSeq pres n i = (M c).lsdOutput (hQ c) (o c) n i := by
      rintro c rfl
      exact hrep n i
    exact key c₀ (hcls i)
  have hpad : ∀ w : List (Fin (Q c₀)),
      o c₀ ((M c₀).run (w ++ [⟨0, by have := hQ c₀; omega⟩]) (M c₀).initial) =
        o c₀ ((M c₀).run w (M c₀).initial) := fun w => by
    rw [(M c₀).run_append, (M c₀).run_singleton]
    exact hzero c₀ _
  obtain ⟨C, hC⟩ := (M c₀).small_representatives (hQ c₀) (o c₀) hpad
  refine ⟨C, fun H hH x hx => ?_⟩
  obtain ⟨m, hm⟩ := tuple_prefix hfin hx H
  obtain ⟨b, hb, hbeq⟩ := hC H m hH
  refine ⟨b, hb, fun i hi => ?_⟩
  rw [hm i hi, hseq, hseq]
  exact hbeq i hi

end GelfondSarnak.AutomaticOrbits
