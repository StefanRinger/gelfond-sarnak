import GelfondSarnak.AutomaticOrbits.Statements
import GelfondSarnak.PisotNumeration.CPrimMeans
import GelfondSarnak.Automata.UniformPaths

/-!
# Progression means of cylinders of a primitive presentation

Paper, Lemma `b:aut-primitive-means` and the primitive part of the proof of Theorem
`thm:automatic-prime` (Appendix `integer-automata.tex`): "On the state alphabet put
`τ(s) = δ_0(s) ⋯ δ_{q−1}(s)`. Strong connectivity and the zero loop at the initial state `ι` make
this `q`-uniform substitution primitive. Since `q ≥ 2` and `δ_0(ι) = ι`, its fixed point
`v = τ^∞(ι)` exists. The word `τ^k(ι)` lists the states reached on the length-`k` padded base-`q`
expansions of `0 ≤ n < q^k`; initial zeros have no effect. Thus an output row `φ` gives
`a(n) = φ(v_n)`." and "For its progression means, use the state substitution `τ`, fixed point `v`
and output row `φ` from that proof. Lemma `c:primitive-means` applies with `π = id` and
`F(x) = f(φ(x_0), …, φ(x_{H−1}))`."

* `stateSubst`: the substitution `τ`.
* `mem_cprimPow_iff`: `t ∈ τ^k(s)` iff some word of length `k` leads from `s` to `t`.
* `cprimPow_initial`: `τ^k(ι)` is the list of the most-significant-first states of `0, …, q^k−1`.
* `autPrimitiveCylMeans_holds : AutPrimitiveCylMeansStatement`, from
  `PisotNumeration.primitive_progression_means` (Lemma `c:primitive-means`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Morphic

namespace PrimSubst

/-- `(L.flatMap g)[k n + d] = (g L[n])[d]` for a map with images of constant length `k`. -/
theorem length_flatMap_const {α β : Type*} (g : α → List β) (k : ℕ)
    (hg : ∀ x, (g x).length = k) (L : List α) : (L.flatMap g).length = k * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
      rw [List.flatMap_cons, List.length_append, ih, hg, List.length_cons]
      ring

theorem getElem_flatMap_const {α β : Type*} (g : α → List β) (k : ℕ)
    (hg : ∀ x, (g x).length = k) (L : List α) (n d : ℕ) (hn : n < L.length) (hd : d < k) :
    (L.flatMap g)[k * n + d]'(by
      rw [length_flatMap_const g k hg]
      calc k * n + d < k * n + k := by omega
        _ = k * (n + 1) := by ring
        _ ≤ k * L.length := Nat.mul_le_mul_left _ hn) =
      (g L[n])[d]'(by rw [hg]; exact hd) := by
  induction L generalizing n with
  | nil => simp at hn
  | cons x L ih =>
      simp only [List.flatMap_cons]
      rcases n with _ | n
      · simp only [mul_zero, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hg]; exact hd)]
      · have hn' : n < L.length := by simpa using hn
        have hidx : k * (n + 1) + d = (g x).length + (k * n + d) := by rw [hg]; ring
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hg]; nlinarith)]
        have := ih n hn'
        convert this using 2
        rw [hg]; ring_nf; omega

variable {q : ℕ} {S : Type}

/-- The state substitution `τ(s) = δ_0(s) ⋯ δ_{q−1}(s)`. -/
def stateSubst (M : Automaton q S) (s : S) : List S := List.ofFn fun d : Fin q => M.step d s

theorem stateSubst_length (M : Automaton q S) (s : S) : (stateSubst M s).length = q := by
  simp [stateSubst]

theorem cprimPow_succ (M : Automaton q S) (k : ℕ) (s : S) :
    cprimPow (stateSubst M) (k + 1) s = (cprimPow (stateSubst M) k s).flatMap (stateSubst M) := by
  unfold cprimPow
  rw [Function.iterate_succ_apply']
  rfl

/-- `t ∈ τ^k(s)` iff some word of length `k` leads from `s` to `t`. -/
theorem mem_cprimPow_iff (M : Automaton q S) (k : ℕ) (s t : S) :
    t ∈ cprimPow (stateSubst M) k s ↔ ∃ w : List (Fin q), w.length = k ∧ M.run w s = t := by
  induction k generalizing t with
  | zero =>
      simp only [cprimPow, Function.iterate_zero, id, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨[], rfl, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rw [List.length_eq_zero_iff.mp hw]; rfl
  | succ k ih =>
      rw [cprimPow_succ, List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, ht⟩
        obtain ⟨w, hw, rfl⟩ := (ih x).mp hx
        simp only [stateSubst, List.mem_ofFn] at ht
        obtain ⟨d, rfl⟩ := ht
        exact ⟨w ++ [d], by simp [hw], by rw [M.run_append, M.run_singleton]⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨w', d, rfl⟩ : ∃ w' d, w = w' ++ [d] := by
          rcases List.eq_nil_or_concat w with h | ⟨w', d, h⟩
          · subst h; simp at hw
          · exact ⟨w', d, by rw [h, List.concat_eq_append]⟩
        refine ⟨M.run w' s, (ih _).mpr ⟨w', by simpa using hw, rfl⟩, ?_⟩
        rw [M.run_append, M.run_singleton]
        simp only [stateSubst, List.mem_ofFn]
        exact ⟨d, rfl⟩

/-- The list of the most-significant-first states of `0, …, q^k − 1`. -/
def msdStateList (M : Automaton q S) (hq : 2 ≤ q) (k : ℕ) : List S :=
  List.ofFn fun n : Fin (q ^ k) => M.msdState hq n

/-- `τ^k(ι)` lists the states reached on the length-`k` padded expansions of `0 ≤ n < q^k`. -/
theorem cprimPow_initial (M : Automaton q S) (hq : 2 ≤ q)
    (hzero : ∀ d : Fin q, d.val = 0 → M.step d M.initial = M.initial) (k : ℕ) :
    cprimPow (stateSubst M) k M.initial = msdStateList M hq k := by
  induction k with
  | zero =>
      simp [cprimPow, msdStateList]
  | succ k ih =>
      rw [cprimPow_succ, ih]
      apply List.ext_getElem
      · rw [length_flatMap_const _ q (stateSubst_length M)]
        simp [msdStateList, pow_succ, mul_comm]
      · intro m h1 h2
        have hqpos : 0 < q := by omega
        have hm : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
        have hlen : (msdStateList M hq k).length = q ^ k := by simp [msdStateList]
        have hmq : m / q < (msdStateList M hq k).length := by
          rw [hlen]
          have : m < q ^ (k + 1) := by simpa [msdStateList] using h2
          rw [pow_succ] at this
          exact Nat.div_lt_of_lt_mul (by linarith)
        have hd : m % q < q := Nat.mod_lt _ hqpos
        have key := getElem_flatMap_const (stateSubst M) q (stateSubst_length M)
          (msdStateList M hq k) (m / q) (m % q) hmq hd
        simp only [← hm] at key
        rw [key]
        simp only [stateSubst, msdStateList, List.getElem_ofFn]
        have := M.msdState_append_digit hq hzero (m / q) ⟨m % q, hd⟩
        simp only at this
        rw [← hm] at this
        exact this.symm

end PrimSubst

open PrimSubst

/-- Paper: proof of `thm:automatic-prime`, primitive part, with `b:aut-primitive-means` and
Lemma `c:primitive-means`: every cylinder sequence of a primitive presentation has a limiting
mean on every fixed progression. -/
theorem autPrimitiveCylMeans_holds : AutPrimitiveCylMeansStatement := by
  intro p hdir hprim h Φ Mod hMod r
  have hq := p.q_ge_two
  set M := p.machine
  set τ := stateSubst M
  set v : ℕ → p.State := fun n => M.msdState hq n
  have hτ : CPrimPrimitive τ := by
    obtain ⟨b, hb, hpath⟩ := hprim.exists_common_path_length
    exact ⟨b, hb, fun s t => (mem_cprimPow_iff M b s t).mpr (hpath s t)⟩
  set π : p.State → List ℂ := fun s => [p.out s]
  have hπ : ∃ s, π s ≠ [] := ⟨M.initial, by simp [π]⟩
  have hv : CPrimSubshift τ v := by
    intro i m
    obtain ⟨K, hK⟩ : ∃ K : ℕ, i + m ≤ p.q ^ K := ⟨i + m, (Nat.lt_pow_self (by omega)).le⟩
    refine ⟨K, M.initial, ?_⟩
    rw [cprimPow_initial M hq hprim.zero_loop K]
    set L := msdStateList M hq K
    have hlen : L.length = p.q ^ K := by simp [L, msdStateList]
    refine ⟨L.take i, L.drop (i + m), ?_⟩
    have hfac : cprimFactor v i m = (L.drop i).take m := by
      apply List.ext_getElem
      · simp [cprimFactor, hlen]; omega
      · intro j h1 h2
        simp only [cprimFactor, List.getElem_map, List.getElem_range, List.getElem_take,
          List.getElem_drop, L, msdStateList, List.getElem_ofFn, v]
    rw [hfac, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hout : CPrimIsOutput π v p.seq := by
    intro m i hi
    have hlenF : (cprimFactor v 0 m).length = m := by simp [cprimFactor]
    have hlen : (cprimOutPrefix π v m).length = 1 * m := by
      unfold cprimOutPrefix
      rw [length_flatMap_const π 1 (fun s => by simp [π]), hlenF]
    have hi' : i < (cprimFactor v 0 m).length := by rw [hlenF]; omega
    have key := getElem_flatMap_const π 1 (fun s => by simp [π]) (cprimFactor v 0 m) i 0 hi'
      (by norm_num)
    simp only [add_zero, one_mul] at key
    have e : cprimOutPrefix π v m = (cprimFactor v 0 m).flatMap π := rfl
    rw [List.getElem_of_eq e, key]
    simp only [π, List.getElem_singleton, cprimFactor, List.getElem_map, List.getElem_range,
      zero_add, v]
    unfold AutPres.seq
    rw [hdir]
    rfl
  exact ((primitive_progression_means p.State ℂ τ hτ π hπ v hv).2.2 p.seq hout h Φ Mod hMod).1 r

end GelfondSarnak.AutomaticOrbits
