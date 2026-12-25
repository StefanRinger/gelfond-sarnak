import GelfondSarnak.PisotNumeration.CPrimDefs
import GelfondSarnak.PisotNumeration.CPrimDecor

/-!
# Power normalization (proof of `c:primitive-means`)

Paper, proof of `c:primitive-means`: "Otherwise pass to a power, still denoted by `τ`, whose
images contain every letter, have length at least two, and with `τ(a₀)` beginning in `a₀`. …
Fix `D₁`. The incidence matrix acts on the finite vector `(|π τ^m(a)| mod D₁)_a`. Choose
`m₀, p` so this vector is constant for `m_j = m₀ + j p`, with all `W_j(a) = π τ^{m_j}(a)`
nonempty."

`exists_sys`: for a primitive `τ` with some image of length at least two, an output `π` not
empty on every letter and `M ≥ 1`, there are `e ≥ 1`, `d` and normalized data `S : CPrimSys`
with `σ = τ^e`, `ρ = π τ^d`, hence `X_j = π τ^{d + e j}(a₀)` (`X_eq`).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Morphic

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type*}

theorem cprim_iterate_nil (τ : A → List A) (n : ℕ) : (substWord τ)^[n] [] = [] := by
  rw [iterate_substWord_eq_flatMap]; rfl

theorem cprim_substWord_pow (τ : A → List A) (n : ℕ) : substWord (cprimPow τ n) = (substWord τ)^[n] := by
  funext l
  rw [iterate_substWord_eq_flatMap]
  rfl

theorem cprim_iterate_pow (τ : A → List A) (n j : ℕ) :
    (substWord (cprimPow τ n))^[j] = (substWord τ)^[n * j] := by
  rw [cprim_substWord_pow, Function.iterate_mul]

theorem cprim_pow_add (τ : A → List A) (n m : ℕ) (a : A) :
    cprimPow τ (n + m) a = (cprimPow τ m a).flatMap (cprimPow τ n) :=
  iterate_substWord_add_single τ n m a

theorem cprim_ne_nil (τ : A → List A) (hτ : CPrimPrimitive τ) (a : A) : τ a ≠ [] := by
  obtain ⟨k, hk, h⟩ := hτ
  intro hnil
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : cprimPow τ (k' + 1) a = [] := by
    unfold cprimPow
    rw [Function.iterate_succ_apply]
    have : substWord τ [a] = [] := by simp [substWord, hnil]
    rw [this, cprim_iterate_nil]
  have := h a a
  rw [h1] at this
  simp at this

theorem cprim_iterate_ne_nil (τ : A → List A) (hτ : CPrimPrimitive τ) (n : ℕ) {l : List A}
    (hl : l ≠ []) : (substWord τ)^[n] l ≠ [] := by
  induction n generalizing l with
  | zero => exact hl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    rw [substWord_cons]
    exact List.append_ne_nil_of_left_ne_nil (cprim_ne_nil τ hτ a) _

theorem cprim_pow_ne_nil (τ : A → List A) (hτ : CPrimPrimitive τ) (n : ℕ) (a : A) :
    cprimPow τ n a ≠ [] :=
  cprim_iterate_ne_nil τ hτ n (List.cons_ne_nil a [])

/-- Every power of order at least the primitivity exponent has every letter in every image. -/
theorem cprim_exists_exponent (τ : A → List A) (hτ : CPrimPrimitive τ) :
    ∃ k, 1 ≤ k ∧ ∀ m, k ≤ m → ∀ a b, b ∈ cprimPow τ m a := by
  obtain ⟨k, hk, h⟩ := hτ
  refine ⟨k, hk, fun m hm a b => ?_⟩
  rw [show m = k + (m - k) by omega, cprim_pow_add, List.mem_flatMap]
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (cprim_pow_ne_nil τ ⟨k, hk, h⟩ (m - k) a)
  exact ⟨c, hc, h c b⟩

theorem cprim_head_iterate (s : A → List A) (g : A → A) (hg : ∀ c, ∃ t, s c = g c :: t)
    (m : ℕ) (a : A) : ∃ t, (substWord s)^[m] [a] = g^[m] a :: t := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := hg (g^[m] a)
    refine ⟨t' ++ substWord s t, ?_⟩
    rw [Function.iterate_succ_apply', ht, substWord_cons, ht', Function.iterate_succ_apply']
    rfl

/-- Paper, proof of c:primitive-means: the power normalization. -/
theorem exists_sys (τ : A → List A) (hτ : CPrimPrimitive τ) (π : A → List B)
    (hπ : ∃ c, π c ≠ []) (hgrow : ∃ n a, 2 ≤ (cprimPow τ n a).length) (M : ℕ) [NeZero M] :
    ∃ (e d : ℕ) (S : CPrimSys A B M), 1 ≤ e ∧ S.σ = cprimPow τ e ∧
      S.ρ = (fun a => (cprimPow τ d a).flatMap π) := by
  classical
  obtain ⟨k, hk, hkall⟩ := cprim_exists_exponent τ hτ
  obtain ⟨n, a1, hn⟩ := hgrow
  obtain ⟨c, hc⟩ := hπ
  set N0 := n + k with hN0
  -- every power of order `≥ N0` has every letter in every image and length `≥ 2`
  have hall : ∀ m, N0 ≤ m → ∀ a b, b ∈ cprimPow τ m a := fun m hm => hkall m (by omega)
  have hlen : ∀ m, N0 ≤ m → ∀ a, 2 ≤ (cprimPow τ m a).length := by
    intro m hm a
    rw [show m = n + (m - n) by omega, cprim_pow_add]
    exact hn.trans (length_le_of_mem_flatMap _ _ (hkall (m - n) (by omega) a a1))
  -- prolongability
  have hne0 : ∀ a, cprimPow τ N0 a ≠ [] := cprim_pow_ne_nil τ hτ N0
  set g : A → A := fun a => (cprimPow τ N0 a).head (hne0 a) with hg
  have hgs : ∀ a, ∃ t, cprimPow τ N0 a = g a :: t := fun a =>
    ⟨(cprimPow τ N0 a).tail, (List.cons_head_tail (hne0 a)).symm⟩
  obtain ⟨b0, q, hq, hper⟩ := exists_iterate_periodic g a1
  set a0 := g^[b0] a1 with ha0
  have hfix : g^[q] a0 = a0 := by
    have := hper 1 0
    rw [ha0, ← Function.iterate_add_apply]
    simpa [Nat.add_comm q b0] using this
  set E := N0 * q with hE
  have hE1 : N0 ≤ E := Nat.le_mul_of_pos_right _ hq
  -- the residue vectors
  let V : ℕ → A → ZMod M := fun j a => (((cprimPow τ (E * j) a).flatMap π).length : ZMod M)
  let f : (A → ZMod M) → A → ZMod M := fun W a => ((cprimPow τ E a).map W).sum
  have hV : ∀ j, V (j + 1) = f (V j) := by
    intro j
    funext a
    simp only [V, f]
    rw [show E * (j + 1) = E * j + E by ring, cprim_pow_add, List.flatMap_assoc,
      List.length_flatMap, Nat.cast_list_sum, List.map_map]
    rfl
  have hVf : ∀ j, V j = f^[j] (V 0) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [hV, ih, Function.iterate_succ_apply']
  obtain ⟨b1, p, hp, hper2⟩ := exists_iterate_periodic f (V 0)
  have hVp : V (b1 + p + p) = V (b1 + p) := by
    rw [hVf (b1 + p + p), hVf (b1 + p)]
    have := hper2 1 p
    simpa using this
  set e := E * p with he
  set d := E * (b1 + p) with hd
  have hE0 : 1 ≤ E := le_trans (by omega) hE1
  have he1 : N0 ≤ e := le_trans hE1 (Nat.le_mul_of_pos_right _ hp)
  have hd1 : N0 ≤ d := le_trans hE1 (Nat.le_mul_of_pos_right _ (by omega))
  have hstart : ∃ t, cprimPow τ e a0 = a0 :: t := by
    have h1 : cprimPow τ e a0 = (substWord (cprimPow τ N0))^[q * p] [a0] := by
      rw [cprim_iterate_pow, he, hE, Nat.mul_assoc]; rfl
    obtain ⟨t, ht⟩ := cprim_head_iterate (cprimPow τ N0) g hgs (q * p) a0
    refine ⟨t, ?_⟩
    rw [h1, ht, Function.iterate_mul, Function.iterate_fixed hfix]
  obtain ⟨t, ht⟩ := hstart
  let S : CPrimSys A B M :=
    { σ := cprimPow τ e
      ρ := fun a => (cprimPow τ d a).flatMap π
      a0 := a0
      t := t
      hall := hall e he1
      hlen := hlen e he1
      hstart := ht
      hres := by
        intro a
        rw [List.flatMap_assoc.symm, ← cprim_pow_add]
        have h1 : d + e = E * (b1 + p + p) := by rw [hd, he]; ring
        have := congrFun hVp a
        simp only [V] at this
        rw [h1, this]
      hne := by
        intro a h
        rw [List.flatMap_eq_nil_iff] at h
        exact hc (h c (hall d hd1 a c)) }
  exact ⟨e, d, S, le_trans (by omega) he1, rfl, rfl⟩

theorem X_eq (τ : A → List A) (π : A → List B) {M : ℕ} (S : CPrimSys A B M) (e d : ℕ)
    (hσ : S.σ = cprimPow τ e) (hρ : S.ρ = fun a => (cprimPow τ d a).flatMap π) (j : ℕ) :
    S.X j = (cprimPow τ (d + e * j) S.a0).flatMap π := by
  unfold CPrimSys.X
  rw [hσ, hρ, cprim_iterate_pow, ← List.flatMap_assoc]
  congr 1
  unfold cprimPow
  rw [Function.iterate_add_apply, ← iterate_substWord_eq_flatMap]

end

end GelfondSarnak.PisotNumeration
