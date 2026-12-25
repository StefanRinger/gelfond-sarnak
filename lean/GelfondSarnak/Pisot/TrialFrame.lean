import GelfondSarnak.Pisot.TrialChain
import GelfondSarnak.Pisot.TrialMesh

/-!
# Frame actions of designed words and arithmetic modulo `p` (Appendix E, proof of
Lemma `d:pisot-trial`)

"The middle word is entered at the full type … each region is followed by `z`", "Repeat the
`τ`-slot … so that the total `τ`-change lies in `p𝒪`", and "Since `β` is invertible modulo `p`,
some power `β^L` is `1` modulo `p`."

* `image_append_z_eq`, `toPerm_gAct_append_z'`: a word ending with the return word `z` leads every
  minimal image to `V₀`, and then the frame action is a cocycle.
* `toPerm_gAct_rep`: the action of `(C z)^n` at `V₀` is the `n`-th power of the action of `C`.
* `frameK_le_conj`: a uniform conjugation of generators of a group containing `K` by an element
  of `G` still generates a group containing `K`.
* `pow_eq_one_add_mul`: some power `β^L`, `L > 0`, lies in `1 + pℤ[β]`.
* `geom_sum_eq`: `∑_{i<n} (1 + pu)^i ∈ n + pℤ[β]`.
* `copies_count`: `n = p^{φ(N)}` with `p ∣ n` and `N ∣ n − 1`.
* `exists_fld_of_adjoin`: an element of `ℤ[β]` is the image of an integral element of `ℚ(β)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {q : ℕ} {β : ℝ}

variable {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

/-- The empty word acts trivially at `V₀`. -/
theorem toPerm_gAct_nil : F.toPerm (F.gAct F.V0 []) = 1 := by
  ext y
  rw [F.toPerm_gAct_apply F.V0_minImage (fullLegal_nil β)]
  simp only [gAct, Automaton.run_nil, Equiv.Perm.coe_one, id_eq]
  rw [F.frameMap_V0 y.2]
  exact F.fixes _ y.2

/-- A word of full type ending with `z` leads every minimal image to `V₀`. -/
theorem image_append_z_eq {U : Finset Q} (hU : MinImage N β U) {A : List (Fin q)}
    (hA : FullLegal β (A ++ F.z)) : N.image U (A ++ F.z) = F.V0 := by
  obtain ⟨⟨u, hu, huf, rfl⟩, hmin⟩ := hU
  have hsub : N.image (N.image Finset.univ u) (A ++ F.z) ⊆ F.V0 := by
    rw [← N.image_append, ← List.append_assoc, N.image_append]
    exact N.image_mono (Finset.subset_univ _) _
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hleg : LegalLF β (u ++ (A ++ F.z)) := (huf.fullLegal.append hA).legalLF
  have := F.minimal.2 _ hleg
  rw [N.image_append] at this
  exact this

/-- The cocycle rule through a word ending with `z`:
`g(U, A z B) = g(V₀, B) g(U, A z)`. -/
theorem toPerm_gAct_append_z' {U : Finset Q} (hU : MinImage N β U) {A B : List (Fin q)}
    (hA : FullLegal β (A ++ F.z)) (hB : FullLegal β B) :
    F.toPerm (F.gAct U (A ++ F.z ++ B)) =
      F.toPerm (F.gAct F.V0 B) * F.toPerm (F.gAct U (A ++ F.z)) := by
  rw [F.toPerm_gAct_append hU hA hB, F.image_append_z_eq hU hA]

/-- The same for `A` of full type: `g(U, A z B) = g(V₀, B) g(U, A)`. -/
theorem toPerm_gAct_append_z_append {U : Finset Q} (hU : MinImage N β U) {A B : List (Fin q)}
    (hA : FullLegal β A) (hB : FullLegal β B) :
    F.toPerm (F.gAct U (A ++ F.z ++ B)) = F.toPerm (F.gAct F.V0 B) * F.toPerm (F.gAct U A) := by
  rw [F.toPerm_gAct_append_z' hU (hA.append F.endsFull.fullLegal) hB,
    F.toPerm_gAct_append_z hU hA]

/-- The images of a word ending with `z` and a common tail: `U·(A z T) = V₀·T`. -/
theorem image_append_z_append {U : Finset Q} (hU : MinImage N β U) {A : List (Fin q)}
    (hA : FullLegal β (A ++ F.z)) (T : List (Fin q)) :
    N.image U (A ++ F.z ++ T) = N.image F.V0 T := by
  rw [N.image_append, F.image_append_z_eq hU hA]

/-- The action of `(C z)^n` at `V₀` is `g(V₀, C)^n`. -/
theorem toPerm_gAct_rep {C : List (Fin q)} (hC : FullLegal β C) (n : ℕ) :
    F.toPerm (F.gAct F.V0 (rep (C ++ F.z) n)) = F.toPerm (F.gAct F.V0 C) ^ n := by
  have hz := F.endsFull.fullLegal
  induction n with
  | zero => rw [rep_zero, F.toPerm_gAct_nil, pow_zero]
  | succ n ih =>
    rw [rep_succ,
      F.toPerm_gAct_append_z_append F.V0_minImage hC ((hC.append hz).rep n), ih, pow_succ]

/-- A uniform conjugation by an element of `G` keeps a generating set of a group containing `K`
generating a group containing `K`. -/
theorem frameK_le_conj {ι : Type*} (x : ι → Equiv.Perm F.V0) {S : Equiv.Perm F.V0}
    (hS : S ∈ F.frameGroup) (hK : F.frameK ≤ Subgroup.closure (Set.range x)) :
    F.frameK ≤ Subgroup.closure (Set.range fun e => S * x e * S⁻¹) := by
  intro k hk
  have h1 : S⁻¹ * k * S⁻¹⁻¹ ∈ F.frameK := F.conj_mem_frameK (F.frameGroup.inv_mem hS) hk
  have h2 := F.conj_mem_closure S (S := Set.range x)
    (T := Set.range fun e => S * x e * S⁻¹) (by rintro _ ⟨e, rfl⟩; exact ⟨e, rfl⟩) (hK h1)
  have e : S * (S⁻¹ * k * S⁻¹⁻¹) * S⁻¹ = k := by group
  rwa [e] at h2

end PisotFrame

/-! ### Arithmetic modulo `p` -/

section Arith

variable [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem one_add_mul_pow {p : ℕ} {u : ℝ} (hu : u ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) (n : ℕ) :
    ∃ w ∈ Algebra.adjoin ℤ ({β} : Set ℝ), (1 + (p : ℝ) * u) ^ n = 1 + p * w := by
  induction n with
  | zero => exact ⟨0, Subalgebra.zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    refine ⟨w + u + p * w * u, ?_, ?_⟩
    · exact Subalgebra.add_mem _ (Subalgebra.add_mem _ hw hu)
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) hw) hu)
    · rw [pow_succ, hw']; ring

/-- Since `β` is invertible modulo `p`, some power `β^L`, `L > 0`, lies in `1 + pℤ[β]`. -/
theorem pow_eq_one_add_mul {p : ℕ} (hp : 0 < p)
    (hinv : ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v) :
    ∃ L : ℕ, 0 < L ∧ ∃ u ∈ Algebra.adjoin ℤ ({β} : Set ℝ), β ^ L = 1 + p * u := by
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨y, hy, v, hyv⟩ := hinv
  obtain ⟨c₁, hc₁⟩ := exists_int_coords (β := β) (Subalgebra.one_mem (Algebra.adjoin ℤ ({β} : Set ℝ)))
  let f : ℕ → Fin (dimP β) → ZMod p := fun i k => (((AmulZ^[i] c₁) k : ℤ) : ZMod p)
  obtain ⟨i₀, j₀, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite f
  -- order the two indices
  have key : ∀ i j : ℕ, i < j → f i = f j →
      ∃ L : ℕ, 0 < L ∧ ∃ u ∈ Algebra.adjoin ℤ ({β} : Set ℝ), β ^ L = 1 + p * u := by
    intro i j hlt hf
    have hdvd : ∀ k, (p : ℤ) ∣ (AmulZ^[j] c₁) k - (AmulZ^[i] c₁) k := fun k =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 (congrFun hf k)
    choose e he using hdvd
    have hphys : ∀ n : ℕ, ∑ k, (((AmulZ^[n] c₁) k : ℤ) : ℝ) * β ^ (k : ℕ) = β ^ n := by
      intro n
      rw [phys_cast_AmulZ_iterate (β := β), ← hc₁, mul_one]
    set lam : ℝ := ∑ k, (e k : ℝ) * β ^ (k : ℕ) with hlam
    have hlamA : lam ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := intSum_mem_adjoin e (fun k => (k : ℕ))
    have hdiff : β ^ j - β ^ i = p * lam := by
      rw [← hphys j, ← hphys i, ← Finset.sum_sub_distrib, hlam, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := he k
      have h' : (((AmulZ^[j] c₁) k : ℤ) : ℝ) - (((AmulZ^[i] c₁) k : ℤ) : ℝ) = p * (e k : ℝ) := by
        exact_mod_cast this
      rw [← sub_mul, h']; ring
    obtain ⟨w, hw, hw'⟩ := one_add_mul_pow (p := p) (Subalgebra.intCast_mem _ v) i
    refine ⟨j - i, by omega, y ^ i * lam - w * (β ^ (j - i) - 1), ?_, ?_⟩
    · have hb : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.subset_adjoin rfl
      exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hy _) hlamA)
        (Subalgebra.mul_mem _ hw (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hb _)
          (Subalgebra.one_mem _)))
    · have hj : β ^ j = β ^ i * β ^ (j - i) := by rw [← pow_add]; congr 1; omega
      have h1 : (β * y) ^ i * (β ^ (j - i) - 1) = y ^ i * (p * lam) := by
        rw [← hdiff, hj, mul_pow]; ring
      rw [hyv, hw'] at h1
      linear_combination h1
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i₀ j₀ h hij
  · exact key j₀ i₀ h hij.symm

omit [Fact (IsIntegral ℤ β)] in
/-- `∑_{i<n} (1 + pu)^i ∈ n + pℤ[β]`. -/
theorem geom_sum_eq {p : ℕ} {u : ℝ} (hu : u ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) (n : ℕ) :
    ∃ w ∈ Algebra.adjoin ℤ ({β} : Set ℝ),
      ∑ i ∈ Finset.range n, (1 + (p : ℝ) * u) ^ i = n + p * w := by
  induction n with
  | zero => exact ⟨0, Subalgebra.zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', hw'A, hw''⟩ := one_add_mul_pow (p := p) hu n
    refine ⟨w + w', Subalgebra.add_mem _ hw hw'A, ?_⟩
    rw [Finset.sum_range_succ, hw', hw'']; push_cast; ring

/-- An element of `ℤ[β]` is the image of an integral element of `ℚ(β)`. -/
theorem exists_fld_of_adjoin {x : ℝ} (hx : x ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    ∃ y : Fld β, IsIntegral ℤ y ∧ (y : ℝ) = x := by
  obtain ⟨c, rfl⟩ := exists_int_coords hx
  refine ⟨ofCoords β c, ?_, coe_ofCoords c⟩
  unfold ofCoords
  refine IsIntegral.sum _ fun k _ => ?_
  exact (isIntegral_algebraMap (x := c k)).mul (isIntegral_gen.pow _)

end Arith

/-- The number of copies: `n = p^{φ(N)}` with `p ∣ n` and `N ∣ n − 1`, for a prime `p > N ≥ 1`. -/
theorem copies_count {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (hNp : N < p) :
    ∃ n : ℕ, 0 < n ∧ p ∣ n ∧ N ∣ n - 1 := by
  refine ⟨p ^ Nat.totient N, pow_pos hp.pos _, dvd_pow_self p (Nat.totient_pos.2 hN).ne', ?_⟩
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
    absurd (Nat.le_of_dvd hN h) (by omega)
  have hmod := Nat.ModEq.pow_totient hcop
  exact (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_pos hp.pos _).ne')).1 hmod.symm

end

end GelfondSarnak.Pisot
