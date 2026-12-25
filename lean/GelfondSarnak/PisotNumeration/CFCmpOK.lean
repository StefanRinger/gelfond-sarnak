import GelfondSarnak.PisotNumeration.CFCmpFlat
import GelfondSarnak.Pisot.Represent

/-!
# Illegal paths vanish

Paper, Appendix C, proof of Proposition `c:finite-state-comparison`: "Illegal paths vanish on
both sides." A flat path with a nonzero chain weight is the actual path
(`cfcmp_last_of_chain_ne`); hence a retained centred entry with a nonzero value after a nonzero
chain weight on legal words is admissible in the sense of `CMatEntryOK`
(`cfcmp_entryOK_of_ne`), as required by the centred local theorem.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The type reached from the full type is the type of the word. -/
theorem cfcmp_typeAfter_caps (l : List ℕ) : typeAfter β (caps β) l = typeOf β l := by
  ext c
  rw [cmatK_mem_typeAfter subset_rfl]
  constructor
  · rintro ⟨hc, hl, -⟩; exact ⟨hc, hl⟩
  · rintro ⟨hc, hl⟩; exact ⟨hc, hl, capAfter_mem_caps hc hl⟩

/-- A flat path with nonzero chain weight ends at the actual triple. -/
theorem cfcmp_last_of_chain_ne : ∀ {n : ℕ} (t : CMatTriple Q) (g : Fin n → List (Dig β))
    (π : Fin n → CMatTriple Q), cfcmpChain Nm t g π ≠ 0 →
      cfcmpLast t π = cfcmpStep Nm t (List.ofFn g).flatten
  | 0, t, g, π, _ => by
    rw [List.ofFn_zero, List.flatten_nil, cfcmp_step_nil]
    rfl
  | n + 1, t, g, π, h => by
    classical
    rw [← Fin.cons_self_tail π] at h ⊢
    rw [cfcmp_chain_cons] at h
    have h1 : cfcmpStep Nm t (g 0) = π 0 := by
      by_contra hne; apply h; rw [ite_eq_right hne, zero_mul]
    have h2 : cfcmpChain Nm (π 0) (fun i => g i.succ) (Fin.tail π) ≠ 0 := fun h0 => h (by
      rw [h0, mul_zero])
    rw [cfcmp_last_cons, cfcmp_last_of_chain_ne (π 0) _ _ h2, List.ofFn_succ, List.flatten_cons,
      cfcmp_step_append, h1]

/-- Paper: proof of c:finite-state-comparison ("Illegal paths vanish on both sides"): after a
nonzero chain weight from the central triple on a legal word `w_c w_< w_r`, a nonzero centred
retained entry into a triple of `T` is admissible. -/
theorem cfcmp_entryOK_of_ne (hβ : 1 < β) (Fr : PisotFrame Nm β) (hfin : (caps β).Finite)
    {wc wr : List (Dig β)} {n : ℕ} (g : Fin n → List (Dig β))
    (hleg : LegalLF β (wc ++ (List.ofFn g).flatten ++ wr)) (s : Q) (π : Fin n → CMatTriple Q)
    {t' : CMatTriple Q} (ht' : t' ∈ cfcmpTriples (Q := Q) hfin)
    (hne : cfcmpChain Nm (cfcmpStart Nm wc s) g π ≠ 0)
    (hne2 : cmatEntryVal Fr ⟨cfcmpLast (cfcmpStart Nm wc s) π, t', true⟩ wr ≠ 0) :
    CMatEntryOK (β := β) Nm ⟨cfcmpLast (cfcmpStart Nm wc s) π, t', true⟩ := by
  classical
  have hlast := cfcmp_last_of_chain_ne _ g π hne
  have hw0 : LegalLF β (wc ++ (List.ofFn g).flatten) :=
    LegalLF.infix hβ (a := []) (c := wr) (by simpa using hleg)
  have hmem := (cfcmp_mem_triples hfin).1 ht'
  have hent : typeAfter β (cfcmpLast (cfcmpStart Nm wc s) π).a (wr.map Fin.val) = t'.a ∧
      Nm.image (cfcmpLast (cfcmpStart Nm wc s) π).U wr = t'.U := by
    by_contra hc; apply hne2; simp only [cmatEntryVal]; rw [ite_eq_right hc]
  have hinpU : (cfcmpLast (cfcmpStart Nm wc s) π).U =
      Nm.image Finset.univ (wc ++ (List.ofFn g).flatten) := by
    rw [hlast, Nm.image_append]; rfl
  have hinpa : (cfcmpLast (cfcmpStart Nm wc s) π).a =
      typeOf β ((wc ++ (List.ofFn g).flatten).map Fin.val) := by
    rw [hlast, List.map_append, ← cfcmp_typeAfter_caps, cmatK_typeAfter_append]; rfl
  refine ⟨⟨wc ++ (List.ofFn g).flatten, hw0, hinpa.symm, hinpU.ge⟩, ?_, ?_, hmem.2⟩
  · rw [← hent.1, hinpa, ← cfcmp_typeAfter_caps, ← cmatK_typeAfter_append, ← List.map_append,
      cfcmp_typeAfter_caps]
    exact ⟨1, one_mem_caps β, by simpa [LegalLF, Legal] using hleg⟩
  · rw [hlast]
    exact ((cfcmp_mem_triples hfin).1
      (cfcmp_step_mem hfin (cfcmp_start_mem (Nm := Nm) hfin wc s) _)).2

end GelfondSarnak.PisotNumeration
