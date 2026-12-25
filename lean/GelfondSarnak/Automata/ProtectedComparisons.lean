import GelfondSarnak.Automata.WordSegments
import GelfondSarnak.Automata.ResetBuffer

/-!
# Actual foreign-offset comparisons behind protected segments

The input is a family of actual equal-length digit words with their exact
integer values. Lower perturbations may vary, while the two upper controls
remain fixed. The original residue margin and a genuine minimal buffer
force exact cancellation of the foreign component after flat division.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. Literal equal lower segments and one
actual minimal middle buffer determine the exact left quotient. -/
theorem leftQuotient_of_common_segments (U V : Image (M := M))
    (u v : List (Fin q)) (L r : ℕ)
    (hlow : u.take L = v.take L)
    (hmiddle : (u.drop L).take r = (v.drop L).take r)
    (hbuffer : M.image Finset.univ ((u.drop L).take r) = V.val) :
    F.groupTransition U v * (F.groupTransition U u)⁻¹ =
      F.groupTransition V (v.drop (L + r)) *
        (F.groupTransition V (u.drop (L + r)))⁻¹ := by
  have hu : u = (u.take L ++ (u.drop L).take r) ++ u.drop (L + r) :=
    (lsdWord_split_three u L r).trans (List.append_assoc _ _ _).symm
  have hv : v = (u.take L ++ (u.drop L).take r) ++ v.drop (L + r) := by
    calc
      v = v.take L ++ ((v.drop L).take r ++ v.drop (L + r)) :=
        lsdWord_split_three v L r
      _ = _ := by rw [← hlow, ← hmiddle, List.append_assoc]
  calc
    _ = F.groupTransition U ((u.take L ++ (u.drop L).take r) ++ v.drop (L + r)) *
        (F.groupTransition U ((u.take L ++ (u.drop L).take r) ++ u.drop (L + r)))⁻¹ :=
      congrArg₂ (fun x y => x * y⁻¹) (congrArg (F.groupTransition U) hv)
        (congrArg (F.groupTransition U) hu)
    _ = _ := F.leftQuotient_common_buffer U V (u.take L) ((u.drop L).take r)
      (u.drop (L + r)) (v.drop (L + r)) hbuffer

/-- Paper: b:finite-window. Exact integer values and the original
protected margin make the upper-word comparison independent of the lower
perturbation, for arbitrary entering minimal images. -/
theorem protected_word_leftQuotient (hq : 2 ≤ q)
    {I : Type*} (i₀ : I) (U : I → Image (M := M)) (V : Image (M := M))
    (words : I → Bool → List (Fin q)) (L r b value : ℕ)
    (extra : I → ℕ) (control : Bool → ℕ)
    (hsize : L + r ≤ b)
    (hlen : ∀ i c, (words i c).length = b)
    (hvalue : ∀ i c, lsdWordValue (words i c) =
      value + extra i + q ^ L * q ^ r * control c)
    (hmargin : ∀ i, value % q ^ L + extra i < q ^ L)
    (hbuffer : M.image Finset.univ (((words i₀ false).drop L).take r) = V.val) :
    ∀ i, F.groupTransition (U i) (words i true) *
        (F.groupTransition (U i) (words i false))⁻¹ =
      F.groupTransition V ((words i₀ true).drop (L + r)) *
        (F.groupTransition V ((words i₀ false).drop (L + r)))⁻¹ := by
  intro i
  have hfits (j : I) (c : Bool) : L + r ≤ (words j c).length := by rw [hlen]; exact hsize
  have hlow : (words i false).take L = (words i true).take L := by
    apply lsdWord_take_eq_of_remainder hq _ _ L (by have := hfits i false; omega)
      (by have := hfits i true; omega)
    simp [hvalue, Nat.add_mod, Nat.mul_mod]
  have hmid : ((words i false).drop L).take r = ((words i true).drop L).take r :=
    protected_middle_words_equal hq _ _ L r value (extra i) (extra i)
      (control false) (control true) (hfits i false) (hfits i true)
      (hvalue i false) (hvalue i true) (hmargin i) (hmargin i)
  have hmidbase : ((words i false).drop L).take r = ((words i₀ false).drop L).take r :=
    protected_middle_words_equal hq _ _ L r value (extra i) (extra i₀)
      (control false) (control false) (hfits i false) (hfits i₀ false)
      (hvalue i false) (hvalue i₀ false) (hmargin i) (hmargin i₀)
  have hbufferi : M.image Finset.univ (((words i false).drop L).take r) = V.val := by
    rw [hmidbase, hbuffer]
  have hupper (c : Bool) : (words i c).drop (L + r) = (words i₀ c).drop (L + r) :=
    protected_upper_words_equal hq _ _ L r value (extra i) (extra i₀) (control c)
      ((hlen i c).trans (hlen i₀ c).symm) (hvalue i c) (hvalue i₀ c)
      (hmargin i) (hmargin i₀)
  rw [F.leftQuotient_of_common_segments (U i) V (words i false) (words i true)
    L r hlow hmid hbufferi, hupper true, hupper false]

/-- Paper: b:finite-window. Dividing by the flat original-input
comparison removes the entire foreign-offset coordinate exactly. The
hypotheses are numerical protected margins and actual word values. -/
theorem protected_words_flat_cancellation (hq : 2 ≤ q)
    {I : Type*} (i₀ : I) (U : I → Image (M := M)) (V : Image (M := M))
    (words : I → Bool → List (Fin q)) (L r b value : ℕ)
    (extra : I → ℕ) (control : Bool → ℕ)
    (hsize : L + r ≤ b)
    (hlen : ∀ i c, (words i c).length = b)
    (hvalue : ∀ i c, lsdWordValue (words i c) =
      value + extra i + q ^ L * q ^ r * control c)
    (hmargin : ∀ i, value % q ^ L + extra i < q ^ L)
    (hbuffer : M.image Finset.univ (((words i₀ false).drop L).take r) = V.val) :
    ∀ i, (F.groupTransition (U i) (words i true) *
        (F.groupTransition (U i) (words i false))⁻¹) *
      (F.groupTransition (U i₀) (words i₀ true) *
        (F.groupTransition (U i₀) (words i₀ false))⁻¹)⁻¹ = 1 := by
  intro i
  rw [F.protected_word_leftQuotient hq i₀ U V words L r b value extra control
    hsize hlen hvalue hmargin hbuffer i,
    F.protected_word_leftQuotient hq i₀ U V words L r b value extra control
      hsize hlen hvalue hmargin hbuffer i₀,
    mul_inv_cancel]

end
end GelfondSarnak.Automata.ResetFrame
