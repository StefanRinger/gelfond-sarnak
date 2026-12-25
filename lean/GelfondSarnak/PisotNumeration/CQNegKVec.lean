import GelfondSarnak.PisotNumeration.CQNegKRob

/-!
# Coordinates for the witnesses of `c:quadratic-cube`

For a quadratic unit of negative norm a real coordinate vector is determined by its two
embeddings `phys l = l₀ + l₁β` and `cqnC l = l₀ + l₁γ` (`cqn_vec_ext`). This file provides

* `cqnkVec p c`, the vector with embeddings `(p, c)`;
* `cqnk_coord_le`: `|l_i| ≤ |phys l| + |cqnC l|` (boxes in embedding coordinates);
* `cqnk_act_int`: the real action of an integer matrix on an integer vector;
* `cqnkHV w`, the integer vector of `hornerR w` (built with `A`), used for the context of a
  marker window.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

variable (q : CQuadData)

/-- The vector with embeddings `phys = p`, `cqnC = c`. -/
def cqnkVec (p c : ℝ) : Fin (dimP q.β) → ℝ := fun i =>
  if i = cqnI0 q then (q.β * c - q.γ * p) / (q.β - q.γ) else (p - c) / (q.β - q.γ)

theorem cqnk_bg_pos (hq : q.σ = -1) : 0 < q.β - q.γ := by
  have := (q.neg_range hq).2.2.2.2
  linarith [q.beta_pos]

theorem cqnk_phys_vec (hq : q.σ = -1) (p c : ℝ) : phys q.β (cqnkVec q p c) = p := by
  have h := (cqnk_bg_pos q hq).ne'
  rw [cqn_phys]
  simp only [cqnkVec, ↓reduceIte, (cqn_ne q).symm]
  field_simp
  ring

theorem cqnk_C_vec (hq : q.σ = -1) (p c : ℝ) : cqnC q (cqnkVec q p c) = c := by
  have h := (cqnk_bg_pos q hq).ne'
  unfold cqnC
  simp only [cqnkVec, ↓reduceIte, (cqn_ne q).symm]
  field_simp
  ring

theorem cqnC_sub (l m : Fin (dimP q.β) → ℝ) : cqnC q (l - m) = cqnC q l - cqnC q m := by
  unfold cqnC; simp only [Pi.sub_apply]; ring

theorem cqnC_neg (l : Fin (dimP q.β) → ℝ) : cqnC q (-l) = -cqnC q l := by
  unfold cqnC; simp only [Pi.neg_apply]; ring

/-- A coordinate is bounded by the two embeddings. -/
theorem cqnk_coord_le (hq : q.σ = -1) (l : Fin (dimP q.β) → ℝ) (i : Fin (dimP q.β)) :
    |l i| ≤ |phys q.β l| + |cqnC q l| := by
  obtain ⟨-, -, -, hg1, hg0⟩ := q.neg_range hq
  have hb := q.one_lt
  have hpos := cqnk_bg_pos q hq
  set P := phys q.β l with hP
  set C := cqnC q l with hC
  have eP : P = l (cqnI0 q) + l (cqnI1 q) * q.β := cqn_phys q l
  have eC : C = l (cqnI0 q) + l (cqnI1 q) * q.γ := rfl
  have hP0 := abs_nonneg P
  have hC0 := abs_nonneg C
  rcases cqn_cases q i with rfl | rfl
  · have key : l (cqnI0 q) * (q.β - q.γ) = q.β * C - q.γ * P := by rw [eP, eC]; ring
    have h1 : |l (cqnI0 q)| * (q.β - q.γ) ≤ (|P| + |C|) * (q.β - q.γ) := by
      rw [← abs_of_pos hpos, ← abs_mul, key, abs_of_pos hpos]
      calc |q.β * C - q.γ * P| ≤ |q.β * C| + |q.γ * P| := abs_sub _ _
        _ = q.β * |C| + (-q.γ) * |P| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_neg hg0]
        _ ≤ (|P| + |C|) * (q.β - q.γ) := by nlinarith
    exact le_of_mul_le_mul_right h1 hpos
  · have key : l (cqnI1 q) * (q.β - q.γ) = P - C := by rw [eP, eC]; ring
    have h1 : |l (cqnI1 q)| * 1 ≤ (|P| + |C|) * 1 := by
      have h2 : |l (cqnI1 q)| * (q.β - q.γ) ≤ |P| + |C| := by
        rw [← abs_of_pos hpos, ← abs_mul, key]
        exact abs_sub _ _
      have h3 : |l (cqnI1 q)| * 1 ≤ |l (cqnI1 q)| * (q.β - q.γ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      linarith
    simpa using h1

/-- The real action of an integer matrix on an integer vector. -/
theorem cqnk_act_int (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ)
    (c : Fin (dimP q.β) → ℤ) :
    cqnAct q M (fun i => (c i : ℝ)) = fun i => ((M *ᵥ c) i : ℝ) := by
  funext k
  simp only [cqnAct, Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast; rfl

theorem cqnk_cast_add (c d : Fin (dimP q.β) → ℤ) :
    (fun i => ((c + d) i : ℝ)) = (fun i => (c i : ℝ)) + fun i => (d i : ℝ) := by
  funext i; simp

theorem cqnk_cast_sub (c d : Fin (dimP q.β) → ℤ) :
    (fun i => ((c - d) i : ℝ)) = (fun i => (c i : ℝ)) - fun i => (d i : ℝ) := by
  funext i; simp

theorem cqnk_cast_neg (c : Fin (dimP q.β) → ℤ) :
    (fun i => ((-c) i : ℝ)) = -fun i => (c i : ℝ) := by
  funext i; simp

theorem cqnk_phys_neg (l : Fin (dimP q.β) → ℝ) : phys q.β (-l) = -phys q.β l := by
  rw [cqn_phys, cqn_phys]; simp only [Pi.neg_apply]; ring

theorem cqnk_phys_sub (l m : Fin (dimP q.β) → ℝ) :
    phys q.β (l - m) = phys q.β l - phys q.β m := by
  rw [cqn_phys, cqn_phys, cqn_phys]; simp only [Pi.sub_apply]; ring

/-- `A^n M^{−n} = 1` on real vectors. -/
theorem cqnk_Amul_Ainv_pow (n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    Amul^[n] (cqnAct q (calgAinvN q.β ^ n) l) = l := by
  induction n generalizing l with
  | zero => simp [cqnAct]
  | succ n ih =>
    rw [pow_succ', cqnAct_mul, Function.iterate_succ_apply, cqn_Amul_Ainv, ih]

/-! ### The integer vector of a Horner value -/

/-- The integer coordinate vector of `hornerR β w` (`v ↦ Av + d e₀` per digit). -/
def cqnkHV (w : List ℕ) : Fin (dimP q.β) → ℤ :=
  w.foldl (fun v d => calgA q.β *ᵥ v + Pi.single (cqnI0 q) (d : ℤ)) 0

theorem cqnk_phys_single (d : ℤ) :
    phys q.β (fun i => ((Pi.single (cqnI0 q) d : Fin (dimP q.β) → ℤ) i : ℝ)) = d := by
  rw [cqn_phys]
  simp [(cqn_ne q).symm]

theorem cqnk_phys_HV_aux (w : List ℕ) (v : Fin (dimP q.β) → ℤ) (x : ℝ)
    (hv : phys q.β (fun i => (v i : ℝ)) = x) :
    phys q.β (fun i => ((w.foldl (fun v d => calgA q.β *ᵥ v + Pi.single (cqnI0 q) (d : ℤ)) v)
      i : ℝ)) = w.foldl (fun (a : ℝ) (d : ℕ) => q.β * a + (d : ℝ)) x := by
  induction w generalizing v x with
  | nil => simpa using hv
  | cons d w ih =>
    simp only [List.foldl_cons]
    refine ih _ _ ?_
    rw [cqnk_cast_add, phys_add, cqnk_phys_single, ← cqnk_act_int, cqnAct, calgA_map_mulVec,
      phys_Amul, hv]
    push_cast; ring

theorem cqnk_phys_HV (w : List ℕ) : phys q.β (fun i => (cqnkHV q w i : ℝ)) = hornerR q.β w := by
  refine cqnk_phys_HV_aux q w 0 0 ?_
  rw [cqn_phys]; simp

end GelfondSarnak.PisotNumeration
