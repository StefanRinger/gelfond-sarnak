import GelfondSarnak.PisotNumeration.COstBasic

/-!
# Ostrowski digits: existence and uniqueness of the expansion

Paper: c:ostrowski-geometry (the expansion) and c:ostrowski-detection ("the words on `[0,h)`
enumerate the integers in `[0, q_h)`").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

lemma cost_dBelow_succ (h v : ℕ) :
    dBelow a (h + 1) v = Function.update (dBelow a h (v % q a h)) h (v / q a h) := rfl

lemma cost_dBelow_ge : ∀ (h v j : ℕ), h ≤ j → dBelow a h v j = 0
  | 0, _, _, _ => rfl
  | h + 1, v, j, hj => by
    rw [cost_dBelow_succ, Function.update_of_ne (by omega)]
    exact cost_dBelow_ge h _ j (by omega)

lemma cost_dBelow_supp (h v : ℕ) : SupportedBelow (dBelow a h v) h :=
  fun j hj => cost_dBelow_ge h v j hj

lemma cost_value_succ (d : ℕ → ℕ) (h : ℕ) : value a d (h + 1) = value a d h + d h * q a h := by
  unfold value; rw [sum_range_succ]

lemma cost_value_congr {d d' : ℕ → ℕ} (h : ℕ) (hd : ∀ j < h, d j = d' j) :
    value a d h = value a d' h := by
  unfold value; exact sum_congr rfl fun j hj => by rw [hd j (mem_range.mp hj)]

lemma cost_value_dBelow (hb : Bounded a A) : ∀ (h v : ℕ), v < q a h → value a (dBelow a h v) h = v
  | 0, v, hv => by simp at hv; subst hv; simp [value]
  | h + 1, v, _ => by
    rw [cost_value_succ, cost_dBelow_succ, Function.update_self]
    have hq := cost_q_pos hb h
    have : value a (Function.update (dBelow a h (v % q a h)) h (v / q a h)) h =
        value a (dBelow a h (v % q a h)) h :=
      cost_value_congr h fun j hj => Function.update_of_ne (by omega) _ _
    rw [this, cost_value_dBelow hb h _ (Nat.mod_lt _ (by omega))]
    exact Nat.mod_add_div' v (q a h)

lemma cost_adm_dBelow (hb : Bounded a A) : ∀ (h v : ℕ), v < q a h → Admissible a (dBelow a h v)
  | 0, _, _ => by
    refine ⟨show 0 < a 1 from hb.pos 1 le_rfl, fun j _ => ⟨by simp [dBelow], fun _ => rfl⟩⟩
  | h + 1, v, hv => by
    have hq := cost_q_pos hb h
    have hr : v % q a h < q a h := Nat.mod_lt _ (by omega)
    obtain ⟨ih0, ihj⟩ := cost_adm_dBelow hb h (v % q a h) hr
    have hvq : v < (a (h + 1) + 1) * q a h := by
      rw [q_succ] at hv; have := cost_qPrev_le hb h; nlinarith
    have hk : v / q a h ≤ a (h + 1) := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < q a h)).mpr hvq; omega
    rw [cost_dBelow_succ]
    refine ⟨?_, fun j hj => ?_⟩
    · rcases Nat.eq_zero_or_pos h with h0 | h0
      · subst h0; rw [Function.update_self]; simpa using hv
      · rw [Function.update_of_ne (by omega)]; exact ih0
    · by_cases hjh : j = h
      · subst hjh
        rw [Function.update_self]
        refine ⟨hk, fun hka => ?_⟩
        rw [Function.update_of_ne (by omega)]
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [cost_dBelow_succ, Function.update_self]
        -- the remainder is below `q_{i}`
        have hv' : v < a (i + 1 + 1) * q a (i + 1) + q a i := by rw [q_add_two] at hv; exact hv
        have hrem : v % q a (i + 1) < q a i := by
          have h1 := Nat.mod_add_div v (q a (i + 1))
          rw [hka] at h1
          nlinarith
        exact Nat.div_eq_of_lt hrem
      · rw [Function.update_of_ne hjh]
        obtain ⟨h1, h2⟩ := ihj j hj
        refine ⟨h1, fun hja => ?_⟩
        by_cases hj1 : j - 1 = h
        · exfalso
          have : dBelow a h (v % q a h) j = 0 := cost_dBelow_ge h _ j (by omega)
          rw [this] at hja; have := hb.pos (j + 1) (by omega); omega
        · rw [Function.update_of_ne hj1]; exact h2 hja

/-- An admissible digit sequence has `∑_{j<h} d_j q_j < q_h`. -/
lemma cost_value_lt (hb : Bounded a A) {d : ℕ → ℕ} (hd : Admissible a d) :
    ∀ h, value a d h < q a h
  | 0 => by simp [value]
  | 1 => by simpa [value] using hd.1
  | h + 2 => by
    have ih1 := cost_value_lt hb hd (h + 1)
    have ih0 := cost_value_lt hb hd h
    rw [cost_value_succ, q_add_two]
    obtain ⟨hle, hmax⟩ := hd.2 (h + 1) (by omega)
    rcases Nat.lt_or_ge (d (h + 1)) (a (h + 2)) with hlt | hge
    · have : d (h + 1) + 1 ≤ a (h + 2) := hlt
      nlinarith [Nat.zero_le (q a h)]
    · have heq : d (h + 1) = a (h + 2) := le_antisymm hle hge
      have h0 := hmax heq
      simp only [Nat.add_sub_cancel] at h0
      rw [cost_value_succ, h0, zero_mul, add_zero, heq]
      omega

/-- The greedy digits recover every admissible sequence below `h`. -/
lemma cost_dBelow_value (hb : Bounded a A) {d : ℕ → ℕ} (hd : Admissible a d) :
    ∀ h, ∀ j < h, dBelow a h (value a d h) j = d j
  | 0 => fun j hj => absurd hj (Nat.not_lt_zero _)
  | h + 1 => fun j hj => by
    have hlt := cost_value_lt hb hd h
    have hq := cost_q_pos hb h
    rw [cost_dBelow_succ, cost_value_succ]
    have hmod : (value a d h + d h * q a h) % q a h = value a d h := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : (value a d h + d h * q a h) / q a h = d h := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
    rw [hmod, hdiv]
    by_cases hjh : j = h
    · subst hjh; rw [Function.update_self]
    · rw [Function.update_of_ne hjh]; exact cost_dBelow_value hb hd h j (by omega)

lemma cost_dBelow_eq_of_supp (hb : Bounded a A) {d : ℕ → ℕ} (hd : Admissible a d) {h : ℕ}
    (hs : SupportedBelow d h) : dBelow a h (value a d h) = d := by
  funext j
  rcases Nat.lt_or_ge j h with hj | hj
  · exact cost_dBelow_value hb hd h j hj
  · rw [cost_dBelow_ge h _ j hj, hs j hj]

/-- Stability of the greedy digits in the height. -/
lemma cost_dBelow_stable (hb : Bounded a A) {v h : ℕ} (hv : v < q a h) :
    ∀ k, h ≤ k → dBelow a k v = dBelow a h v := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hvk : v < q a k := Nat.lt_of_lt_of_le hv (cost_q_mono hb hk)
    rw [cost_dBelow_succ, Nat.mod_eq_of_lt hvk, Nat.div_eq_of_lt hvk, ih]
    exact Function.update_eq_self_iff.mpr (cost_dBelow_ge h v k hk).symm

lemma cost_digit_eq (hb : Bounded a A) {v h : ℕ} (hv : v < q a h) (j : ℕ) :
    digit a j v = dBelow a h v j := by
  unfold digit
  rw [← cost_dBelow_stable hb hv (max h (v + 1)) (le_max_left _ _),
    cost_dBelow_stable hb (cost_lt_q_succ hb v) (max h (v + 1)) (le_max_right _ _)]

lemma cost_digit_fun_eq (hb : Bounded a A) {v h : ℕ} (hv : v < q a h) :
    (fun j => digit a j v) = dBelow a h v :=
  funext (cost_digit_eq hb hv)

lemma cost_digit_adm (hb : Bounded a A) (v : ℕ) : Admissible a (fun j => digit a j v) := by
  rw [cost_digit_fun_eq hb (cost_lt_q_succ hb v)]
  exact cost_adm_dBelow hb _ _ (cost_lt_q_succ hb v)

lemma cost_digit_supp (hb : Bounded a A) {v h : ℕ} (hv : v < q a h) :
    SupportedBelow (fun j => digit a j v) h := by
  rw [cost_digit_fun_eq hb hv]; exact cost_dBelow_supp h v

lemma cost_digit_ge (hb : Bounded a A) {v h : ℕ} (hv : v < q a h) {j : ℕ} (hj : h ≤ j) :
    digit a j v = 0 :=
  cost_digit_supp hb hv j hj

lemma cost_value_digit (hb : Bounded a A) {v h : ℕ} (hv : v < q a h) :
    value a (fun j => digit a j v) h = v := by
  rw [cost_digit_fun_eq hb hv]; exact cost_value_dBelow hb h v hv

/-- Uniqueness: an admissible sequence supported below `h` is the digit sequence of its value. -/
lemma cost_digit_unique (hb : Bounded a A) {d : ℕ → ℕ} (hd : Admissible a d) {h : ℕ}
    (hs : SupportedBelow d h) : (fun j => digit a j (value a d h)) = d := by
  rw [cost_digit_fun_eq hb (cost_value_lt hb hd h)]; exact cost_dBelow_eq_of_supp hb hd hs

lemma cost_sum_range_supp {d : ℕ → ℕ} {h : ℕ} (hs : SupportedBelow d h) (f : ℕ → ℕ → ℕ)
    (hf : ∀ j, f j 0 = 0) : ∀ k, h ≤ k → ∑ j ∈ range k, f j (d j) = ∑ j ∈ range h, f j (d j) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [sum_range_succ, ih, hs k hk, hf, add_zero]

lemma cost_z_eq (hb : Bounded a A) {v h : ℕ} (hv : v < q a h) :
    z a v = ∑ j ∈ range h, digit a j v := by
  unfold z
  have hs := cost_digit_supp hb hv
  have hs' := cost_digit_supp hb (cost_lt_q_succ hb v)
  have e1 := cost_sum_range_supp hs (fun _ x => x) (fun _ => rfl) (max h (v + 1)) (le_max_left _ _)
  have e2 := cost_sum_range_supp hs' (fun _ x => x) (fun _ => rfl) (max h (v + 1))
    (le_max_right _ _)
  exact e2.symm.trans e1

/-- Paper: c:ostrowski-geometry. Existence and uniqueness of the Ostrowski expansion. -/
theorem cost_expansion (hb : Bounded a A) (v : ℕ) :
    Admissible a (fun j => digit a j v) ∧
    (∀ h, v < q a h →
      SupportedBelow (fun j => digit a j v) h ∧ value a (fun j => digit a j v) h = v ∧
      z a v = ∑ j ∈ range h, digit a j v) ∧
    ∀ (d : ℕ → ℕ) (h : ℕ), Admissible a d → SupportedBelow d h → value a d h = v →
      d = fun j => digit a j v := by
  refine ⟨cost_digit_adm hb v, fun h hv => ⟨cost_digit_supp hb hv, cost_value_digit hb hv,
    cost_z_eq hb hv⟩, fun d h hd hs hval => ?_⟩
  rw [← hval]; exact (cost_digit_unique hb hd hs).symm

/-- Paper: c:ostrowski-detection. The words on `[0, h)` enumerate `[0, q_h)`. -/
theorem cost_words (hb : Bounded a A) (h : ℕ) :
    Set.BijOn (fun d => value a d h) {d | Admissible a d ∧ SupportedBelow d h}
      (Set.Iio (q a h)) := by
  refine ⟨fun d hd => cost_value_lt hb hd.1 h, fun d hd d' hd' hdd => ?_, fun v hv => ?_⟩
  · simp only at hdd
    rw [← cost_dBelow_eq_of_supp hb hd.1 hd.2, ← cost_dBelow_eq_of_supp hb hd'.1 hd'.2, hdd]
  · exact ⟨dBelow a h v, ⟨cost_adm_dBelow hb h v hv, cost_dBelow_supp h v⟩,
      cost_value_dBelow hb h v hv⟩

/-! ### Truncations and prefixes -/

/-- The truncation of a digit sequence below `h`. -/
def trunc (d : ℕ → ℕ) (h : ℕ) : ℕ → ℕ := fun j => if j < h then d j else 0

lemma cost_trunc_adm (hb : Bounded a A) {d : ℕ → ℕ} (hd : Admissible a d) (h : ℕ) :
    Admissible a (trunc d h) := by
  refine ⟨?_, fun j hj => ?_⟩
  · unfold trunc; split_ifs
    · exact hd.1
    · exact hb.pos 1 le_rfl
  · obtain ⟨h1, h2⟩ := hd.2 j hj
    unfold trunc
    by_cases hjh : j < h
    · rw [ite_eq_left hjh]
      refine ⟨h1, fun hja => ?_⟩
      rw [ite_eq_left (by omega)]; exact h2 hja
    · rw [ite_eq_right hjh]
      refine ⟨Nat.zero_le _, fun hja => ?_⟩
      have := hb.pos (j + 1) (by omega); omega

lemma cost_trunc_supp (d : ℕ → ℕ) (h : ℕ) : SupportedBelow (trunc d h) h := by
  intro j hj; unfold trunc; rw [ite_eq_right (by omega)]

lemma cost_value_trunc (d : ℕ → ℕ) {h k : ℕ} (hk : k ≤ h) : value a (trunc d h) k = value a d k :=
  cost_value_congr k fun j hj => by unfold trunc; rw [ite_eq_left (by omega)]

lemma cost_prefixVal_lt (hb : Bounded a A) (h v : ℕ) : prefixVal a h v < q a h :=
  cost_value_lt hb (cost_digit_adm hb v) h

/-- The digits of the prefix value are the truncated digits. -/
lemma cost_digit_prefixVal (hb : Bounded a A) (h v j : ℕ) :
    digit a j (prefixVal a h v) = if j < h then digit a j v else 0 := by
  have hadm := cost_trunc_adm hb (cost_digit_adm hb v) h
  have := cost_digit_unique hb hadm (cost_trunc_supp _ h)
  rw [cost_value_trunc _ le_rfl] at this
  exact congrFun this j

lemma cost_prefixVal_of_lt (hb : Bounded a A) {h v : ℕ} (hv : v < q a h) : prefixVal a h v = v :=
  cost_value_digit hb hv

/-- `v = prefix_h(v) + d_h(v) q_h + (higher)`; at height `h+1`. -/
lemma cost_prefixVal_succ (h v : ℕ) :
    prefixVal a (h + 1) v = prefixVal a h v + digit a h v * q a h :=
  cost_value_succ _ h

end GelfondSarnak.PisotNumeration.COst
