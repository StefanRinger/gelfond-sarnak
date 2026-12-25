import GelfondSarnak.Pisot.TraceAddress
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.List.ReduceOption

/-!
# The carry machine of Theorem `c:trace-address`

Paper, proof of Theorem `c:trace-address`: "Synchronize address and digits by high blanks,
with coefficient zero for a blank. Put `η_i = D₁(mc_{e_i} − d_i)` and `Z = ∑_i η_i β^i`.
… Read high to low with carry `z ← βz + η`. … Guess a regular address path, retaining its last
`i₀` edges and terminal choice for `B`, and run the residue and carry tests."

Here the carry is `z ← βz + (m c_x − d)` in `ℚ(β)` (`c_x = 0` for a blank), the configuration
is `(vertex, carry, last ≤ i₀ edges)` (`Cfg`), one step is `tr`, admissible when a blank comes
before the path starts and an edge continues the path (`ok`). The value of a path splits as
`pathValue l = Tr(∑ c_{e_i} β^i) + corr(last i₀ edges)` (`value_eq`), where the correction
collects `U_e(i) − Tr(c_e β^i)` at the indices `i < i₀`. The macro step `stepSet` keeps only
configurations whose carry lies in a given set `F` ("reject departures").
`inv_foldl_stepSet`: every configuration reached after reading `ds` comes from a path `l` with
carry `m ∑ c_{e_i} β^i − Y(ds)`; `mem_foldl_stepSet`: an admissible run whose carries stay in
`F` is reached.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

open Classical

/-! ### Windows of the last `n` entries -/

/-- The last `n` entries of a list. -/
def lastN {α : Type*} (n : ℕ) (l : List α) : List α := l.drop (l.length - n)

theorem length_lastN_le {α : Type*} (n : ℕ) (l : List α) : (lastN n l).length ≤ n := by
  simp only [lastN, List.length_drop]; omega

theorem lastN_of_le {α : Type*} {n : ℕ} {l : List α} (h : l.length ≤ n) : lastN n l = l := by
  simp [lastN, Nat.sub_eq_zero_of_le h]

theorem lastN_cons_of_le {α : Type*} {n : ℕ} (a : α) {l : List α} (h : n ≤ l.length) :
    lastN n (a :: l) = lastN n l := by
  simp only [lastN, List.length_cons]
  rw [show l.length + 1 - n = (l.length - n) + 1 by omega, List.drop_succ_cons]

theorem lastN_append_lastN {α : Type*} (n : ℕ) (l : List α) (a : α) :
    lastN n (lastN n l ++ [a]) = lastN n (l ++ [a]) := by
  by_cases h : l.length ≤ n
  · rw [lastN_of_le h]
  · push Not at h
    have h1 : (lastN n l).length = n := by simp only [lastN, List.length_drop]; omega
    show (lastN n l ++ [a]).drop ((lastN n l ++ [a]).length - n) =
      (l ++ [a]).drop ((l ++ [a]).length - n)
    rw [List.length_append, List.length_append, List.length_singleton, h1,
      show n + 1 - n = 1 by omega, show l.length + 1 - n = (l.length - n) + 1 by omega,
      ← List.drop_drop, List.drop_append_of_le_length (show l.length - n ≤ l.length by omega)]
    rfl

theorem lastN_nil {α : Type*} (n : ℕ) : lastN n ([] : List α) = [] := by simp [lastN]

theorem lastN_drop {α : Type*} {n k : ℕ} {W : List α} (h : k + n ≤ W.length) :
    lastN n (W.drop k) = lastN n W := by
  simp only [lastN, List.length_drop, List.drop_drop]
  congr 1
  omega

theorem lastN_lastN_append {α : Type*} (n : ℕ) (u v : List α) :
    lastN n (lastN n u ++ v) = lastN n (u ++ v) := by
  by_cases h : u.length ≤ n
  · rw [lastN_of_le h]
  · push Not at h
    show lastN n (u.drop (u.length - n) ++ v) = _
    rw [← List.drop_append_of_le_length (show u.length - n ≤ u.length by omega),
      lastN_drop (by simp; omega)]

namespace AddressSystem

variable {L : Type} (A : AddressSystem L) {β : ℝ} (c : A.E → Fld β)

/-! ### Paths: Horner values and trace corrections -/

/-- The correction `∑_{i<|w|} (U_{e_i}(i) − Tr(c_{e_i} β^i))` of a window `w` (high first). -/
def corr : List A.E → ℚ
  | [] => 0
  | e :: w => ((A.cost e w.length : ℤ) : ℚ) -
      Algebra.trace ℚ (Fld β) (c e * gen β ^ w.length) + corr w

/-- The Horner value `∑_i c_{e_i} β^i` of a path `e_{k−1}, …, e_0`. -/
def pathC (l : List A.E) : Fld β := l.foldl (fun z e => gen β * z + c e) 0

theorem foldl_pathC (l : List A.E) (z : Fld β) :
    l.foldl (fun z e => gen β * z + c e) z = gen β ^ l.length * z + A.pathC c l := by
  induction l generalizing z with
  | nil => simp [pathC]
  | cons e l ih =>
    simp only [List.foldl_cons, pathC]
    rw [ih, ih (gen β * 0 + c e), List.length_cons, pow_succ]
    ring

theorem pathC_cons (e : A.E) (l : List A.E) :
    A.pathC c (e :: l) = c e * gen β ^ l.length + A.pathC c l := by
  show l.foldl (fun z e => gen β * z + c e) (gen β * 0 + c e) = _
  rw [foldl_pathC]
  ring

theorem pathC_append (l : List A.E) (e : A.E) :
    A.pathC c (l ++ [e]) = gen β * A.pathC c l + c e := by
  simp [pathC, List.foldl_append]

@[simp] theorem pathC_nil : A.pathC c [] = 0 := rfl

/-- The value of a path: `∑ U_{e_i}(i) = Tr(∑ c_{e_i} β^i) + corr(last i₀ edges)`, from
(c:address-trace) at the indices `i ≥ i₀`. -/
theorem value_eq {i0 : ℕ}
    (hc : ∀ e i, i0 ≤ i → ((A.cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (c e * gen β ^ i))
    (l : List A.E) :
    ((A.pathValue l : ℤ) : ℚ) =
      Algebra.trace ℚ (Fld β) (A.pathC c l) + A.corr c (lastN i0 l) := by
  induction l with
  | nil => simp [pathValue, corr, lastN_nil]
  | cons e l ih =>
    have hv : A.pathValue (e :: l) = A.cost e l.length + A.pathValue l := rfl
    rw [hv, pathC_cons, map_add]
    push_cast
    rw [ih]
    by_cases h : i0 ≤ l.length
    · rw [lastN_cons_of_le e h, hc e l.length h]
      ring
    · push Not at h
      rw [lastN_of_le (l := e :: l) (by simp; omega), lastN_of_le (by omega)]
      simp only [corr]
      ring

/-- The correction of a window of length `≤ i₀` is bounded by the sum of all `i < i₀` terms. -/
theorem abs_corr_le (w : List A.E) :
    |A.corr c w| ≤ ∑ i ∈ Finset.range w.length, ∑ e : A.E,
      |((A.cost e i : ℤ) : ℚ) - Algebra.trace ℚ (Fld β) (c e * gen β ^ i)| := by
  induction w with
  | nil => simp [corr]
  | cons e w ih =>
    simp only [corr, List.length_cons, Finset.sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    rw [add_comm]
    gcongr
    exact Finset.single_le_sum (f := fun e : A.E =>
      |((A.cost e w.length : ℤ) : ℚ) - Algebra.trace ℚ (Fld β) (c e * gen β ^ w.length)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ e)

/-! ### Configurations and steps -/

/-- A configuration: current vertex (`none` before the path starts), carry, last edges. -/
abbrev Cfg (β : ℝ) : Type := Option A.V × Fld β × List A.E

/-- The coefficient of a choice: `c_e` for an edge, `0` for a blank. -/
def cx : Option A.E → Fld β
  | none => 0
  | some e => c e

/-- One step: a blank (carry `βz − d`) or an edge `e` (carry `βz + m c_e − d`, vertex
`tgt e`, window extended and cut to `i₀`). -/
def tr (i0 m : ℕ) (cfg : A.Cfg β) (x : Option A.E) (d : ℕ) : A.Cfg β :=
  match x with
  | none => (cfg.1, gen β * cfg.2.1 - d, cfg.2.2)
  | some e => (some (A.tgt e), gen β * cfg.2.1 + m * c e - d, lastN i0 (cfg.2.2 ++ [e]))

/-- Admissibility: blanks only before the path starts; an edge continues the path. -/
def ok (cfg : A.Cfg β) : Option A.E → Prop
  | none => cfg.1 = none
  | some e => A.src e = cfg.1.getD A.start

theorem tr_carry (i0 m : ℕ) (cfg : A.Cfg β) (x : Option A.E) (d : ℕ) :
    (A.tr c i0 m cfg x d).2.1 = gen β * cfg.2.1 + ((m : Fld β) * A.cx c x - d) := by
  cases x with
  | none => simp only [tr, cx]; ring
  | some e => simp only [tr, cx]; ring

/-- The macro step: all admissible successors whose carry lies in `F`. -/
def stepSet (i0 m : ℕ) (F : Set (Fld β)) (d : ℕ) (s : Set (A.Cfg β)) : Set (A.Cfg β) :=
  {cfg' | cfg'.2.1 ∈ F ∧ ∃ cfg ∈ s, ∃ x, A.ok cfg x ∧ cfg' = A.tr c i0 m cfg x d}

/-- The initial configuration. -/
def cfg0 : A.Cfg β := (none, 0, [])

/-- The initial macro state: everything reached by zero digits (high zero padding and long
addresses). -/
def initSet (i0 m : ℕ) (F : Set (Fld β)) : Set (A.Cfg β) :=
  {cfg | ∃ n, cfg ∈ (A.stepSet c i0 m F 0)^[n] {A.cfg0}}

/-! ### Soundness invariant -/

/-- Every configuration of `s` comes from a path `l` from the start: carry
`m ∑ c_{e_i} β^i − Y`, window `lastN i₀ l`. -/
def Inv (i0 m : ℕ) (Y : Fld β) (s : Set (A.Cfg β)) : Prop :=
  ∀ cfg ∈ s, ∃ l : List A.E, A.IsPathFrom A.start l (cfg.1.getD A.start) ∧
    (cfg.1 = none → l = []) ∧ cfg.2.1 = (m : Fld β) * A.pathC c l - Y ∧ cfg.2.2 = lastN i0 l

theorem isPathFrom_append (x : A.V) (l : List A.E) (y : A.V) (e : A.E)
    (h : A.IsPathFrom x l y) (he : A.src e = y) : A.IsPathFrom x (l ++ [e]) (A.tgt e) := by
  induction l generalizing x with
  | nil =>
    have hxy : x = y := h
    subst hxy
    exact ⟨he, rfl⟩
  | cons e' l ih =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, ih _ h2⟩

theorem inv_cfg0 (i0 m : ℕ) : A.Inv c i0 m 0 {A.cfg0} := by
  intro cfg hcfg
  rw [Set.mem_singleton_iff] at hcfg
  subst hcfg
  exact ⟨[], rfl, fun _ => rfl, by simp [cfg0], (lastN_nil i0).symm⟩

theorem inv_stepSet (i0 m : ℕ) (F : Set (Fld β)) (Y : Fld β) (d : ℕ) (s : Set (A.Cfg β))
    (h : A.Inv c i0 m Y s) : A.Inv c i0 m (gen β * Y + d) (A.stepSet c i0 m F d s) := by
  rintro cfg' ⟨-, cfg, hcfg, x, hx, rfl⟩
  obtain ⟨l, hl, hnone, hz, hw⟩ := h cfg hcfg
  cases x with
  | none =>
    have hx' : cfg.1 = none := hx
    have hl0 : l = [] := hnone hx'
    refine ⟨l, hl, fun _ => hl0, ?_, hw⟩
    simp only [tr]
    rw [hz, hl0, pathC_nil]; ring
  | some e =>
    have hx' : A.src e = cfg.1.getD A.start := hx
    refine ⟨l ++ [e], A.isPathFrom_append _ _ _ e hl hx', fun h => by simp [tr] at h, ?_, ?_⟩
    · simp only [tr]
      rw [hz, pathC_append]; ring
    · simp only [tr]
      rw [hw, lastN_append_lastN]

theorem inv_initSet (i0 m : ℕ) (F : Set (Fld β)) : A.Inv c i0 m 0 (A.initSet c i0 m F) := by
  have key : ∀ n, A.Inv c i0 m 0 ((A.stepSet c i0 m F 0)^[n] {A.cfg0}) := by
    intro n
    induction n with
    | zero => exact A.inv_cfg0 c i0 m
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := A.inv_stepSet c i0 m F 0 0 _ ih
      simpa using this
  rintro cfg ⟨n, hn⟩
  exact key n cfg hn

/-- Every configuration reached after reading `ds` comes from a path, with carry
`m ∑ c_{e_i} β^i − Y(ds)`. -/
theorem inv_foldl_stepSet (i0 m : ℕ) (F : Set (Fld β)) (ds : List ℕ) :
    A.Inv c i0 m (hornerK β ds)
      (ds.foldl (fun s d => A.stepSet c i0 m F d s) (A.initSet c i0 m F)) := by
  induction ds using List.reverseRecOn with
  | nil => exact A.inv_initSet c i0 m F
  | append_singleton ds d ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hornerK_append]
    exact A.inv_stepSet c i0 m F _ d _ ih

/-! ### Completeness: admissible runs inside `F` are reached -/

/-- The vertex walk of a choice sequence: blanks before the start, then a path. -/
def Walk : Option A.V → List (Option A.E) → Prop
  | _, [] => True
  | q, none :: xs => q = none ∧ Walk none xs
  | q, some e :: xs => A.src e = q.getD A.start ∧ Walk (some (A.tgt e)) xs

/-- The run of a sequence of (choice, digit) pairs. -/
def runFrom (i0 m : ℕ) (cfg : A.Cfg β) (P : List (Option A.E × ℕ)) : A.Cfg β :=
  P.foldl (fun cfg p => A.tr c i0 m cfg p.1 p.2) cfg

theorem runFrom_cons (i0 m : ℕ) (cfg : A.Cfg β) (p : Option A.E × ℕ)
    (P : List (Option A.E × ℕ)) :
    A.runFrom c i0 m cfg (p :: P) = A.runFrom c i0 m (A.tr c i0 m cfg p.1 p.2) P := rfl

theorem runFrom_append (i0 m : ℕ) (cfg : A.Cfg β) (P Q : List (Option A.E × ℕ)) :
    A.runFrom c i0 m cfg (P ++ Q) = A.runFrom c i0 m (A.runFrom c i0 m cfg P) Q := by
  simp [runFrom, List.foldl_append]

theorem tr_fst_none (i0 m : ℕ) (cfg : A.Cfg β) (d : ℕ) :
    (A.tr c i0 m cfg none d).1 = cfg.1 := rfl

/-- An admissible run whose carries stay in `F` is reached by the macro steps. -/
theorem mem_foldl_stepSet (i0 m : ℕ) (F : Set (Fld β)) :
    ∀ (P : List (Option A.E × ℕ)) (cfg : A.Cfg β) (s : Set (A.Cfg β)), cfg ∈ s →
      A.Walk cfg.1 (P.map Prod.fst) →
      (∀ t, 1 ≤ t → t ≤ P.length → (A.runFrom c i0 m cfg (P.take t)).2.1 ∈ F) →
      A.runFrom c i0 m cfg P ∈ (P.map Prod.snd).foldl (fun s d => A.stepSet c i0 m F d s) s
  | [], cfg, s, hs, _, _ => hs
  | p :: P, cfg, s, hs, hw, hF => by
    rw [runFrom_cons, List.map_cons, List.foldl_cons]
    obtain ⟨x, d⟩ := p
    have hstep : A.tr c i0 m cfg x d ∈ A.stepSet c i0 m F d s := by
      refine ⟨?_, cfg, hs, x, ?_, rfl⟩
      · have := hF 1 le_rfl (by simp)
        simpa [runFrom] using this
      · cases x with
        | none => exact hw.1
        | some e => exact hw.1
    refine mem_foldl_stepSet i0 m F P _ _ hstep ?_ ?_
    · cases x with
      | none =>
        have h2 := hw.2
        have h1 : cfg.1 = none := hw.1
        simpa [tr, h1] using h2
      | some e => exact hw.2
    · intro t ht1 ht2
      have := hF (t + 1) (by omega) (by simp; omega)
      simpa [runFrom, List.take_succ_cons] using this

/-- The vertex after a choice sequence. -/
def walkEnd : Option A.V → List (Option A.E) → Option A.V
  | q, [] => q
  | q, none :: xs => walkEnd q xs
  | _, some e :: xs => walkEnd (some (A.tgt e)) xs

theorem runFrom_fst (i0 m : ℕ) : ∀ (cfg : A.Cfg β) (P : List (Option A.E × ℕ)),
    (A.runFrom c i0 m cfg P).1 = A.walkEnd cfg.1 (P.map Prod.fst)
  | _, [] => rfl
  | cfg, (none, d) :: P => by
    rw [runFrom_cons, runFrom_fst i0 m _ P]
    rfl
  | cfg, (some e, d) :: P => by
    rw [runFrom_cons, runFrom_fst i0 m _ P]
    rfl

theorem runFrom_window (i0 m : ℕ) : ∀ (cfg : A.Cfg β) (P : List (Option A.E × ℕ)),
    cfg.2.2.length ≤ i0 →
    (A.runFrom c i0 m cfg P).2.2 = lastN i0 (cfg.2.2 ++ (P.map Prod.fst).reduceOption)
  | cfg, [], h => by
    show cfg.2.2 = lastN i0 (cfg.2.2 ++ ([] : List (Option A.E)).reduceOption)
    rw [List.reduceOption_nil, List.append_nil, lastN_of_le h]
  | cfg, (none, d) :: P, h => by
    rw [runFrom_cons, runFrom_window i0 m (A.tr c i0 m cfg none d) P h]
    simp [tr, List.reduceOption_cons_of_none]
  | cfg, (some e, d) :: P, h => by
    rw [runFrom_cons, runFrom_window i0 m (A.tr c i0 m cfg (some e) d) P (length_lastN_le _ _)]
    simp only [tr, List.map_cons, List.reduceOption_cons_of_some]
    rw [lastN_lastN_append, List.append_assoc, List.singleton_append]

/-- Horner value of a choice sequence (blank coefficient `0`). -/
def hornerC (xs : List (Option A.E)) : Fld β := xs.foldl (fun z x => gen β * z + A.cx c x) 0

theorem runFrom_carry (i0 m : ℕ) (cfg : A.Cfg β) (P : List (Option A.E × ℕ)) :
    (A.runFrom c i0 m cfg P).2.1 = gen β ^ P.length * cfg.2.1 +
      ((m : Fld β) * A.hornerC c (P.map Prod.fst) - hornerK β (P.map Prod.snd)) := by
  induction P using List.reverseRecOn with
  | nil => simp [runFrom, hornerC]
  | append_singleton P p ih =>
    rw [runFrom_append, runFrom_cons]
    simp only [runFrom, List.foldl_nil]
    rw [tr_carry]
    simp only [runFrom] at ih
    rw [ih, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      hornerK_append, List.length_append, List.length_singleton, pow_succ]
    simp only [hornerC, List.foldl_append, List.foldl_cons, List.foldl_nil]
    ring

theorem hornerC_blanks_path (a : ℕ) (l : List A.E) :
    A.hornerC c (List.replicate a none ++ l.map some) = A.pathC c l := by
  have h0 : ∀ a : ℕ, (List.replicate a (none : Option A.E)).foldl
      (fun z x => gen β * z + A.cx c x) 0 = 0 := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => rw [List.replicate_succ', List.foldl_append, ih]; simp [cx]
  rw [hornerC, List.foldl_append, h0, List.foldl_map]
  rfl

theorem hornerK_zeros_append (Z : ℕ) (ds : List ℕ) :
    hornerK β (List.replicate Z 0 ++ ds) = hornerK β ds := by
  have h0 : ∀ Z : ℕ, (List.replicate Z 0).foldl
      (fun (a : Fld β) (d : ℕ) => gen β * a + (d : Fld β)) 0 = 0 := by
    intro Z
    induction Z with
    | zero => rfl
    | succ Z ih => rw [List.replicate_succ', List.foldl_append, ih]; simp
  rw [hornerK, List.foldl_append, h0]
  rfl

theorem walkEnd_path : ∀ (l : List A.E) (q : Option A.V) (y : A.V),
    A.IsPathFrom (q.getD A.start) l y → (A.walkEnd q (l.map some)).getD A.start = y
  | [], _, _, h => h
  | e :: l, _, y, h => walkEnd_path l (some (A.tgt e)) y h.2

theorem walkEnd_blanks (a : ℕ) (q : Option A.V) (xs : List (Option A.E)) :
    A.walkEnd q (List.replicate a none ++ xs) = A.walkEnd q xs := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ, List.cons_append]; exact ih

theorem walk_append : ∀ (q : Option A.V) (xs ys : List (Option A.E)),
    A.Walk q (xs ++ ys) → A.Walk q xs ∧ A.Walk (A.walkEnd q xs) ys
  | q, [], ys, h => ⟨trivial, h⟩
  | q, none :: xs, ys, h => by
    obtain ⟨h1, h2⟩ := h
    subst h1
    obtain ⟨h3, h4⟩ := walk_append none xs ys h2
    exact ⟨⟨rfl, h3⟩, h4⟩
  | q, some e :: xs, ys, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := walk_append _ xs ys h2
    exact ⟨⟨h1, h3⟩, h4⟩

theorem walk_blanks_path (l : List A.E) (y : A.V) (h : A.IsPathFrom A.start l y) (a : ℕ) :
    A.Walk none (List.replicate a none ++ l.map some) := by
  induction a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    suffices ∀ (l : List A.E) (x : A.V) (q : Option A.V), q.getD A.start = x →
        A.IsPathFrom x l y → A.Walk q (l.map some) by
      exact this l A.start none rfl h
    intro l
    induction l with
    | nil => intros; trivial
    | cons e l ih =>
      intro x q hq hp
      obtain ⟨h1, h2⟩ := hp
      exact ⟨by rw [h1, hq], ih _ _ rfl h2⟩
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨rfl, ih⟩

end AddressSystem

end

end GelfondSarnak.Pisot
