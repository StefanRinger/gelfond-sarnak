import GelfondSarnak.PisotNumeration.CTorEndo

/-!
# Codings at finite levels (Paper, Lemma `c:solenoid-code`, (c:code-formula))

* coordinate vectors of `ℤ[β]` elements (`ctorVec`), their physical values and conjugates;
* monotonicity of legality and caps in the starting cap;
* the remainder identity `r_{h−j} = β^j r_h − val(e_{h−1} ⋯ e_{h−j}) ∈ [0, cap]`
  (`CTorCoding.rem_at`);
* compatibility with `A p_{h+1} = p_h`: restriction of codings (`CTorCoding.restrict`); the
  stable coordinates stay bounded since `|σ(β)| C + ⌊β⌋ = C` for `C = ⌊β⌋/(1 − |σ(β)|)`;
* actual inputs `x ≥ 0` code `p_h(x)` (`ctorTor_coding_input`);
* uniqueness: a word whose partial remainders lie in `[0,1]` is the greedy word of `r` as long
  as no greedy remainder `T^j r`, `1 ≤ j ≤ n`, vanishes (`ctorTor_word_eq_dg`);
* `ctor_code_statement`: `CTorCodeStatement β`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### Coordinate vectors -/

theorem ctorVec_ofCoords (c : Fin (dimP β) → ℤ) : ctorVec β (ofCoords β c) = fun k => (c k : ℝ) := by
  funext k; simp [ctorVec, calg_repr_ofCoords]

theorem ctorTor_hornerK_coords (w : List ℕ) :
    ∃ c : Fin (dimP β) → ℤ, ofCoords β c = hornerK β w := by
  obtain ⟨c, hc⟩ := exists_int_coords (β := β) (hornerR_mem_adjoin β w)
  refine ⟨c, Subtype.val_injective ?_⟩
  show ((ofCoords β c : Fld β) : ℝ) = ((hornerK β w : Fld β) : ℝ)
  rw [coe_ofCoords, coe_hornerK, ← hc]

theorem ctorTor_vec_hornerK (w : List ℕ) :
    ∃ c : Fin (dimP β) → ℤ, ctorVec β (hornerK β w) = fun k => (c k : ℝ) := by
  obtain ⟨c, hc⟩ := ctorTor_hornerK_coords (β := β) w
  exact ⟨c, by rw [← hc, ctorVec_ofCoords]⟩

theorem ctorTor_phys_vec_hornerK (w : List ℕ) : phys β (ctorVec β (hornerK β w)) = hornerR β w := by
  obtain ⟨c, hc⟩ := ctorTor_hornerK_coords (β := β) w
  rw [← hc, ctorVec_ofCoords, phys_intVec, ← coe_ofCoords, hc, coe_hornerK]

theorem ctorTor_conjF_vec_hornerK (σ : Emb β) (w : List ℕ) :
    conjF β σ (ctorVec β (hornerK β w)) = σ (hornerK β w) := by
  obtain ⟨c, hc⟩ := ctorTor_hornerK_coords (β := β) w
  rw [← hc, ctorVec_ofCoords, conjF_intVec]

theorem ctorTor_phys_Amul_iter (j : ℕ) (l : Fin (dimP β) → ℝ) :
    phys β (Amul^[j] l) = β ^ j * phys β l := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', phys_Amul, ih, pow_succ]; ring

theorem ctorTor_conjF_Amul_iter (σ : Emb β) (j : ℕ) (l : Fin (dimP β) → ℝ) :
    conjF β σ (Amul^[j] l) = σ (gen β) ^ j * conjF β σ l := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', conjF_Amul, ih, pow_succ]; ring

theorem ctorTor_Amul_iter_intVec (j : ℕ) (c : Fin (dimP β) → ℤ) :
    ∃ c' : Fin (dimP β) → ℤ, Amul^[j] (fun k => (c k : ℝ)) = fun k => (c' k : ℝ) := by
  induction j generalizing c with
  | zero => exact ⟨c, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply, Amul_intCast]
    exact ih _

theorem ctorTor_Amul_iter_add (j : ℕ) (l m : Fin (dimP β) → ℝ) :
    Amul^[j] (l + m) = Amul^[j] l + Amul^[j] m := by
  induction j generalizing l m with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Amul_add, ih, Function.iterate_succ_apply,
      Function.iterate_succ_apply]

theorem CTorCoding.phys_liftAt {q : CTorV β} {n : ℕ} (κ : CTorCoding β q n) (j : ℕ) :
    phys β (κ.liftAt j) = β ^ j * phys β κ.lift + hornerR β (κ.word.take j) := by
  rw [CTorCoding.liftAt, phys_add, ctorTor_phys_Amul_iter, ctorTor_phys_vec_hornerK]

theorem CTorCoding.conjF_liftAt {q : CTorV β} {n : ℕ} (κ : CTorCoding β q n) (σ : Emb β)
    (j : ℕ) : conjF β σ (κ.liftAt j) =
      σ (gen β) ^ j * conjF β σ κ.lift + σ (hornerK β (κ.word.take j)) := by
  rw [CTorCoding.liftAt, conjF_add, ctorTor_conjF_Amul_iter, ctorTor_conjF_vec_hornerK]

theorem CTorCoding.proj_liftAt {q : CTorV β} {n : ℕ} (κ : CTorCoding β q n) (j : ℕ) :
    ctorProj (κ.liftAt j) = (ctorA β)^[j] q := by
  obtain ⟨c, hc⟩ := ctorTor_vec_hornerK (β := β) (κ.word.take j)
  rw [CTorCoding.liftAt, hc, ctorProj_add_intVec, ← ctorA_iterate_proj, κ.proj_lift]

/-! ### Monotonicity in the cap -/

omit [Fact (IsIntegral ℤ β)] in
theorem ctorTor_capStep_mono (hβ : 0 ≤ β) {c c' : ℝ} (h : c ≤ c') (j : ℕ) :
    capStep β c j ≤ capStep β c' j :=
  min_le_min le_rfl (by nlinarith)

omit [Fact (IsIntegral ℤ β)] in
theorem ctorTor_legalFrom_mono (hβ : 0 ≤ β) :
    ∀ (w : List ℕ) (c c' : ℝ), c ≤ c' → LegalFrom β c w → LegalFrom β c' w
  | [], _, _, _, _ => trivial
  | j :: w, c, c', h, hw => ⟨lt_of_lt_of_le hw.1 (by nlinarith),
      ctorTor_legalFrom_mono hβ w _ _ (ctorTor_capStep_mono hβ h j) hw.2⟩

omit [Fact (IsIntegral ℤ β)] in
theorem ctorTor_capAfter_mono (hβ : 0 ≤ β) :
    ∀ (w : List ℕ) (c c' : ℝ), c ≤ c' → capAfter β c w ≤ capAfter β c' w
  | [], _, _, h => h
  | j :: w, c, c', h => by
    rw [capAfter_cons, capAfter_cons]
    exact ctorTor_capAfter_mono hβ w _ _ (ctorTor_capStep_mono hβ h j)

omit [Fact (IsIntegral ℤ β)] in
theorem ctorTor_capAfter_le_one (_hβ : 0 ≤ β) {w : List ℕ} (hw : Legal β w) :
    capAfter β 1 w ≤ 1 :=
  (capAfter_mem w 1 one_pos le_rfl hw).2

/-! ### The remainder identity -/

/-- Paper: c:solenoid-code, remainder identity: `r_{h−j} = β^j r_h − val(e_{h−1} ⋯ e_{h−j})`,
and `0 ≤ r_{h−j} ≤ cap`. -/
theorem CTorCoding.rem_at (hβ : 0 < β) {q : CTorV β} {n : ℕ} (κ : CTorCoding β q n) {j : ℕ}
    (hj : j ≤ n) :
    -phys β (κ.liftAt j) = β ^ j * -phys β κ.lift - hornerR β (κ.word.take j) ∧
      0 ≤ -phys β (κ.liftAt j) ∧ -phys β (κ.liftAt j) ≤ capAfter β 1 (κ.word.take j) := by
  have hid : -phys β (κ.liftAt j) = β ^ j * -phys β κ.lift - hornerR β (κ.word.take j) := by
    rw [κ.phys_liftAt]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  set u := κ.word.take j
  set v := κ.word.drop j
  have huv : κ.word = u ++ v := (List.take_append_drop j κ.word).symm
  have hvlen : v.length = n - j := by simp [v, κ.length_word]
  have hpn : 0 < β ^ (n - j) := pow_pos hβ _
  have hlegal := κ.legal_word
  rw [huv, Legal, legalFrom_append] at hlegal
  have hrem := κ.rem_nonneg
  have hcap := κ.rem_le_cap
  rw [huv, hornerR_append', hvlen] at hrem hcap
  rw [capAfter_append] at hcap
  have hkey : β ^ (n - j) * (β ^ j * -phys β κ.lift - hornerR β u) =
      β ^ n * -phys β κ.lift - (hornerR β u * β ^ (n - j) + hornerR β v) + hornerR β v := by
    rw [show β ^ n = β ^ (n - j) * β ^ j by rw [← pow_add, Nat.sub_add_cancel hj]]
    ring
  have hle := hornerR_add_capAfter_le hβ.le v _ hlegal.2
  rw [hvlen] at hle
  have hv0 := hornerR_nonneg hβ.le v
  constructor
  · by_contra hneg
    push Not at hneg
    have : β ^ (n - j) * (β ^ j * -phys β κ.lift - hornerR β u) < 0 :=
      mul_neg_of_pos_of_neg hpn hneg
    linarith
  · by_contra hgt
    push Not at hgt
    have : β ^ (n - j) * capAfter β 1 u < β ^ (n - j) * (β ^ j * -phys β κ.lift - hornerR β u) :=
      mul_lt_mul_of_pos_left hgt hpn
    linarith

/-! ### Restriction of codings -/

theorem ctorTor_foldl_shift (γ : ℂ) : ∀ (u : List ℕ) (a : ℂ),
    u.foldl (fun (b : ℂ) (d : ℕ) => γ * b + (d : ℂ)) a =
      γ ^ u.length * a + u.foldl (fun (b : ℂ) (d : ℕ) => γ * b + (d : ℂ)) 0
  | [], a => by simp
  | d :: u, a => by
    simp only [List.foldl_cons, List.length_cons]
    rw [ctorTor_foldl_shift γ u, ctorTor_foldl_shift γ u (γ * 0 + d)]
    ring

theorem ctorTor_conj_step {γ : ℂ} (hγ : ‖γ‖ < 1) {q : ℕ} : ∀ (u : List ℕ) (z : ℂ),
    (∀ d ∈ u, d ≤ q) → ‖z‖ ≤ q * (1 - ‖γ‖)⁻¹ →
    ‖γ ^ u.length * z + u.foldl (fun (b : ℂ) (d : ℕ) => γ * b + (d : ℂ)) 0‖ ≤ q * (1 - ‖γ‖)⁻¹
  | [], z, _, hz => by simpa using hz
  | d :: u, z, hu, hz => by
    have h1 : γ ^ (d :: u).length * z + (d :: u).foldl (fun (b : ℂ) (d : ℕ) => γ * b + (d : ℂ)) 0
        = γ ^ u.length * (γ * z + d) + u.foldl (fun (b : ℂ) (d : ℕ) => γ * b + (d : ℂ)) 0 := by
      simp only [List.foldl_cons, List.length_cons, mul_zero, zero_add]
      rw [ctorTor_foldl_shift γ u (d : ℂ)]
      ring
    rw [h1]
    refine ctorTor_conj_step hγ u _ (fun e he => hu e (List.mem_cons_of_mem _ he)) ?_
    have h1γ : 0 < 1 - ‖γ‖ := by linarith
    have hd : (d : ℝ) ≤ q := by exact_mod_cast hu d List.mem_cons_self
    calc ‖γ * z + d‖ ≤ ‖γ‖ * ‖z‖ + d := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ ‖γ‖ * (q * (1 - ‖γ‖)⁻¹) + q := by gcongr
      _ = q * (1 - ‖γ‖)⁻¹ := by field_simp; ring

omit [Fact (IsIntegral ℤ β)] in
theorem ctorTor_legal_digit_le (hβ : 0 < β) {w : List ℕ} (hw : Legal β w) :
    ∀ d ∈ w, d ≤ ⌊β⌋₊ := fun d hd =>
  Nat.le_floor (legalFrom_digit_lt hβ w 1 one_pos le_rfl hw d hd).le

/-- Paper: c:solenoid-code, compatibility `A p_{h+1} = p_h`: a coding of depth `j + n` of `q`
restricts to a coding of depth `n` of `A^j q` with the lift at the cut `j` below. -/
theorem CTorCoding.restrict (hP : IsPisot β) {q : CTorV β} {j n : ℕ}
    (κ : CTorCoding β q (j + n)) :
    ∃ κ' : CTorCoding β ((ctorA β)^[j] q) n, κ'.lift = κ.liftAt j ∧ κ'.word = κ.word.drop j := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨hid, h0, hcap⟩ := κ.rem_at hβ0 (j := j) (by omega)
  have hlegal := κ.legal_word
  rw [← List.take_append_drop j κ.word, Legal, legalFrom_append] at hlegal
  have hcap1 : capAfter β 1 (κ.word.take j) ≤ 1 := ctorTor_capAfter_le_one hβ0.le hlegal.1
  refine ⟨{
    lift := κ.liftAt j
    proj_lift := κ.proj_liftAt j
    phys_nonpos := by linarith
    neg_phys_le_one := hcap.trans hcap1
    conj_le := fun σ hσ => by
      rw [κ.conjF_liftAt, emb_hornerK]
      have hlen : (κ.word.take j).length = j := List.length_take_of_le
        (show j ≤ κ.word.length by rw [κ.length_word]; omega)
      have := ctorTor_conj_step (norm_emb_gen_lt_one hP σ hσ) (κ.word.take j) _
        (fun d hd => ctorTor_legal_digit_le hβ0 (κ.legal_word) d (List.mem_of_mem_take hd))
        (κ.conj_le σ hσ)
      rwa [hlen] at this
    word := κ.word.drop j
    length_word := by simp [κ.length_word]
    legal_word := ctorTor_legalFrom_mono hβ0.le _ _ _ hcap1 hlegal.2
    rem_nonneg := by
      have h := κ.rem_nonneg
      rw [hid]
      have hsplit := hornerR_append' β (κ.word.take j) (κ.word.drop j)
      rw [List.take_append_drop] at hsplit
      have hlen : (κ.word.drop j).length = n := by simp [κ.length_word]
      rw [hsplit, hlen] at h
      have : β ^ (j + n) = β ^ n * β ^ j := by rw [← pow_add, add_comm]
      rw [this] at h
      nlinarith
    rem_le_cap := by
      have h := κ.rem_le_cap
      rw [hid]
      have hsplit := hornerR_append' β (κ.word.take j) (κ.word.drop j)
      rw [List.take_append_drop] at hsplit
      have hlen : (κ.word.drop j).length = n := by simp [κ.length_word]
      rw [hsplit, hlen] at h
      rw [← List.take_append_drop j κ.word, capAfter_append, List.take_append_drop] at h
      have : β ^ (j + n) = β ^ n * β ^ j := by rw [← pow_add, add_comm]
      rw [this] at h
      have hmono := ctorTor_capAfter_mono hβ0.le (κ.word.drop j) _ _ hcap1
      nlinarith }, rfl, rfl⟩

/-! ### Uniqueness of codings -/

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:solenoid-code (uniqueness away from the cuts). A word whose partial remainders
`β^j r − val(u_{<j})` lie in `[0,1]` is the greedy word of `r ∈ [0,1)` provided no greedy
remainder `T^j r` (`1 ≤ j ≤ |u|`) vanishes. -/
theorem ctorTor_word_eq_dg (hβ : 0 < β) : ∀ (u : List ℕ) (r : ℝ), 0 ≤ r → r < 1 →
    (∀ j, j ≤ u.length → 0 ≤ β ^ j * r - hornerR β (u.take j) ∧
      β ^ j * r - hornerR β (u.take j) ≤ 1) →
    (∀ j, 1 ≤ j → j ≤ u.length → (betaMap β)^[j] r ≠ 0) →
    u = (List.range u.length).map (dg β r)
  | [], _, _, _, _, _ => rfl
  | d :: u, r, hr0, hr1, hpart, hT => by
    have h1 := hpart 1 (by simp)
    simp only [pow_one, List.take_succ_cons, List.take_zero] at h1
    have hd : hornerR β [d] = d := by simp [hornerR]
    rw [hd] at h1
    have hlt : β * r - d < 1 := by
      rcases h1.2.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hT 1 le_rfl (by simp)
        have : β * r = (d : ℝ) + 1 := by linarith
        simp only [Function.iterate_one, betaMap, this]
        rw [show ((d : ℝ) + 1) = ((d + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
        simp
    have hfl : ⌊β * r⌋₊ = d := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
    have hT1 : betaMap β r = β * r - d := by
      have := mul_eq_floor_add_betaMap hβ.le hr0
      rw [hfl] at this
      linarith
    have ih := ctorTor_word_eq_dg hβ u (betaMap β r) (betaMap_nonneg β r) (betaMap_lt_one β r)
      (fun j hj => by
        have h := hpart (j + 1) (by simp; omega)
        rw [List.take_succ_cons, hornerR_cons, List.length_take_of_le hj, pow_succ] at h
        rw [hT1]
        constructor <;> nlinarith [h.1, h.2])
      (fun j hj1 hj2 => by
        have := hT (j + 1) (by omega) (by simp; omega)
        rwa [Function.iterate_succ_apply] at this)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine List.cons_eq_cons.2 ⟨hfl.symm, ?_⟩
    conv_lhs => rw [ih]
    refine List.map_congr_left fun k _ => ?_
    simp [dg_succ]

/-- Uniqueness for codings: the word of a coding is the greedy word of `r_h` if `r_h < 1` and no
greedy remainder vanishes. -/
theorem CTorCoding.word_eq_dg (hβ : 0 < β) {q : CTorV β} {n : ℕ} (κ : CTorCoding β q n)
    (hr1 : -phys β κ.lift < 1)
    (hT : ∀ j, 1 ≤ j → j ≤ n → (betaMap β)^[j] (-phys β κ.lift) ≠ 0) :
    κ.word = (List.range n).map (dg β (-phys β κ.lift)) := by
  have h := ctorTor_word_eq_dg hβ κ.word (-phys β κ.lift) (by linarith [κ.phys_nonpos]) hr1
    (fun j hj => by
      have hjn : j ≤ n := by rw [← κ.length_word]; exact hj
      obtain ⟨hid, h0, hcap⟩ := κ.rem_at hβ hjn
      have hlegal := κ.legal_word
      rw [← List.take_append_drop j κ.word, Legal, legalFrom_append] at hlegal
      have := ctorTor_capAfter_le_one hβ.le hlegal.1
      rw [← hid]
      exact ⟨h0, hcap.trans this⟩)
    (fun j h1 h2 => hT j h1 (by rw [← κ.length_word]; exact h2))
  rwa [κ.length_word] at h

/-! ### Actual inputs -/

/-- Paper: c:solenoid-code. An actual input `x ≥ 0` codes `p_h(x)`: its greedy word on the
places `h − 1, …, h − n` with lifts `(−r_{h−j}(x), y_{h−j}(x))`. -/
theorem ctorTor_coding_input (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) {h n : ℕ} (hn : n ≤ h) :
    ∃ κ : CTorCoding β (ctorProj (physPoint β (-(x / β ^ h)))) n,
      κ.word = (List.range n).map (fun j => digitAt β x (h - 1 - j)) ∧
      ∀ j, j ≤ n → phys β (κ.liftAt j) = -rh β x (h - j) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨c, hco, hphys, hconj⟩ := exists_lift (β := β) x h
  obtain ⟨hs0, hs1⟩ := rh_mem hβ hx h
  set s := rh β x h with hs
  set w := (List.range n).map fun j => ⌊β * (betaMap β)^[j] s⌋₊ with hw
  have hpow := pow_mul_eq_horner_add hβ0.le hs0 hs1 n
  rw [← hw] at hpow
  have hlift : -phys β (physPoint β (-(x / β ^ h)) + fun k => (c k : ℝ)) = s := by
    rw [hphys]; ring
  set κ : CTorCoding β (ctorProj (physPoint β (-(x / β ^ h)))) n := {
    lift := physPoint β (-(x / β ^ h)) + fun k => (c k : ℝ)
    proj_lift := ctorProj_add_intVec _ _
    phys_nonpos := by linarith
    neg_phys_le_one := by rw [hlift]; exact hs1.le
    conj_le := fun σ hσ => by
      rw [hconj σ hσ]
      exact norm_emb_hornerK_le hP σ hσ (highDigits_le hβ hx h)
    word := w
    length_word := by simp [hw]
    legal_word := legalFrom_greedy hβ n s 1 hs0 hs1 le_rfl
    rem_nonneg := by
      rw [hlift]
      have := (iterate_betaMap_mem (β := β) hs0 hs1 n).1
      linarith
    rem_le_cap := by
      rw [hlift]
      have := iterate_lt_capAfter hβ n s 1 hs0 hs1 le_rfl
      rw [← hw] at this
      linarith } with hκ
  refine ⟨κ, ?_, fun j hj => ?_⟩
  · show w = _
    rw [hw]
    refine List.map_congr_left fun j hj => ?_
    have hjn := List.mem_range.1 hj
    set K := topIdx β x h with hK
    have hKx : x < β ^ (K + 1) := lt_pow_topIdx hβ x h
    have hhK : h ≤ K := le_max_left _ _
    rw [← digitAt_eq hβ hx (show h - 1 - j ≤ K by omega) hKx, hs, rh_eq_iterate hβ hx,
      ← Function.iterate_add_apply]
    congr 3
    omega
  · rw [κ.phys_liftAt]
    show β ^ j * phys β (physPoint β (-(x / β ^ h)) + fun k => (c k : ℝ)) +
      hornerR β (w.take j) = -rh β x (h - j)
    have hpj := pow_mul_eq_horner_add hβ0.le hs0 hs1 j
    have htake : w.take j = (List.range j).map fun j => ⌊β * (betaMap β)^[j] s⌋₊ := by
      rw [hw, ← List.map_take, List.take_range, min_eq_left hj]
    rw [htake, hphys, rh_sub hβ hx (show j ≤ h by omega), ← hs]
    linarith

/-- Paper: c:solenoid-code (finite-level part). `CTorCodeStatement β`. -/
theorem ctor_code_statement (hP : IsPisot β) : CTorCodeStatement β := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  refine ⟨fun x hx h n hn => ctorTor_coding_input hP hx hn, fun q j n κ => κ.restrict hP,
    fun q n κ j hj => κ.rem_at hβ0 hj⟩

end GelfondSarnak.PisotNumeration
