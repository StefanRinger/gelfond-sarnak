import GelfondSarnak.Barge.Wfin
import GelfondSarnak.Barge.DecProto

/-!
# Barge's analysis of the `β`-substitution, basic part (Barge, ETDS 2018, §2, §4)

Notation (Barge, §2/§4): the caps `caps β = {z¹ = 1, z², …}` are the orbit of `1` under the
left-continuous `β`-transformation `bTm` (`z^{i+1} = bTm zⁱ`). `β` is a *simple Parry number* iff
`β c ∈ ℤ` for some cap `c` (then the orbit returns to `1`); otherwise (`NonSimple`, Barge's `m > 0`)
`bTm = T_β` on caps and the orbit is preperiodic with periodic part `IsPer`. The prototile ending
at `z` is `typeE z` (`τ₋`), the one starting at `z` is `typeS z` (`τ₊`, `typeS 0 = b0 = τ₁`).
`Tz c` and `T0z c` are Barge's tilings `T_i` and `T_i⁰` for the periodic cap `c = z^{m+i}`.

Simple Parry: the initial letter map is eventually constant and the terminal one is injective
(`iec_barge`, `tinj_barge`, Barge, proof of Theorem 18). Non-simple: Barge's Lemmas 1–3,
Proposition `not asymptotic`, Corollaries, Lemma `initial stability` (`dis_barge`) and Lemma
`eventually` (`fp_barge`, `lp_barge`), all assuming that rank one fails.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot TSubst Filter Topology

noncomputable section

/-- The left-continuous `β`-transformation on caps. -/
def bTm (β c : ℝ) : ℝ := β * c - ⌈β * c⌉ + 1

/-- `β` is not a simple Parry number. -/
def NonSimple (β : ℝ) : Prop := ∀ c ∈ caps β, ∀ n : ℤ, β * c ≠ n

/-- Periodic caps. -/
def IsPer (β c : ℝ) : Prop := c ∈ caps β ∧ ∃ n : ℕ, 0 < n ∧ (bTm β)^[n] c = c

variable {β : ℝ} [Fact (IsIntegral ℤ β)] (hP : IsPisot β)

/-- The prototile starting at `x`. -/
def typeS (x : ℝ) : BT hP := if h : ∃ k : BT hP, bl hP k = x then h.choose else b0 hP

/-- The prototile ending at `x`. -/
def typeE (x : ℝ) : BT hP := if h : ∃ k : BT hP, br hP k = x then h.choose else b0 hP


/-! ### Auxiliary lemmas on `bTm`, `typeS`, `typeE` -/

omit [Fact (IsIntegral ℤ β)] in
theorem bTm_pos (c : ℝ) : 0 < bTm β c := by
  unfold bTm; linarith [Int.ceil_lt_add_one (β * c)]

omit [Fact (IsIntegral ℤ β)] in
theorem bTm_le_one (c : ℝ) : bTm β c ≤ 1 := by
  unfold bTm; linarith [Int.le_ceil (β * c)]

omit [Fact (IsIntegral ℤ β)] in
theorem bTm_eq_one_iff (c : ℝ) : bTm β c = 1 ↔ ∃ n : ℤ, β * c = n := by
  constructor
  · intro h
    refine ⟨⌈β * c⌉, ?_⟩
    unfold bTm at h; linarith
  · rintro ⟨n, hn⟩
    unfold bTm; rw [hn, Int.ceil_intCast]; ring

omit [Fact (IsIntegral ℤ β)] in
theorem fract_eq_bTm {c : ℝ} (h : ∀ n : ℤ, β * c ≠ n) : Int.fract (β * c) = bTm β c := by
  have hfl : (⌊β * c⌋ : ℝ) < β * c := by
    rcases (Int.floor_le (β * c)).lt_or_eq with h' | h'
    · exact h'
    · exact absurd h'.symm (h _)
  have hce : ⌈β * c⌉ = ⌊β * c⌋ + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · linarith
    · linarith [Int.lt_floor_add_one (β * c)]
  unfold bTm
  rw [hce, Int.fract]
  push_cast; ring

include hP in
/-- The orbit of a cap stays in the caps. -/
theorem bTm_mem_caps' {c : ℝ} (hc : c ∈ caps β) : bTm β c ∈ caps β := by
  have hβ := beta_pos hP
  have hc0 := (caps_mem hc).1
  have hpos : 0 < β * c := mul_pos hβ hc0
  have hceil : 0 < ⌈β * c⌉ := Int.ceil_pos.mpr hpos
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = ⌈β * c⌉ - 1 := ⟨(⌈β * c⌉ - 1).toNat, by omega⟩
  have hjr : (j : ℝ) = (⌈β * c⌉ : ℝ) - 1 := by exact_mod_cast hj
  have hjlt : (j : ℝ) < β * c := by rw [hjr]; linarith [Int.ceil_lt_add_one (β * c)]
  have hmem := capAfter_mem_caps hc (u := [j]) ⟨hjlt, trivial⟩
  have e : capAfter β c [j] = bTm β c := by
    show min 1 (β * c - j) = _
    rw [min_eq_right]
    · unfold bTm; rw [hjr]; ring
    · have := bTm_le_one (β := β) c
      unfold bTm at this; rw [hjr]; linarith
  rwa [e] at hmem

omit [Fact (IsIntegral ℤ β)] in
theorem orbit_capAfter : ∀ (w : List ℕ) (c : ℝ), (∃ n : ℕ, (bTm β)^[n] 1 = c) →
    LegalFrom β c w → ∃ n : ℕ, (bTm β)^[n] 1 = capAfter β c w
  | [], _, h, _ => h
  | j :: w, c, ⟨n, hn⟩, hl => by
      obtain ⟨hj, hw⟩ := hl
      rw [capAfter_cons]
      apply orbit_capAfter w _ _ hw
      have hjc : (j : ℤ) < ⌈β * c⌉ := by
        have : (j : ℝ) < ⌈β * c⌉ := lt_of_lt_of_le hj (Int.le_ceil _)
        exact_mod_cast this
      have hcl := Int.ceil_lt_add_one (β * c)
      rcases eq_or_lt_of_le (show (j : ℤ) + 1 ≤ ⌈β * c⌉ by omega) with h | h
      · refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply', hn]
        have h' : ((j : ℝ)) + 1 = (⌈β * c⌉ : ℝ) := by exact_mod_cast h
        have hle := Int.le_ceil (β * c)
        unfold capStep
        rw [min_eq_right]
        · unfold bTm; linarith
        · linarith
      · refine ⟨0, ?_⟩
        have h' : ((j : ℝ)) + 2 ≤ (⌈β * c⌉ : ℝ) := by
          have : (j : ℤ) + 2 ≤ ⌈β * c⌉ := by omega
          exact_mod_cast this
        unfold capStep
        rw [min_eq_left (by linarith)]
        rfl

/-- Exists a prototile starting at a partition point `< 1`. -/
theorem exists_bl_eq {x : ℝ} (hx : x = 0 ∨ (x ∈ caps β ∧ x < 1)) : ∃ k : BT hP, bl hP k = x := by
  have hmem : x ∈ bpts hP := (mem_bpts hP).mpr (hx.imp id (fun h => h.1))
  obtain ⟨i, hi⟩ := exists_bs_eq hP hmem
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
  · exact ⟨k, hi⟩
  · exfalso
    rw [bs_last] at hi
    rcases hx with h | h
    · linarith
    · linarith [h.2]

theorem exists_br_eq {x : ℝ} (hx : x ∈ caps β) : ∃ k : BT hP, br hP k = x := by
  have hmem : x ∈ bpts hP := (mem_bpts hP).mpr (Or.inr hx)
  obtain ⟨i, hi⟩ := exists_bs_eq hP hmem
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · exfalso
    rw [bs_zero] at hi
    exact zero_not_mem_caps (hi ▸ hx)
  · exact ⟨k, hi⟩

theorem bl_injective : Function.Injective (bl hP) := (bl_strictMono hP).injective

theorem br_injective : Function.Injective (br hP) := fun _ _ h =>
  Fin.succ_injective _ ((bs_strictMono hP).injective h)

theorem br_mem_caps (k : BT hP) : br hP k ∈ caps β := by
  rcases (mem_bpts hP).mp (bs_mem hP k.succ) with h | h
  · exfalso; have := br_pos hP k; unfold br at this; linarith
  · exact h

theorem bl_mem (k : BT hP) : bl hP k = 0 ∨ (bl hP k ∈ caps β ∧ bl hP k < 1) := by
  rcases (mem_bpts hP).mp (bs_mem hP k.castSucc) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, bl_lt_one hP k⟩

theorem bl_b0 : bl hP (b0 hP) = 0 := bl_zero' hP _

theorem bl_typeS {x : ℝ} (hx : x = 0 ∨ (x ∈ caps β ∧ x < 1)) : bl hP (typeS hP x) = x := by
  unfold typeS
  rw [dite_eq_left (exists_bl_eq hP hx)]
  exact (exists_bl_eq hP hx).choose_spec

theorem br_typeE {x : ℝ} (hx : x ∈ caps β) : br hP (typeE hP x) = x := by
  unfold typeE
  rw [dite_eq_left (exists_br_eq hP hx)]
  exact (exists_br_eq hP hx).choose_spec

theorem typeS_bl (k : BT hP) : typeS hP (bl hP k) = k :=
  bl_injective hP (bl_typeS hP (bl_mem hP k))

theorem typeE_br (k : BT hP) : typeE hP (br hP k) = k :=
  br_injective hP (br_typeE hP (br_mem_caps hP k))

theorem caps_eq_orbit {c : ℝ} (hc : c ∈ caps β) : ∃ n : ℕ, (bTm β)^[n] 1 = c := by
  obtain ⟨w, hw, rfl⟩ := hc
  exact orbit_capAfter w 1 ⟨0, rfl⟩ hw

theorem head_eq_of_map {α γ : Type} (l : List α) (L : List (γ × α)) (hl : l = L.map Prod.snd)
    (h : l ≠ []) (hL : 0 < L.length) : l.head h = (L[0]'hL).2 := by
  subst hl
  rw [List.head_eq_getElem, List.getElem_map]

theorem getLast_eq_of_map {α γ : Type} (l : List α) (L : List (γ × α)) (hl : l = L.map Prod.snd)
    (h : l ≠ []) (hL : L ≠ []) : l.getLast h = (L.getLast hL).2 := by
  subst hl
  rw [List.getLast_map]

theorem firstL_barge (k : BT hP) :
    firstL (S := bargeSubst hP) k = typeS hP (Int.fract (β * bl hP k)) := by
  obtain ⟨hne, -, hst, -⟩ :=
    qPairs_props hP (qV_mul_bl hP k) (qV_mul_br hP k) (mul_bl_lt_mul_br hP k)
  set L := qPairs hP (β * bl hP k) (β * br hP k) with hL
  have h0 : 0 < L.length := List.length_pos_iff.mpr hne
  have hs := hst 0 h0
  simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero, pst] at hs
  have hf : firstL (S := bargeSubst hP) k = (L[0]).2 :=
    head_eq_of_map (bsub hP k) L (bsub_eq hP k) (bsub_ne_nil hP k) h0
  rw [hf]
  have hfr : Int.fract (β * bl hP k) = bl hP (L[0]).2 := by
    rw [Int.fract_eq_iff]
    refine ⟨bl_nonneg hP _, bl_lt_one hP _, (L[0]).1, ?_⟩
    linarith
  rw [hfr, typeS_bl]

theorem lastL_barge (k : BT hP) :
    lastL (S := bargeSubst hP) k = typeE hP (bTm β (br hP k)) := by
  obtain ⟨hne, -, hst, hsum⟩ :=
    qPairs_props hP (qV_mul_bl hP k) (qV_mul_br hP k) (mul_bl_lt_mul_br hP k)
  set L := qPairs hP (β * bl hP k) (β * br hP k) with hL
  have hf : lastL (S := bargeSubst hP) k = (L.getLast hne).2 :=
    getLast_eq_of_map (bsub hP k) L (bsub_eq hP k) (bsub_ne_nil hP k) hne
  rw [hf]
  set x := L.getLast hne with hx
  have hpos : 0 < L.length := List.length_pos_iff.mpr hne
  have hlast : L.length - 1 < L.length := by omega
  have hxe : x = L[L.length - 1] := List.getLast_eq_getElem hne
  have hs := hst (L.length - 1) hlast
  rw [← hxe] at hs
  have hsplit : L = L.dropLast ++ [x] := (List.dropLast_append_getLast hne).symm
  have htake : L.take (L.length - 1) = L.dropLast := (List.dropLast_eq_take).symm
  rw [htake] at hs
  have hsum' := hsum
  rw [hsplit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hsum'
  have hend : (x.1 : ℝ) + br hP x.2 = β * br hP k := by
    simp only [pst, pen] at hs hsum'
    linarith
  have hce : ⌈β * br hP k⌉ = x.1 + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · linarith [br_pos hP x.2]
    · linarith [br_le_one hP x.2]
  have hb : bTm β (br hP k) = br hP x.2 := by
    unfold bTm; rw [hce]; push_cast; linarith
  rw [hb, typeE_br]

theorem nonint_of_nonSimple (hns : NonSimple β) : ∀ n : ℤ, β ≠ n := by
  intro n h
  exact hns 1 (one_mem_caps β) n (by rw [mul_one]; exact h)

theorem bl_firstL (k : BT hP) :
    bl hP (firstL (S := bargeSubst hP) k) = Int.fract (β * bl hP k) := by
  rw [firstL_barge]
  apply bl_typeS
  rcases (mem_bpts hP).mp (fract_mul_mem_bpts hP (bs_mem hP k.castSucc)) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, Int.fract_lt_one _⟩

theorem bl_firstL_iterate (n : ℕ) (k : BT hP) :
    bl hP ((firstL (S := bargeSubst hP))^[n] k) = (fun x => Int.fract (β * x))^[n] (bl hP k) :=
  (Function.Semiconj.iterate_right (f := bl hP) (ga := firstL (S := bargeSubst hP))
    (gb := fun x => Int.fract (β * x)) (fun k => bl_firstL hP k) n) k

include hP in
theorem br_lastL (k : BT hP) :
    br hP (lastL (S := bargeSubst hP) k) = bTm β (br hP k) := by
  rw [lastL_barge]
  exact br_typeE hP (bTm_mem_caps' hP (br_mem_caps hP k))

theorem br_lastL_iterate (n : ℕ) (k : BT hP) :
    br hP ((lastL (S := bargeSubst hP))^[n] k) = (bTm β)^[n] (br hP k) :=
  (Function.Semiconj.iterate_right (f := br hP) (ga := lastL (S := bargeSubst hP))
    (gb := bTm β) (fun k => br_lastL hP k) n) k

/-- In the simple Parry case, the orbit of `1` is purely periodic. -/
theorem exists_period_one (hs : ¬ NonSimple β) : ∃ m : ℕ, (bTm β)^[m + 1] 1 = 1 := by
  unfold NonSimple at hs
  push Not at hs
  obtain ⟨c, hc, n, hn⟩ := hs
  obtain ⟨m, hm⟩ := caps_eq_orbit hc
  refine ⟨m, ?_⟩
  rw [Function.iterate_succ_apply', hm]
  exact (bTm_eq_one_iff c).mpr ⟨n, hn⟩

/-- Barge, Theorem 18, case `m = 0`. -/
theorem iec_barge (hs : ¬ NonSimple β) : (bargeSubst hP).IEC := by
  obtain ⟨m, hm⟩ := exists_period_one hs
  have hper : Function.IsPeriodicPt (bTm β) (m + 1) 1 := hm
  set f : ℝ → ℝ := fun x => Int.fract (β * x) with hf
  have hf0 : ∀ k : ℕ, f^[k] 0 = 0 := fun k =>
    Function.iterate_fixed (by simp [hf]) k
  have claim : ∀ k i : ℕ, 1 ≤ i → i ≤ m → m < i + k → f^[k] ((bTm β)^[i] 1) = 0 := by
    intro k
    induction k with
    | zero => intro i _ hi h; omega
    | succ k ih =>
      intro i hi1 him h
      rw [Function.iterate_succ_apply]
      by_cases hz : ∃ n : ℤ, β * (bTm β)^[i] 1 = n
      · obtain ⟨n, hn⟩ := hz
        have : f ((bTm β)^[i] 1) = 0 := by simp only [hf]; rw [hn, Int.fract_intCast]
        rw [this, hf0]
      · push Not at hz
        have e : f ((bTm β)^[i] 1) = (bTm β)^[i + 1] 1 := by
          simp only [hf]
          rw [fract_eq_bTm hz, Function.iterate_succ_apply']
        rw [e]
        rcases eq_or_lt_of_le him with rfl | hlt
        · exfalso
          have h1 : f ((bTm β)^[i] 1) < 1 := Int.fract_lt_one _
          rw [e, hm] at h1
          exact lt_irrefl _ h1
        · exact ih (i + 1) (by omega) (by omega) (by omega)
  refine ⟨m, b0 hP, fun (a : BT hP) => ?_⟩
  apply bl_injective hP
  rw [bl_firstL_iterate, bl_b0]
  rcases bl_mem hP a with h | ⟨h, h1⟩
  · rw [h]; exact hf0 m
  · obtain ⟨N, hN⟩ := caps_eq_orbit h
    have hi := hper.iterate_mod_apply N
    rw [hN] at hi
    have hi0 : N % (m + 1) ≠ 0 := by
      intro h0
      rw [h0, Function.iterate_zero, id] at hi
      linarith
    have hilt : N % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
    rw [← hi]
    exact claim m _ (by omega) (by omega) (by omega)

theorem tinj_barge (hs : ¬ NonSimple β) : (bargeSubst hP).TInj := by
  obtain ⟨m, hm⟩ := exists_period_one hs
  have hid : ∀ x ∈ caps β, (bTm β)^[m + 1] x = x := by
    intro x hx
    obtain ⟨N, rfl⟩ := caps_eq_orbit hx
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hm]
  intro (k : BT hP) (k' : BT hP) h
  have h1 : bTm β (br hP k) = bTm β (br hP k') := by
    rw [← br_lastL, ← br_lastL, h]
  apply br_injective hP
  rw [← hid _ (br_mem_caps hP k), ← hid _ (br_mem_caps hP k'), Function.iterate_succ_apply,
    Function.iterate_succ_apply, h1]

/-- Barge's Properties 2 and 3 (from Property 1, `pred_type_of_adjacent`). -/
theorem property2 {a b b' : BT hP} (h : (bargeSubst hP).Legal2 a b)
    (h' : (bargeSubst hP).Legal2 a b') (hne : b ≠ b') : b = b0 hP ∨ b' = b0 hP := by
  obtain ⟨n, c, t, h1, h2⟩ := h
  obtain ⟨n', c', t', h1', h2'⟩ := h'
  by_contra hcon
  push Not at hcon
  have hb : b.val ≠ 0 := fun h0 => hcon.1 (Fin.ext h0)
  have hb' : b'.val ≠ 0 := fun h0 => hcon.2 (Fin.ext h0)
  have e1 := pred_type_of_adjacent hP h1 h2 (by simp [TSubst.right]) hb
  have e2 := pred_type_of_adjacent hP h1' h2' (by simp [TSubst.right]) hb'
  exact hne (Fin.ext (by simp only at e1 e2; omega))

theorem property3 {a a' b : BT hP} (h : (bargeSubst hP).Legal2 a b)
    (h' : (bargeSubst hP).Legal2 a' b) (hne : a ≠ a') : b = b0 hP := by
  obtain ⟨n, c, t, h1, h2⟩ := h
  obtain ⟨n', c', t', h1', h2'⟩ := h'
  by_contra hcon
  have hb : b.val ≠ 0 := fun h0 => hcon (Fin.ext h0)
  have e1 := pred_type_of_adjacent hP h1 h2 (by simp [TSubst.right]) hb
  have e2 := pred_type_of_adjacent hP h1' h2' (by simp [TSubst.right]) hb
  exact hne (Fin.ext (by simp only at e1 e2; omega))

include hP in
theorem exists_per : ∃ P : ℕ, 0 < P ∧ ∀ c : ℝ, IsPer β c → (bTm β)^[P] c = c := by
  classical
  set F := (caps_finite hP).toFinset with hF
  let per : ℝ → ℕ := fun c => if h : IsPer β c then h.2.choose else 1
  have hper_pos : ∀ c, 0 < per c := by
    intro c
    simp only [per]
    split_ifs with h
    · exact h.2.choose_spec.1
    · exact one_pos
  have hper : ∀ c, IsPer β c → (bTm β)^[per c] c = c := by
    intro c h
    simp only [per, dite_eq_left h]
    exact h.2.choose_spec.2
  refine ⟨∏ c ∈ F, per c, Finset.prod_pos fun c _ => hper_pos c, fun c hc => ?_⟩
  have hcF : c ∈ F := (Set.Finite.mem_toFinset _).mpr hc.1
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem per hcF
  rw [hq]
  exact Function.IsPeriodicPt.mul_const (hper c hc) q

theorem typeS_zero : typeS hP 0 = b0 hP :=
  bl_injective hP (by rw [bl_typeS hP (Or.inl rfl), bl_b0])

theorem firstL_b0 : firstL (S := bargeSubst hP) (b0 hP) = b0 hP := by
  rw [firstL_barge, bl_b0, mul_zero, Int.fract_zero, typeS_zero]

theorem firstL_iterate_b0 (n : ℕ) : (firstL (S := bargeSubst hP))^[n] (b0 hP) = b0 hP :=
  Function.iterate_fixed (firstL_b0 hP) n

theorem firstL_eq_b0_iff (hns : NonSimple β) (k : BT hP) :
    firstL (S := bargeSubst hP) k = b0 hP ↔ k = b0 hP := by
  constructor
  · intro h
    have h1 := congrArg (bl hP) h
    rw [bl_firstL, bl_b0] at h1
    rcases bl_mem hP k with h0 | ⟨hc, -⟩
    · exact bl_injective hP (by rw [h0, bl_b0])
    · exfalso
      rw [fract_eq_bTm (hns _ hc)] at h1
      linarith [bTm_pos (β := β) (bl hP k)]
  · rintro rfl
    exact firstL_b0 hP

/-- The terminal letter map never produces the last prototile (the one ending at `1`). -/
theorem lastL_ne_top (hns : NonSimple β) (k : BT hP) :
    lastL (S := bargeSubst hP) k ≠ typeE hP 1 := by
  intro h
  have h1 := congrArg (br hP) h
  rw [br_lastL, br_typeE hP (one_mem_caps β)] at h1
  obtain ⟨n, hn⟩ := (bTm_eq_one_iff _).mp h1
  exact hns _ (br_mem_caps hP k) n hn

include hP in
theorem iterate_one_mem_caps (N : ℕ) : (bTm β)^[N] 1 ∈ caps β := by
  induction N with
  | zero => exact one_mem_caps β
  | succ N ih => rw [Function.iterate_succ_apply']; exact bTm_mem_caps' hP ih

include hP in
/-- The orbit of `1` becomes periodic. -/
theorem exists_isPer_orbit : ∃ i₀ : ℕ, ∀ N, i₀ ≤ N → IsPer β ((bTm β)^[N] 1) := by
  have hmem : ∀ N : ℕ, (bTm β)^[N] 1 ∈ caps β := iterate_one_mem_caps hP
  obtain ⟨i, j, hij, he⟩ :=
    Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun N : ℕ => (bTm β)^[N] 1) hmem
      (caps_finite hP)
  refine ⟨i, fun N hN => ⟨hmem N, j - i, by omega, ?_⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  replace he : (bTm β)^[i] 1 = (bTm β)^[j] 1 := he
  rw [← Function.iterate_add_apply, show j - i + (i + d) = d + j by omega,
    Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, add_comm]

include hP in
theorem exists_isPer' : ∃ c : ℝ, IsPer β c := by
  obtain ⟨i₀, h⟩ := exists_isPer_orbit hP
  exact ⟨_, h i₀ le_rfl⟩

include hP in
theorem isPer_bTm' {c : ℝ} (hc : IsPer β c) : IsPer β (bTm β c) := by
  obtain ⟨hc, n, hn, he⟩ := hc
  refine ⟨bTm_mem_caps' hP hc, n, hn, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', he]

include hP in
theorem isPer_lt_one' (hns : NonSimple β) {c : ℝ} (hc : IsPer β c) : c < 1 := by
  obtain ⟨hcm, n, hn, he⟩ := hc
  rcases (caps_mem hcm).2.lt_or_eq with h | rfl
  · exact h
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [zero_add, Function.iterate_succ_apply'] at he
    have hm : (bTm β)^[m] 1 ∈ caps β := iterate_one_mem_caps hP m
    obtain ⟨k, hk⟩ := (bTm_eq_one_iff _).mp he
    exact hns _ hm k hk

/-- The periodic caps form one cycle. -/
theorem isPer_cycle {c c' : ℝ} (hc : IsPer β c) (hc' : IsPer β c') : ∃ n : ℕ, (bTm β)^[n] c = c' := by
  obtain ⟨hcm, -, -, -⟩ := hc
  obtain ⟨hcm', q, hq, hq'⟩ := hc'
  obtain ⟨i, rfl⟩ := caps_eq_orbit hcm
  obtain ⟨j, rfl⟩ := caps_eq_orbit hcm'
  have hqi : i ≤ q * i := Nat.le_mul_of_pos_left i hq
  refine ⟨j + q * i - i, ?_⟩
  have hper : Function.IsPeriodicPt (bTm β) q ((bTm β)^[j] 1) := hq'
  rw [← Function.iterate_add_apply, show j + q * i - i + i = q * i + j by omega,
    Function.iterate_add_apply]
  exact (hper.mul_const i).eq

theorem firstL_typeS (hns : NonSimple β) {c : ℝ} (hc : c ∈ caps β) (hc1 : c < 1) :
    firstL (S := bargeSubst hP) (typeS hP c) = typeS hP (bTm β c) := by
  rw [firstL_barge, bl_typeS hP (Or.inr ⟨hc, hc1⟩), fract_eq_bTm (hns c hc)]

theorem bTm_lt_one (hns : NonSimple β) {c : ℝ} (hc : c ∈ caps β) : bTm β c < 1 := by
  rcases (bTm_le_one (β := β) c).lt_or_eq with h | h
  · exact h
  · obtain ⟨n, hn⟩ := (bTm_eq_one_iff c).mp h
    exact absurd hn (hns c hc n)

theorem firstL_iterate_typeS_aux (hns : NonSimple β) {c : ℝ} (hc : c ∈ caps β) (hc1 : c < 1) (n : ℕ) :
    (firstL (S := bargeSubst hP))^[n] (typeS hP c) = typeS hP ((bTm β)^[n] c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (f := firstL (S := bargeSubst hP)) (x := typeS hP c),
      Function.iterate_succ_apply, firstL_typeS hP hns hc hc1,
      ih (bTm_mem_caps' hP hc) (bTm_lt_one hns hc)]

/-- Every prototile eventually starts at `0` or at a periodic cap under the initial letter map. -/
theorem eventually_firstL (hns : NonSimple β) : ∃ n : ℕ, ∀ a : BT hP,
    (firstL (S := bargeSubst hP))^[n] a = b0 hP ∨
      ∃ c : ℝ, IsPer β c ∧ (firstL (S := bargeSubst hP))^[n] a = typeS hP c := by
  obtain ⟨i₀, hi₀⟩ := exists_isPer_orbit hP
  refine ⟨i₀, fun a => ?_⟩
  rcases bl_mem hP a with h | ⟨hc, hc1⟩
  · left
    have : a = b0 hP := bl_injective hP (by rw [h, bl_b0])
    rw [this, firstL_iterate_b0]
  · right
    have ha : a = typeS hP (bl hP a) := (typeS_bl hP a).symm
    obtain ⟨k, hk⟩ := caps_eq_orbit hc
    refine ⟨(bTm β)^[i₀] (bl hP a), ?_, ?_⟩
    · rw [← hk, ← Function.iterate_add_apply]
      exact hi₀ _ (by omega)
    · rw [ha, firstL_iterate_typeS_aux hP hns hc hc1, typeS_bl]

theorem firstL_iterate_typeS (hns : NonSimple β) {c : ℝ} (hc : c ∈ caps β) (hc1 : c < 1) (n : ℕ) :
    (firstL (S := bargeSubst hP))^[n] (typeS hP c) = typeS hP ((bTm β)^[n] c) :=
  firstL_iterate_typeS_aux hP hns hc hc1 n

theorem lastL_iterate_typeE {c : ℝ} (hc : c ∈ caps β) (n : ℕ) :
    (lastL (S := bargeSubst hP))^[n] (typeE hP c) = typeE hP ((bTm β)^[n] c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (f := lastL (S := bargeSubst hP)) (x := typeE hP c),
      Function.iterate_succ_apply, lastL_barge, br_typeE hP hc, ih (bTm_mem_caps' hP hc)]

/-- Every prototile is reached from the last one by the terminal letter map. -/
theorem exists_lastL_iterate_top (k : BT hP) :
    ∃ r : ℕ, (lastL (S := bargeSubst hP))^[r] (typeE hP 1) = k := by
  obtain ⟨r, hr⟩ := caps_eq_orbit (br_mem_caps hP k)
  refine ⟨r, br_injective hP ?_⟩
  rw [br_lastL_iterate, br_typeE hP (one_mem_caps β), hr]

/-- Within one substituted tile, a tile of type `b0` that does not start it follows a tile of the
last type `typeE 1`. -/
theorem pred_of_b0_sub {ρ σ σ' : Tile (BT hP)} (hσ : σ ∈ (bargeSubst hP).subTiles ρ)
    (hσ' : σ' ∈ (bargeSubst hP).subTiles ρ) (hadj : (bargeSubst hP).right σ = σ'.pos)
    (h0 : σ'.type = b0 hP) : σ.type = typeE hP 1 := by
  obtain ⟨j, -, -, hj⟩ := (mem_subTiles_barge hP).mp hσ
  obtain ⟨j', -, -, hj'⟩ := (mem_subTiles_barge hP).mp hσ'
  rw [h0, bl_b0] at hj'
  have hr := right_eq hP σ
  have key : (j : ℝ) + br hP σ.type = j' := by linarith
  have hb1 : br hP σ.type = 1 := by
    have h1 := br_pos hP σ.type
    have h2 := br_le_one hP σ.type
    have hlt : j < j' := by
      have : (j : ℝ) < j' := by linarith
      exact_mod_cast this
    have hle : j' ≤ j + 1 := by
      have : (j' : ℝ) ≤ j + 1 := by linarith
      exact_mod_cast this
    have : j' = j + 1 := by omega
    rw [this] at key
    push_cast at key
    linarith
  rw [← hb1, typeE_br]

/-- A common period of the periodic caps. -/
def bP : ℕ := (exists_per hP).choose

theorem bP_pos : 0 < bP hP := (exists_per hP).choose_spec.1

theorem bP_spec {c : ℝ} (hc : IsPer β c) : (bTm β)^[bP hP] c = c :=
  (exists_per hP).choose_spec.2 c hc

/-- Barge's `T_i` (periodic cap `c`). -/
def Tz (c : ℝ) : Set (Tile (BT hP)) :=
  (bargeSubst hP).fixedTiling (typeE hP c) (typeS hP c) (bP hP)

/-- Barge's `T_i⁰` (periodic cap `c`). -/
def T0z (c : ℝ) : Set (Tile (BT hP)) :=
  (bargeSubst hP).fixedTiling (typeE hP c) (b0 hP) (bP hP)

theorem legal2_top_b0 : (bargeSubst hP).Legal2 (typeE hP 1) (b0 hP) := by
  have hbL : br hP (typeE hP 1) = 1 := br_typeE hP (one_mem_caps β)
  have h1 := block_mem_T0 hP (l := []) trivial (k := typeE hP 1) (by rw [hbL]; exact le_rfl)
  have h2 := b0_mem_T0 hP (l := [1]) ⟨by simpa using hP.2.1, trivial⟩
  obtain ⟨m1, hm1⟩ := (mem_TZ hP).mp h1
  obtain ⟨m2, hm2⟩ := (mem_TZ hP).mp h2
  refine ⟨max m1 m2, b0 hP, 1, ?_, ?_⟩
  · have := iter_mono_TZ hP (le_max_left m1 m2) hm1
    have e : (⟨typeE hP 1, 1 - (bargeSubst hP).len (typeE hP 1)⟩ : Tile (BT hP)) =
        ⟨typeE hP 1, hornerR β [] + bl hP (typeE hP 1)⟩ := by
      ext
      · rfl
      · simp only [bargeSubst_len, hbL, hornerR_nil]
        ring
    exact e ▸ this
  · have := iter_mono_TZ hP (le_max_right m1 m2) hm2
    have e : hornerR β [1] = 1 := by simp [hornerR]
    rw [e] at this
    exact this

theorem legal2_typeE_b0 {c : ℝ} (hc : c ∈ caps β) :
    (bargeSubst hP).Legal2 (typeE hP c) (b0 hP) := by
  obtain ⟨r, rfl⟩ := caps_eq_orbit hc
  have := TSubst.legal2_iterate (legal2_top_b0 hP) r
  rwa [lastL_iterate_typeE hP (one_mem_caps β), firstL_iterate_b0] at this

theorem legal2_typeE_typeS {c : ℝ} (hc : c ∈ caps β) (hc1 : c < 1) :
    (bargeSubst hP).Legal2 (typeE hP c) (typeS hP c) := by
  have hbr := br_typeE hP hc
  have hbl := bl_typeS hP (Or.inr ⟨hc, hc1⟩)
  obtain ⟨m1, hm1⟩ := (mem_TZ hP).mp (block0_mem_TZ hP (typeE hP c))
  obtain ⟨m2, hm2⟩ := (mem_TZ hP).mp (block0_mem_TZ hP (typeS hP c))
  refine ⟨max m1 m2, bz hP, c, ?_, ?_⟩
  · have := iter_mono_TZ hP (le_max_left m1 m2) hm1
    have e : (⟨typeE hP c, c - (bargeSubst hP).len (typeE hP c)⟩ : Tile (BT hP)) =
        ⟨typeE hP c, bl hP (typeE hP c)⟩ := by
      ext
      · rfl
      · simp only [bargeSubst_len, hbr]
        ring
    exact e ▸ this
  · have := iter_mono_TZ hP (le_max_right m1 m2) hm2
    rw [hbl] at this
    exact this

theorem typeS_start {c : ℝ} (hns : NonSimple β) (hc : IsPer β c) :
    (⟨typeS hP c, 0⟩ : Tile (BT hP)) ∈ ((bargeSubst hP).Ψ^[bP hP]) {⟨typeS hP c, 0⟩} := by
  have := TSubst.first_mem_iterate (S := bargeSubst hP) (bP hP) ⟨typeS hP c, 0⟩
  simp only [mul_zero] at this
  rwa [firstL_iterate_typeS hP hns hc.1 (isPer_lt_one' hP hns hc), bP_spec hP hc] at this

theorem b0_start (n : ℕ) :
    (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ ((bargeSubst hP).Ψ^[n]) {⟨b0 hP, 0⟩} := by
  have := TSubst.first_mem_iterate (S := bargeSubst hP) n ⟨b0 hP, 0⟩
  simp only [mul_zero] at this
  rwa [firstL_iterate_b0] at this

theorem typeE_end {c : ℝ} (hc : IsPer β c) :
    (⟨typeE hP c, -(bargeSubst hP).len (typeE hP c)⟩ : Tile (BT hP)) ∈
      ((bargeSubst hP).Ψ^[bP hP]) {⟨typeE hP c, -(bargeSubst hP).len (typeE hP c)⟩} := by
  have := TSubst.last_mem_iterate (S := bargeSubst hP) (bP hP)
    ⟨typeE hP c, -(bargeSubst hP).len (typeE hP c)⟩
  simp only [TSubst.right, neg_add_cancel, mul_zero, zero_sub] at this
  rwa [lastL_iterate_typeE hP hc.1, bP_spec hP hc] at this

section NonSimple

variable {hP} (hns : NonSimple β)
include hns

theorem Tz_mem_Ω {c : ℝ} (hc : IsPer β c) : Tz hP c ∈ (bargeSubst hP).Ω :=
  TSubst.fixedTiling_mem_Ω (bP_pos hP)
    (legal2_typeE_typeS hP hc.1 (isPer_lt_one' hP hns hc)) (typeS_start hP hns hc)
    (typeE_end hP hc)

theorem T0z_mem_Ω {c : ℝ} (hc : IsPer β c) : T0z hP c ∈ (bargeSubst hP).Ω :=
  TSubst.fixedTiling_mem_Ω (bP_pos hP) (legal2_typeE_b0 hP hc.1) (b0_start hP _)
    (typeE_end hP hc)

theorem Tz_fixed {c : ℝ} (hc : IsPer β c) :
    ((bargeSubst hP).Ψ^[bP hP]) (Tz hP c) = Tz hP c :=
  TSubst.fixedTiling_fixed (bP_pos hP) (typeS_start hP hns hc) (typeE_end hP hc)

theorem T0z_fixed {c : ℝ} (hc : IsPer β c) :
    ((bargeSubst hP).Ψ^[bP hP]) (T0z hP c) = T0z hP c :=
  TSubst.fixedTiling_fixed (bP_pos hP) (b0_start hP _) (typeE_end hP hc)

theorem typeS_mem_Tz {c : ℝ} (hc : IsPer β c) : (⟨typeS hP c, 0⟩ : Tile (BT hP)) ∈ Tz hP c := by
  have _ := hc
  exact TSubst.seed2_subset_fixedTiling _ _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem b0_mem_T0z {c : ℝ} (hc : IsPer β c) : (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ T0z hP c := by
  have _ := hc
  exact TSubst.seed2_subset_fixedTiling _ _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end NonSimple

end

end GelfondSarnak.Barge
