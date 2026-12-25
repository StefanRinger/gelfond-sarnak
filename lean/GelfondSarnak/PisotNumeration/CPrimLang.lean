import GelfondSarnak.PisotNumeration.CPrimNormal

/-!
# Infinite output and the language argument (proof of `c:primitive-means`)

Paper, proof of `c:primitive-means`: "Choose `c` with `π(c) ≠ ∅`. At a fixed height every
substitution image contains `c`, so gaps between its occurrences are bounded by twice the
maximum image length, in every point with this language. Hence every `π(v)` is infinite. Each
of its finite factors lies in `π(u)` for a finite input factor `u`, which occurs in `v_*`. The
output factor, including its offset inside the first nonempty image, therefore occurs in
`w_*`. Thus `π(v)` belongs to the orbit closure of `w_*`."

* `cprim_tendsto_outPrefix`: the output prefixes `π(v_0 ⋯ v_{m-1})` have unbounded lengths.
* `cprim_exists_output`: the infinite word `π(v)` exists.
* `cprim_occurrence`: every finite prefix of a point `x` of the orbit closure of `π(v)` occurs
  in some reference word `X_j = π τ^{d + e j}(a₀)`.
-/

set_option autoImplicit false

open Filter Topology

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Morphic

noncomputable section

/-! ### Segments of concatenations, for general alphabets -/

theorem cprim_take_flatMap {α β : Type*} (g : α → List β) (Bd : ℕ) (hB : ∀ c, (g c).length ≤ Bd)
    (L : List α) (H : ℕ) :
    ∃ (mid : List α) (pre : List β), (L.flatMap g).take H = mid.flatMap g ++ pre ∧
      pre.length ≤ Bd := by
  induction L generalizing H with
  | nil => exact ⟨[], [], by simp, by simp⟩
  | cons c L ih =>
    rw [List.flatMap_cons]
    by_cases hH : H ≤ (g c).length
    · refine ⟨[], (g c).take H, ?_, by rw [List.length_take]; exact (min_le_right _ _).trans (hB c)⟩
      rw [List.take_append_of_le_length hH]
      simp
    · obtain ⟨mid, pre, h1, h2⟩ := ih (H - (g c).length)
      refine ⟨c :: mid, pre, ?_, h2⟩
      rw [List.take_append, List.take_of_length_le (by omega), h1, List.flatMap_cons,
        List.append_assoc]

theorem cprim_drop_take_flatMap {α β : Type*} (g : α → List β) (Bd : ℕ)
    (hB : ∀ c, (g c).length ≤ Bd) (L : List α) (n H : ℕ) :
    ∃ (suf : List β) (mid : List α) (pre : List β),
      ((L.flatMap g).drop n).take H = suf ++ mid.flatMap g ++ pre ∧ suf.length ≤ Bd ∧
        pre.length ≤ Bd := by
  induction L generalizing n with
  | nil => exact ⟨[], [], [], by simp, by simp, by simp⟩
  | cons c L ih =>
    rw [List.flatMap_cons]
    by_cases hn : (g c).length ≤ n
    · rw [List.drop_append, List.drop_eq_nil_of_le hn, List.nil_append]
      exact ih (n - (g c).length)
    · rw [List.drop_append_of_le_length (by omega)]
      by_cases hH : H ≤ ((g c).drop n).length
      · refine ⟨((g c).drop n).take H, [], [], ?_, ?_, by simp⟩
        · rw [List.take_append_of_le_length hH]
          simp
        · rw [List.length_take, List.length_drop]
          exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans (hB c))
      · obtain ⟨mid, pre, h1, h2⟩ := cprim_take_flatMap g Bd hB L (H - ((g c).drop n).length)
        refine ⟨(g c).drop n, mid, pre, ?_,
          by rw [List.length_drop]; exact (Nat.sub_le _ _).trans (hB c), h2⟩
        rw [List.take_append, List.take_of_length_le (by omega), h1, List.append_assoc]

theorem cprim_infix_flatMap_of_mem {α β : Type*} (f : α → List β) {l : List α} {a : α}
    (h : a ∈ l) : f a <:+: l.flatMap f := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem h
  exact ⟨l1.flatMap f, l2.flatMap f, by simp [List.flatMap_append]⟩

theorem cprimFactor_add {α : Type*} (v : ℕ → α) (i m n : ℕ) :
    cprimFactor v i (m + n) = cprimFactor v i m ++ cprimFactor v (i + m) n := by
  unfold cprimFactor
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [Nat.add_assoc]

theorem cprimFactor_length {α : Type*} (v : ℕ → α) (i m : ℕ) : (cprimFactor v i m).length = m := by
  simp [cprimFactor]

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type*}

theorem cprim_outPrefix_prefix (π : A → List B) (v : ℕ → A) {m m' : ℕ} (h : m ≤ m') :
    cprimOutPrefix π v m <+: cprimOutPrefix π v m' := by
  unfold cprimOutPrefix
  rw [show m' = m + (m' - m) by omega, cprimFactor_add, List.flatMap_append]
  exact List.prefix_append _ _

/-! ### Bounded gaps and infinite output -/

theorem cprim_gap (τ : A → List A) (hτ : CPrimPrimitive τ) (π : A → List B) (hπ : ∃ c, π c ≠ []) :
    ∃ G : ℕ, 1 ≤ G ∧ ∀ u : List A, CPrimLanguage τ u → G ≤ u.length → u.flatMap π ≠ [] := by
  classical
  obtain ⟨k, hk, hkall⟩ := cprim_exists_exponent τ hτ
  obtain ⟨c, hc⟩ := hπ
  set Bk := ∑ a, (cprimPow τ k a).length with hBk
  set Bsm := ∑ n ∈ Finset.range k, ∑ a, (cprimPow τ n a).length with hBsm
  refine ⟨2 * Bk + Bsm + 1, by omega, fun u hu hG => ?_⟩
  obtain ⟨n, a, hinf⟩ := hu
  have hcu : c ∈ u := by
    by_cases hn : n < k
    · exfalso
      have h1 := hinf.length_le
      have h2 : (cprimPow τ n a).length ≤ ∑ a, (cprimPow τ n a).length :=
        Finset.single_le_sum (f := fun a => (cprimPow τ n a).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      have h3 : ∑ a, (cprimPow τ n a).length ≤ Bsm :=
        Finset.single_le_sum (f := fun n => ∑ a, (cprimPow τ n a).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
      omega
    · have hX : cprimPow τ n a = (cprimPow τ (n - k) a).flatMap (cprimPow τ k) := by
        rw [← cprim_pow_add]; congr 1; omega
      obtain ⟨s, t, hst⟩ := hinf
      have hu' : ((cprimPow τ n a).drop s.length).take u.length = u := by
        rw [← hst, List.append_assoc, List.drop_left, List.take_left]
      have hB : ∀ b, (cprimPow τ k b).length ≤ Bk := fun b =>
        Finset.single_le_sum (f := fun a => (cprimPow τ k a).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ b)
      obtain ⟨suf, mid, pre, h1, h2, h3⟩ :=
        cprim_drop_take_flatMap (cprimPow τ k) Bk hB (cprimPow τ (n - k) a) s.length u.length
      rw [← hX, hu'] at h1
      have hlen := congrArg List.length h1
      simp only [List.length_append] at hlen
      have hmid : mid.flatMap (cprimPow τ k) ≠ [] := by
        intro h0
        rw [h0] at hlen
        simp at hlen
        omega
      obtain ⟨b, hb⟩ : ∃ b, b ∈ mid := by
        by_contra hno
        push_neg at hno
        exact hmid (by rw [List.eq_nil_iff_forall_not_mem.mpr hno]; rfl)
      rw [h1]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨b, hb, hkall k le_rfl b c⟩))
  intro h0
  rw [List.flatMap_eq_nil_iff] at h0
  exact hc (h0 c hcu)

/-- Paper: c:primitive-means, first assertion ("Then `w` is infinite"): the output prefixes
`π(v_0 ⋯ v_{m-1})` of a point of the subshift have unbounded lengths. -/
theorem cprim_tendsto_outPrefix (τ : A → List A) (hτ : CPrimPrimitive τ) (π : A → List B)
    (hπ : ∃ c, π c ≠ []) (v : ℕ → A) (hv : CPrimSubshift τ v) :
    Tendsto (fun m => (cprimOutPrefix π v m).length) atTop atTop := by
  obtain ⟨G, hG, hgap⟩ := cprim_gap τ hτ π hπ
  have hblock : ∀ m, m ≤ (cprimOutPrefix π v (m * G)).length := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      unfold cprimOutPrefix at ih ⊢
      rw [show (m + 1) * G = m * G + G by ring, cprimFactor_add, List.flatMap_append,
        List.length_append]
      have h1 := hgap (cprimFactor v (0 + m * G) G) (hv _ _) (by rw [cprimFactor_length])
      have h2 := List.length_pos_of_ne_nil h1
      omega
  refine tendsto_atTop_atTop.mpr fun N => ⟨N * G, fun m hm => ?_⟩
  exact (hblock N).trans (cprim_outPrefix_prefix π v hm).length_le

/-- The infinite word `π(v)` exists. -/
theorem cprim_exists_output (π : A → List B) (hπ : ∃ c, π c ≠ []) (v : ℕ → A)
    (hlen : Tendsto (fun m => (cprimOutPrefix π v m).length) atTop atTop) :
    ∃ w, CPrimIsOutput π v w := by
  classical
  obtain ⟨c, hc⟩ := hπ
  obtain ⟨b0, -⟩ := List.exists_mem_of_ne_nil _ hc
  have hex : ∀ n, ∃ m, n < (cprimOutPrefix π v m).length := fun n =>
    (hlen.eventually (eventually_gt_atTop n)).exists
  refine ⟨fun n => (cprimOutPrefix π v (Nat.find (hex n))).getD n b0, fun m i hi => ?_⟩
  have h0 := Nat.find_spec (hex i)
  simp only
  rw [List.getD_eq_getElem _ _ h0]
  rcases le_total (Nat.find (hex i)) m with hle | hle
  · obtain ⟨t, ht⟩ := cprim_outPrefix_prefix π v hle
    simp only [← ht, List.getElem_append_left h0]
  · obtain ⟨t, ht⟩ := cprim_outPrefix_prefix π v hle
    simp only [← ht, List.getElem_append_left hi]

/-! ### The language argument -/

/-- Paper, proof of c:primitive-means ("Thus `π(v)` belongs to the orbit closure of `w_*`"):
every finite prefix of a point of the orbit closure of `π(v)` occurs in a reference word. -/
theorem cprim_occurrence (τ : A → List A) (hτ : CPrimPrimitive τ) (π : A → List B) {M : ℕ}
    (S : CPrimSys A B M) (e d : ℕ) (he : 1 ≤ e) (hσ : S.σ = cprimPow τ e)
    (hρ : S.ρ = fun a => (cprimPow τ d a).flatMap π) (v : ℕ → A) (hv : CPrimSubshift τ v)
    (hlen : Tendsto (fun m => (cprimOutPrefix π v m).length) atTop atTop) (w : ℕ → B)
    (hw : CPrimIsOutput π v w) (x : ℕ → B) (hx : CPrimInOrbitClosure w x) (L : ℕ) :
    ∃ j s : ℕ, s + L ≤ (S.X j).length ∧ ∀ i < L, (S.X j)[s + i]? = some (x i) := by
  obtain ⟨k, hk, hkall⟩ := cprim_exists_exponent τ hτ
  obtain ⟨n0, hn0⟩ := hx L
  obtain ⟨m, hm⟩ := (hlen.eventually (eventually_ge_atTop (n0 + L))).exists
  set u := cprimFactor v 0 m with hu
  obtain ⟨n, a, hinf⟩ := hv 0 m
  set j := n + k with hj
  have hjn : n + k ≤ d + e * j := by
    have : j ≤ e * j := Nat.le_mul_of_pos_left j he
    omega
  have hZ : u <:+: cprimPow τ (d + e * j) S.a0 := by
    refine hinf.trans ?_
    rw [show d + e * j = n + (d + e * j - n) by omega, cprim_pow_add]
    exact cprim_infix_flatMap_of_mem _ (hkall _ (by omega) S.a0 a)
  obtain ⟨pre, suf, hps⟩ := hZ
  have hXj : S.X j = pre.flatMap π ++ u.flatMap π ++ suf.flatMap π := by
    rw [X_eq τ π S e d hσ hρ j, ← hps]
    simp [List.flatMap_append]
  have hupre : u.flatMap π = cprimOutPrefix π v m := rfl
  refine ⟨j, (pre.flatMap π).length + n0, ?_, fun i hi => ?_⟩
  · rw [hXj]
    simp only [List.length_append]
    rw [hupre]
    omega
  · rw [hXj, List.append_assoc, List.getElem?_append_right (by omega),
      show (pre.flatMap π).length + n0 + i - (pre.flatMap π).length = n0 + i by omega,
      List.getElem?_append_left (by rw [hupre]; omega), List.getElem?_eq_getElem (by rw [hupre]; omega),
      hn0 i hi]
    congr 1
    rw [hw m (n0 + i) (by omega)]
    rfl

end

end GelfondSarnak.PisotNumeration
