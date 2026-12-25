import GelfondSarnak.PisotNumeration.CCubeKGood

/-!
# Goodness of regular bases (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`. `ccubeK_step`: along an allowed orbit
step every vertex has the changed words at the moved centers and the same readings at the other
bands (`ccubeK_vertex_orbit`). `ccubeK_good`: a regular base is good for the orbit structure of
`CCubeOrbit` (types flip exactly, phase identity `G(x' + t_v) = G(x') e(a_v)`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {r J N : ℕ}

theorem ccubeK_sign_cases {η : Fin N → ℤ} (hη : η ∈ ccubeSigns N) (v : Fin N) :
    η v = -1 ∨ η v = 0 ∨ η v = 1 := ccube_mem_signs.1 hη v

/-- The orbit step at one vertex. -/
theorem ccubeK_step (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {W : ℕ} {D : CCubeKData J N}
    (hD : CCubeKValid β W D) (hex : ∀ q : CTorV β, (ccubeWords (2 * W) q).Nonempty)
    {c : Fin r → CTorV β} {y : Fin J → CTorV β} {x : CTorV β}
    (hreg : CCubeKReg β J₀ a ε c₀ W D c y x) {η : Fin N → ℤ} (hη : η ∈ ccubeSigns N)
    (hal : CCubeAllowed (ccubeKFw W D c y) (ccubeKBw W D c y) x η) (ω : Fin J → Bool)
    (j : Fin r) :
    (∀ v, η v ≠ 0 → ∀ w ∈ ccubeWords (2 * W)
        (ccubeKVtx c y (ccubeShift (ccubeKTrans D) x η) ω j),
        CCubeHas (ccubeKCh W D c y x η ω j v).1 (ccubeKCh W D c y x η ω j v).2.2 w) ∧
      ∀ v₀, η v₀ = 0 → ∀ (q : ℕ) (Q : List ℕ), D.lo v₀ ≤ q → q + Q.length ≤ D.hi v₀ →
        ((∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y (ccubeShift (ccubeKTrans D) x η) ω j),
            CCubeHas q Q w) ↔
          ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x ω j), CCubeHas q Q w) := by
  classical
  obtain ⟨hDref, hDext, hDs, hDband, hDdisj⟩ := hD
  obtain ⟨m, yy, hm2W, hmlo, hyy, hzy, hgen, hroom⟩ := hreg ω j
  set n' := 2 * W - (m + J₀) with hn'
  have h2W : 2 * W = m + J₀ + n' := by omega
  set S := Finset.univ.filter fun v : Fin N => η v ≠ 0 with hS
  set E := ccubeKCh W D c y x η ω j with hEdef
  -- the changes are valid bands
  have hEband : ∀ v ∈ S, CCubeKChange β (2 * W) (E v) ∧ D.lo v ≤ (E v).1 ∧
      (E v).1 + (E v).2.1.length ≤ D.hi v ∧ ccubeKDelta β (E v) = (η v : ℝ) * D.s v ∧
      ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x ω j), CCubeHas (E v).1 (E v).2.1 w := by
    intro v hv
    have hv' : η v ≠ 0 := (Finset.mem_filter.1 hv).2
    rcases ccubeK_sign_cases hη v with h | h | h
    · -- backward
      have hb : x ∈ ccubeKBw W D c y v := by
        rcases hal v with h' | ⟨h', -⟩ | ⟨-, h'⟩
        · exact absurd h' hv'
        · rw [h] at h'; exact absurd h' (by norm_num)
        · exact h'
      have hE : E v = ccubeKRev (if j.val = 0 then D.ref v ω else ccubeKExtCh W D c y x v j false) := by
        simp only [hEdef, ccubeKCh, h]; norm_num
      by_cases hj : j.val = 0
      · rw [hE, ite_eq_left hj]
        have hb' := hDref v ω
        refine ⟨ccubeK_change_rev hb'.1, hb'.2.1, ?_, ?_, ?_⟩
        · simp only [ccubeKRev]; rw [hb'.1.2.2.1]; exact hb'.2.2.1
        · rw [ccubeK_delta_rev hb'.1.2.2.1, hb'.2.2.2, h]; push_cast; ring
        · intro w hw
          have := hb.1 j hj ω w hw
          simpa [ccubeKRev] using this
      · rw [hE, ite_eq_right hj]
        obtain ⟨hmem, hall⟩ := ccubeK_extCh_spec hb hj
        have hb' := hDext v _ hmem
        refine ⟨ccubeK_change_rev hb'.1, hb'.2.1, ?_, ?_, ?_⟩
        · simp only [ccubeKRev]; rw [hb'.1.2.2.1]; exact hb'.2.2.1
        · rw [ccubeK_delta_rev hb'.1.2.2.1, hb'.2.2.2, h]; push_cast; ring
        · intro w hw
          have := hall ω w hw
          simpa [ccubeKRev] using this
    · exact absurd h hv'
    · -- forward
      have hf : x ∈ ccubeKFw W D c y v := by
        rcases hal v with h' | ⟨-, h'⟩ | ⟨h', -⟩
        · exact absurd h' hv'
        · exact h'
        · rw [h] at h'; exact absurd h' (by norm_num)
      have hE : E v = if j.val = 0 then D.ref v ω else ccubeKExtCh W D c y x v j true := by
        simp only [hEdef, ccubeKCh, h, ↓reduceIte]
      by_cases hj : j.val = 0
      · rw [hE, ite_eq_left hj]
        have hb' := hDref v ω
        refine ⟨hb'.1, hb'.2.1, hb'.2.2.1, by rw [hb'.2.2.2, h]; simp, ?_⟩
        intro w hw
        have := hf.1 j hj ω w hw
        simpa using this
      · rw [hE, ite_eq_right hj]
        obtain ⟨hmem, hall⟩ := ccubeK_extCh_spec hf hj
        have hb' := hDext v _ hmem
        refine ⟨hb'.1, hb'.2.1, hb'.2.2.1, by rw [hb'.2.2.2, h]; simp, ?_⟩
        intro w hw
        have := hall ω w hw
        simpa using this
  -- the total shift
  have hsumS : ∑ v ∈ S, ccubeKDelta β (E v) = ∑ v, (η v : ℝ) * D.s v := by
    rw [Finset.sum_congr rfl fun v hv => (hEband v hv).2.2.2.1, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h]; simp
  have hpt : ccubeKVtx c y (ccubeShift (ccubeKTrans D) x η) ω j =
      ccubeKVtx c y x ω j + ctorProj (physPoint β (-∑ v ∈ S, ccubeKDelta β (E v))) := by
    rw [ccubeK_shift_eq, ccubeK_vtx_add, hsumS]
  have hsmall : ∀ k, |physPoint β (-(β ^ m * ∑ v ∈ S, ccubeKDelta β (E v))) k| < ε / 2 := by
    intro k
    rw [hsumS]
    have hb : |∑ v, (η v : ℝ) * D.s v| ≤ ∑ v, D.s v := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [abs_mul, abs_of_pos (hDs v)]
      have : |(η v : ℝ)| ≤ 1 := by
        rcases ccubeK_sign_cases hη v with h | h | h <;> simp [h]
      nlinarith [hDs v]
    have hβm : 0 < β ^ m := pow_pos (by linarith [hP.2.1]) m
    simp only [physPoint, abs_mul, abs_neg]
    calc |β ^ m| * |∑ v, (η v : ℝ) * D.s v| * |eta β k|
        ≤ β ^ m * (∑ v, D.s v) * |eta β k| := by
          rw [abs_of_pos hβm]
          gcongr
      _ < ε / 2 := hroom k
  have hex' : ∀ q : CTorV β, (ccubeWords (m + J₀ + n') q).Nonempty := by
    rw [← h2W]; exact hex
  have hE' : ∀ v ∈ S, CCubeKChange β (m + J₀ + n') (E v) ∧ m + J₀ ≤ (E v).1 ∧
      ∀ w ∈ ccubeWords (m + J₀ + n') (ccubeKVtx c y x ω j), CCubeHas (E v).1 (E v).2.1 w := by
    intro v hv
    obtain ⟨h1, h2, -, -, h5⟩ := hEband v hv
    rw [← h2W]
    exact ⟨h1, (hmlo v).trans h2, h5⟩
  have hdisj : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → CCubeKDisj (E v).1 (E v).2.1 (E v').1 (E v').2.1 := by
    intro v hv v' hv' hne
    obtain ⟨-, h2, h3, -⟩ := hEband v hv
    obtain ⟨-, h2', h3', -⟩ := hEband v' hv'
    unfold CCubeKDisj
    rcases hDdisj v v' hne with h | h <;> omega
  have hmain := ccubeK_vertex_orbit hP hmark hex' hyy hzy hgen S E hE' hdisj hsmall
  rw [← hpt, ← h2W] at hmain
  refine ⟨fun v hv => hmain.1 v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩), ?_⟩
  intro v₀ hv₀ q Q hq1 hq2
  refine hmain.2 q Q ((hmlo v₀).trans hq1) (by have := (hDband v₀).2; omega) fun v hv => ?_
  have hne : v ≠ v₀ := fun h => (Finset.mem_filter.1 hv).2 (h ▸ hv₀)
  obtain ⟨-, h2, h3, -⟩ := hEband v hv
  unfold CCubeKDisj
  rcases hDdisj v v₀ hne with h | h <;> omega

/-- At a center with `η_v = 0` the domains are unchanged along the step. -/
theorem ccubeK_dom_pres (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {W : ℕ} {D : CCubeKData J N}
    (hD : CCubeKValid β W D) (hex : ∀ q : CTorV β, (ccubeWords (2 * W) q).Nonempty)
    {c : Fin r → CTorV β} {y : Fin J → CTorV β} {x : CTorV β}
    (hreg : CCubeKReg β J₀ a ε c₀ W D c y x) {η : Fin N → ℤ} (hη : η ∈ ccubeSigns N)
    (hal : CCubeAllowed (ccubeKFw W D c y) (ccubeKBw W D c y) x η) (v : Fin N) (hv : η v = 0)
    (b : Bool) :
    ccubeShift (ccubeKTrans D) x η ∈ ccubeKDom W D c y b v ↔ x ∈ ccubeKDom W D c y b v := by
  have key : ∀ ω j (e : ℕ × List ℕ × List ℕ), CCubeKBand β (2 * W) D v e →
      ((∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y (ccubeShift (ccubeKTrans D) x η) ω j),
          CCubeHas e.1 (if b then e.2.1 else e.2.2) w) ↔
        ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x ω j),
          CCubeHas e.1 (if b then e.2.1 else e.2.2) w) := by
    intro ω j e he
    refine (ccubeK_step hP hmark hD hex hreg hη hal ω j).2 v hv _ _ he.2.1 ?_
    have h1 := he.2.2.1
    have h2 := he.1.2.2.1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  simp only [ccubeKDom, Set.mem_ofPred_eq]
  refine and_congr ?_ ?_
  · exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun ω =>
      key ω j _ (hD.1 v ω)
  · refine forall_congr' fun j => forall_congr' fun _ => ?_
    constructor
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, fun ω => (key ω j e (hD.2.1 v e he)).1 (h ω)⟩
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, fun ω => (key ω j e (hD.2.1 v e he)).2 (h ω)⟩

/-- The moved base lies in the opposite domain at a moved center. -/
theorem ccubeK_dom_moved (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {W : ℕ} {D : CCubeKData J N}
    (hD : CCubeKValid β W D) (hex : ∀ q : CTorV β, (ccubeWords (2 * W) q).Nonempty)
    {c : Fin r → CTorV β} {y : Fin J → CTorV β} {x : CTorV β}
    (hreg : CCubeKReg β J₀ a ε c₀ W D c y x) {η : Fin N → ℤ} (hη : η ∈ ccubeSigns N)
    (hal : CCubeAllowed (ccubeKFw W D c y) (ccubeKBw W D c y) x η) (v : Fin N) (b : Bool)
    (hv : η v = if b then -1 else 1) (hx : x ∈ ccubeKDom W D c y (!b) v) :
    ccubeShift (ccubeKTrans D) x η ∈ ccubeKDom W D c y b v := by
  have hv0 : η v ≠ 0 := by cases b <;> simp [hv]
  have hst := fun ω j => (ccubeK_step hP hmark hD hex hreg hη hal ω j).1 v hv0
  refine ⟨fun j hj ω w hw => ?_, fun j hj => ⟨ccubeKExtCh W D c y x v j (!b),
    (ccubeK_extCh_spec hx hj).1, fun ω w hw => ?_⟩⟩
  · have := hst ω j w hw
    cases b
    · simp only [ccubeKCh, hv, ↓reduceIte, ite_eq_left hj] at this
      simpa using this
    · simp only [ccubeKCh, hv, ite_eq_left hj] at this
      norm_num at this
      simpa [ccubeKRev] using this
  · have := hst ω j w hw
    cases b
    · simp only [ccubeKCh, hv, ↓reduceIte, ite_eq_right hj] at this
      simpa using this
    · simp only [ccubeKCh, hv, ite_eq_right hj] at this
      norm_num at this
      simpa [ccubeKRev] using this

end GelfondSarnak.PisotNumeration
