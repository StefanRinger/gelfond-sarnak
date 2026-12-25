import GelfondSarnak.PisotNumeration.CFOrbStatement
import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.Pi

/-!
# Density over shifts and cylinder approximation on the orbit closure

Paper, the concluding paragraph of Theorem `c:residue-orbits`, used at the end of the proof
of Theorem `c:finite-state-orbit`: "Uniform-in-shift bounds pass to every point of `X_a` by
density, since finite sums are continuous on the orbit closure. Continuous `F` by uniform
cylinder approximation: take the sample limit first, then the approximation limit."

For a sequence `a : ℕ → ℂ` with finitely many values:

* `cfOrb_prefix`: every prefix of a point of `X_a` occurs in `a` (density of the shift orbit);
* `cfOrb_sum_closure`: a bound for finite sums of cylinder readouts along all shifts `T^b a`
  holds at every point of `X_a`;
* `cfOrb_shift_mem`: `X_a` is shift invariant;
* `cfOrb_isCompact`, `cfOrb_cyl_approx`: `X_a` is compact, and every `F` continuous on `X_a` is
  a uniform limit of cylinder readouts bounded by a common bound for `F`;
* `cfOrb_cyl_trunc`: a cylinder agrees on `X_a` with a globally bounded one.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology

variable {a : ℕ → ℂ}

theorem cfOrb_shift_shift (m b : ℕ) (x : ℕ → ℂ) :
    cfOrbShift m (cfOrbShift b x) = cfOrbShift (b + m) x := by
  funext i; simp only [cfOrbShift, Nat.add_assoc]

theorem cfOrb_continuous_shift (m : ℕ) : Continuous (cfOrbShift m) :=
  continuous_pi fun i => continuous_apply (m + i)

/-- The orbit closure is shift invariant. -/
theorem cfOrb_shift_mem {x : ℕ → ℂ} (hx : x ∈ cfOrbClosure a) (m : ℕ) :
    cfOrbShift m x ∈ cfOrbClosure a := by
  have h := image_closure_subset_closure_image (cfOrb_continuous_shift m) ⟨x, hx, rfl⟩
  refine closure_mono ?_ h
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact ⟨b + m, (cfOrb_shift_shift m b a).symm⟩

theorem cfOrb_self_mem (b : ℕ) : cfOrbShift b a ∈ cfOrbClosure a :=
  subset_closure ⟨b, rfl⟩

/-- Paper, c:residue-orbits (closing paragraph): every prefix of a point of the orbit closure
of a finitely-valued sequence occurs in the sequence. -/
theorem cfOrb_prefix (ha : (Set.range a).Finite) {x : ℕ → ℂ} (hx : x ∈ cfOrbClosure a)
    (N : ℕ) : ∃ b : ℕ, ∀ i < N, x i = a (b + i) := by
  let f : (ℕ → ℂ) → (Fin N → ℂ) := fun y i => y i
  have hf : Continuous f := continuous_pi fun i => continuous_apply (i : ℕ)
  have himg : f '' Set.range (fun b : ℕ => cfOrbShift b a) ⊆
      Set.pi Set.univ fun _ => Set.range a := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩ i _
    exact ⟨b + i, rfl⟩
  have hfin : (f '' Set.range (fun b : ℕ => cfOrbShift b a)).Finite :=
    (Set.Finite.pi (t := fun _ : Fin N => Set.range a) fun _ => ha).subset himg
  have hx' : f x ∈ f '' Set.range (fun b : ℕ => cfOrbShift b a) := by
    have := image_closure_subset_closure_image hf ⟨x, hx, rfl⟩
    rwa [hfin.isClosed.closure_eq] at this
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hx'
  refine ⟨b, fun i hi => ?_⟩
  have := congrFun hb ⟨i, hi⟩
  simpa [f, cfOrbShift] using this.symm

/-- The values of a point of the orbit closure are values of the sequence. -/
theorem cfOrb_mem_range (ha : (Set.range a).Finite) {x : ℕ → ℂ} (hx : x ∈ cfOrbClosure a)
    (i : ℕ) : x i ∈ Set.range a := by
  obtain ⟨b, hb⟩ := cfOrb_prefix ha hx (i + 1)
  exact ⟨b + i, (hb i (by omega)).symm⟩

/-- Paper, c:residue-orbits (closing paragraph): a bound for finite sums of cylinder readouts
along all shifts `T^b a`, `b ≥ 0`, holds at every point of the orbit closure. -/
theorem cfOrb_sum_closure (ha : (Set.range a).Finite) (I : Finset ℕ) (g : ℕ → ℂ) (p : ℕ → ℕ)
    {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {B : ℝ}
    (hB : ∀ b : ℕ, ‖∑ n ∈ I, g n * cfOrbCyl Φ (cfOrbShift (p n) (cfOrbShift b a))‖ ≤ B)
    {x : ℕ → ℂ} (hx : x ∈ cfOrbClosure a) :
    ‖∑ n ∈ I, g n * cfOrbCyl Φ (cfOrbShift (p n) x)‖ ≤ B := by
  obtain ⟨b, hb⟩ := cfOrb_prefix ha hx (∑ n ∈ I, (p n + h))
  convert hB b using 3 with n hn
  unfold cfOrbCyl cfOrbShift
  congr 1
  refine congrArg Φ (funext fun j => ?_)
  have hle : p n + h ≤ ∑ n ∈ I, (p n + h) :=
    Finset.single_le_sum (f := fun n => p n + h) (fun _ _ => Nat.zero_le _) hn
  rw [hb _ (by have := j.2; omega)]

/-! ### Compactness and cylinder approximation -/

/-- The orbit closure of a finitely-valued sequence is compact. -/
theorem cfOrb_isCompact (ha : (Set.range a).Finite) : IsCompact (cfOrbClosure a) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.range a) :=
    isCompact_univ_pi fun _ => ha.isCompact
  refine hK.of_isClosed_subset isClosed_closure fun x hx i _ => cfOrb_mem_range ha hx i

/-- Paper, c:residue-orbits (closing paragraph), "uniform cylinder approximation": a function
continuous on the orbit closure is a uniform limit there of cylinder readouts bounded by any
bound of the function on `X_a`. -/
theorem cfOrb_cyl_approx (ha : (Set.range a).Finite) {F : (ℕ → ℂ) → ℂ}
    (hF : ContinuousOn F (cfOrbClosure a)) {B : ℝ} (hB : ∀ x ∈ cfOrbClosure a, ‖F x‖ ≤ B)
    (hB0 : 0 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℕ) (Φ : (Fin H → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ B) ∧
      ∀ x ∈ cfOrbClosure a, ‖F x - cfOrbCyl Φ x‖ ≤ η := by
  classical
  set K := cfOrbClosure a with hKdef
  let Φ : (H : ℕ) → (Fin H → ℂ) → ℂ := fun H u =>
    if h : ∃ y ∈ K, (fun j : Fin H => y j) = u then F h.choose else 0
  have hΦb : ∀ H u, ‖Φ H u‖ ≤ B := by
    intro H u
    simp only [Φ]
    split_ifs with h
    · exact hB _ h.choose_spec.1
    · simpa using hB0
  by_contra hcon
  push Not at hcon
  have hbad : ∀ H, ∃ x ∈ K, η < ‖F x - cfOrbCyl (Φ H) x‖ := fun H => hcon H (Φ H) (hΦb H)
  choose xs hxsK hxs using hbad
  have hex : ∀ H, ∃ y ∈ K, (fun j : Fin H => y j) = (fun j : Fin H => xs H j) :=
    fun H => ⟨xs H, hxsK H, rfl⟩
  set ys : ℕ → ℕ → ℂ := fun H => (hex H).choose with hysdef
  have hysK : ∀ H, ys H ∈ K := fun H => (hex H).choose_spec.1
  have hys : ∀ H, cfOrbCyl (Φ H) (xs H) = F (ys H) := fun H => by
    simp only [cfOrbCyl, Φ, hex H, ↓reduceDIte]
    rfl
  have hagree : ∀ H, ∀ j < H, ys H j = xs H j := fun H j hj =>
    congrFun (hex H).choose_spec.2 ⟨j, hj⟩
  have hcK := cfOrb_isCompact ha
  obtain ⟨x, hxK, φ, hφ, hx⟩ := hcK.tendsto_subseq hxsK
  obtain ⟨y, hyK, ψ, hψ, hy⟩ := hcK.tendsto_subseq (x := ys ∘ φ) fun n => hysK _
  have hxψ : Tendsto (fun k => xs (φ (ψ k))) atTop (𝓝 x) := hx.comp hψ.tendsto_atTop
  have hxy : x = y := by
    funext j
    have h1 : Tendsto (fun k => xs (φ (ψ k)) j) atTop (𝓝 (x j)) :=
      ((continuous_apply j).tendsto x).comp hxψ
    have h2 : Tendsto (fun k => ys (φ (ψ k)) j) atTop (𝓝 (y j)) :=
      ((continuous_apply j).tendsto y).comp hy
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [eventually_gt_atTop j] with k hk
    exact (hagree _ j (lt_of_lt_of_le hk ((hφ.comp hψ).id_le k))).symm
  have hFx : Tendsto (fun k => F (xs (φ (ψ k)))) atTop (𝓝 (F x)) :=
    (hF x hxK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxψ, Eventually.of_forall fun k => hxsK _⟩)
  have hFy : Tendsto (fun k => F (ys (φ (ψ k)))) atTop (𝓝 (F y)) :=
    (hF y hyK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hy, Eventually.of_forall fun k => hysK _⟩)
  have hF1 := hFx.sub hFy
  rw [hxy, sub_self] at hF1
  have hev := hF1.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < η by simpa using hη))
  obtain ⟨k, hk⟩ := hev.exists
  have h := hxs (φ (ψ k))
  rw [hys] at h
  exact absurd hk (not_lt.mpr h.le)

/-! ### Truncation of a cylinder to the value set -/

open Classical in
/-- The cylinder `Φ` truncated to readouts with values in the finite set `V` (zero elsewhere). -/
def cfOrbTrunc {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (V : Finset ℂ) : (Fin h → ℂ) → ℂ :=
  fun y => if ∀ j, y j ∈ V then Φ y else 0

/-- A bound for the truncated cylinder. -/
def cfOrbTruncBound {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (V : Finset ℂ) : ℝ :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin h => V), ‖Φ y‖

theorem cfOrb_truncBound_nonneg {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (V : Finset ℂ) :
    0 ≤ cfOrbTruncBound Φ V :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem cfOrb_trunc_le {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (V : Finset ℂ) (y : Fin h → ℂ) :
    ‖cfOrbTrunc Φ V y‖ ≤ cfOrbTruncBound Φ V := by
  classical
  unfold cfOrbTrunc
  split_ifs with hy
  · exact Finset.single_le_sum (f := fun y => ‖Φ y‖) (fun _ _ => norm_nonneg _)
      (Fintype.mem_piFinset.2 hy)
  · simpa using cfOrb_truncBound_nonneg Φ V

theorem cfOrb_trunc_eq {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {V : Finset ℂ} {y : Fin h → ℂ}
    (hy : ∀ j, y j ∈ V) : cfOrbTrunc Φ V y = Φ y := by
  classical
  simp [cfOrbTrunc, hy]

/-- On every point whose values lie in `V`, the cylinder and its truncation agree. -/
theorem cfOrb_cyl_trunc {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {V : Finset ℂ} {x : ℕ → ℂ}
    (hx : ∀ i, x i ∈ V) : cfOrbCyl (cfOrbTrunc Φ V) x = cfOrbCyl Φ x :=
  cfOrb_trunc_eq Φ fun j => hx j

end GelfondSarnak.PisotNumeration
