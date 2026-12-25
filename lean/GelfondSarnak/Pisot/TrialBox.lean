import GelfondSarnak.Pisot.TrialShift

/-!
# Boxes for the first and the second word (Appendix E, proof of Lemma `d:pisot-trial`)

"Let `N₀` be the number of `p^{−1}ℤ^d`-translates of the box … The second ray is an affine image
`qx + z` of the first: its points at the test levels form a translated mesh of the box centers. …
the proportion of mesh points failing one of the finitely many tests is small; a box whose second
point passes every test exists."

* `exists_good_mesh`: the union bound over finitely many test windows.
* `ResetData.nearBox_mul`: a box for `x` at the level `H` with center `(ctr + c₀)/p` puts `p x` in
  the reset box at `H`.
* `ResetData.nearBox_affine`: a box for `x` gives the point of `qx + z` at the level `h ≤ H` as the
  image of a mesh point under `A^{H−h}`, up to an error `q A₀^{H−h} ε_b`.
* `bandWord_of_window`: the reset word `ω = rev(W 0^E)` forces the band word `W`.
* `exists_residue`: residues `c₀` with `q c₀ ≡ c'` modulo `p`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: with at most `η p^d` failing mesh points
for each test and `N η < 1`, some mesh point passes `N` tests. -/
theorem exists_good_mesh {T g₀ p N : ℕ} (hp : 0 < p) {ctr : Fin (dimP β) → ℝ} {ε η : ℝ}
    (hcount : ∀ (n : ℕ) (y₀ : Fin (dimP β) → ℝ),
      ((((Finset.univ : Finset (Fin (dimP β) → Fin p)).filter fun c =>
        ∀ i : Fin T, ∃ j, ε ≤ dZ ((Amul^[n + (i : ℕ) * g₀] (meshV p y₀ c)) j - ctr j)).card :
          ℕ) : ℝ) ≤ η * (p : ℝ) ^ dimP β)
    (hNη : (N : ℝ) * η < 1) (tops : ℕ → ℕ) (y₀ : Fin (dimP β) → ℝ) :
    ∃ c : Fin (dimP β) → Fin p, ∀ t, t < N → ∃ i : Fin T, ∀ j,
      dZ ((Amul^[tops t + (i : ℕ) * g₀] (meshV p y₀ c)) j - ctr j) < ε := by
  by_contra hcon
  push Not at hcon
  set bad : ℕ → Finset (Fin (dimP β) → Fin p) := fun t =>
    (Finset.univ : Finset (Fin (dimP β) → Fin p)).filter fun c =>
      ∀ i : Fin T, ∃ j, ε ≤ dZ ((Amul^[tops t + (i : ℕ) * g₀] (meshV p y₀ c)) j - ctr j)
    with hbad
  have hsub : (Finset.univ : Finset (Fin (dimP β) → Fin p)) ⊆ (Finset.range N).biUnion bad := by
    intro c _
    obtain ⟨t, ht, hc⟩ := hcon c
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 ht,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.range N) (t := bad)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
  have h3 : ((∑ t ∈ Finset.range N, (bad t).card : ℕ) : ℝ) ≤ N * (η * (p : ℝ) ^ dimP β) := by
    push_cast
    calc ∑ t ∈ Finset.range N, ((bad t).card : ℝ)
        ≤ ∑ _t ∈ Finset.range N, η * (p : ℝ) ^ dimP β :=
          Finset.sum_le_sum fun t _ => hcount (tops t) y₀
      _ = N * (η * (p : ℝ) ^ dimP β) := by simp
  have h4 : ((p ^ dimP β : ℕ) : ℝ) ≤ N * (η * (p : ℝ) ^ dimP β) :=
    (Nat.cast_le.2 (h1.trans h2)).trans h3
  have hpd : (0 : ℝ) < (p : ℝ) ^ dimP β := by positivity
  have h5 : (N : ℝ) * (η * (p : ℝ) ^ dimP β) < (p : ℝ) ^ dimP β := by
    rw [← mul_assoc]; exact mul_lt_of_lt_one_left hpd hNη
  push_cast at h4
  linarith

theorem box_decomp {y P : Fin (dimP β) → ℝ} {εb : ℝ} (h : ∀ j, dZ (y j - P j) < εb) :
    ∃ m : Fin (dimP β) → ℤ, ∀ j, |y j - P j - m j| < εb :=
  ⟨fun j => round (y j - P j), fun j => h j⟩

omit [Fact (IsIntegral ℤ β)] in
/-- Residues `c₀` with `q c₀ ≡ c'` modulo `p`. -/
theorem exists_residue {p q d : ℕ} (hp : 0 < p) (hpq : Nat.Coprime q p) (c' : Fin d → Fin p) :
    ∃ c₀ : Fin d → Fin p, ∀ j, ∃ t : ℤ, (q : ℝ) * ((c₀ j : ℕ) : ℝ) = ((c' j : ℕ) : ℝ) + p * t := by
  have h : ∀ j, ∃ m < p, q * m % p = (c' j : ℕ) % p := fun j =>
    Nat.exists_mul_mod_eq_of_coprime _ hpq hp.ne'
  choose m hm hmod using h
  refine ⟨fun j => ⟨m j, hm j⟩, fun j => ⟨(q * m j / p : ℕ), ?_⟩⟩
  have h1 := Nat.div_add_mod (q * m j) p
  rw [hmod j, Nat.mod_eq_of_lt (c' j).2] at h1
  have h2 : ((q * m j : ℕ) : ℝ) = ((p * (q * m j / p) + (c' j : ℕ) : ℕ) : ℝ) := by rw [h1]
  push_cast at h2
  simp only [Int.cast_natCast]
  linarith

namespace ResetData

variable {ω : List ℕ} (D : ResetData β ω)

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: a box of radius `ε_b ≤ ε/p` around
`(ctr + c₀)/p` for the point of `x` at `H` puts `p x` in the reset box at `H`. -/
theorem nearBox_mul {p : ℕ} (hp : 0 < p) {x εb : ℝ} {H : ℕ} (c₀ : Fin (dimP β) → ℤ)
    (hbox : ∀ j, dZ (physPoint β (-(x / β ^ H)) j - (D.ctr j + c₀ j) / p) < εb)
    (hεb : p * εb ≤ D.ε) : ∃ c, D.NearBox (p * x) H c D.ε := by
  obtain ⟨m, hm⟩ := box_decomp (y := physPoint β (-(x / β ^ H)))
    (P := fun j => (D.ctr j + c₀ j) / p) hbox
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨fun j => c₀ j + (p : ℤ) * m j, fun j => ?_⟩
  have e : physPoint β (-(p * x / β ^ H)) j - D.ctr j - ((c₀ j + (p : ℤ) * m j : ℤ) : ℝ) =
      p * (physPoint β (-(x / β ^ H)) j - (D.ctr j + c₀ j) / p - m j) := by
    simp only [physPoint, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos hp']
  calc (p : ℝ) * |physPoint β (-(x / β ^ H)) j - (D.ctr j + c₀ j) / p - m j| < p * εb :=
        mul_lt_mul_of_pos_left (hm j) hp'
    _ ≤ D.ε := hεb

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: a box for `x` at the level `H` with
center `(ctr₁ + c₀)/p`, `q c₀ ≡ c'`, gives the point of `qx + z` at a level `h ≤ H` as
`A^{H−h}` of the mesh point `y₀ + c'/p`, up to integers and an error `q A₀^{H−h} ε_b`; a passed
mesh test puts `qx + z` in the reset box with margin `ε/4`. -/
theorem nearBox_affine (hβ : 1 < β) {p q : ℕ} (hp : 0 < p) {x z εb A₀ : ℝ} {H h : ℕ}
    (hhH : h ≤ H) (ctr₁ : Fin (dimP β) → ℝ) (c₀ c' : Fin (dimP β) → Fin p)
    (hcc : ∀ j, ∃ t : ℤ, (q : ℝ) * ((c₀ j : ℕ) : ℝ) = ((c' j : ℕ) : ℝ) + p * t)
    (hbox : ∀ j, dZ (physPoint β (-(x / β ^ H)) j - (ctr₁ j + ((c₀ j : ℕ) : ℝ)) / p) < εb)
    (hA : ∀ (n : ℕ) (l : Fin (dimP β) → ℝ) (r : ℝ), (∀ k, |l k| ≤ r) →
      ∀ j, |(Amul^[n] l) j| ≤ A₀ ^ n * r)
    (herr : q * (A₀ ^ (H - h) * εb) ≤ D.ε / 8)
    (hmesh : ∀ j, dZ ((Amul^[H - h] (meshV p (fun j => q * ctr₁ j / p +
      physPoint β (-(z / β ^ H)) j) c')) j - D.ctr j) < D.ε / 8) :
    ∃ c, D.NearBox (q * x + z) h c (D.ε / 4) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := hp'.ne'
  obtain ⟨m, hm⟩ := box_decomp (y := physPoint β (-(x / β ^ H)))
    (P := fun j => (ctr₁ j + ((c₀ j : ℕ) : ℝ)) / p) hbox
  choose t ht using hcc
  set y₀ : Fin (dimP β) → ℝ := fun j => q * ctr₁ j / p + physPoint β (-(z / β ^ H)) j with hy₀
  set err : Fin (dimP β) → ℝ := fun j =>
    physPoint β (-(x / β ^ H)) j - (ctr₁ j + ((c₀ j : ℕ) : ℝ)) / p - m j with herrdef
  set N : Fin (dimP β) → ℤ := fun j => t j + q * m j with hN
  have key : physPoint β (-((q * x + z) / β ^ H)) =
      meshV p y₀ c' + (fun j => (N j : ℝ)) + (q : ℝ) • err := by
    funext j
    have h1 : physPoint β (-((q * x + z) / β ^ H)) j =
        q * physPoint β (-(x / β ^ H)) j + physPoint β (-(z / β ^ H)) j := by
      unfold physPoint; ring
    have h3 : ((c' j : ℕ) : ℝ) / p = q * ((c₀ j : ℕ) : ℝ) / p - t j := by
      rw [ht j]; field_simp; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, meshV, hy₀, herrdef, hN, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
    rw [h1, h3]
    ring
  have hlev := physPoint_level hβ (q * x + z) hhH
  rw [key, Amul_iterate_add, Amul_iterate_add, Amul_iterate_smul, Amul_iterate_intCast] at hlev
  set n := H - h with hn
  set M := Amul^[n] (meshV p y₀ c') with hM
  refine ⟨fun j => round (M j - D.ctr j) + (AmulZ^[n] N) j, fun j => ?_⟩
  have herrj : |(Amul^[n] err) j| ≤ A₀ ^ n * εb := hA n err εb (fun k => (hm k).le) j
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [hlev]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
  have hmj := hmesh j
  unfold dZ at hmj
  calc |M j + ((AmulZ^[n] N j : ℤ) : ℝ) + q * (Amul^[n] err) j - D.ctr j -
        ((round (M j - D.ctr j) : ℤ) + ((AmulZ^[n] N j : ℤ) : ℝ))|
      = |(M j - D.ctr j - round (M j - D.ctr j)) + q * (Amul^[n] err) j| := by ring_nf
    _ ≤ |M j - D.ctr j - round (M j - D.ctr j)| + |q * (Amul^[n] err) j| := abs_add_le _ _
    _ < D.ε / 8 + D.ε / 8 := by
        refine add_lt_add_of_lt_of_le hmj ?_
        rw [abs_mul, abs_of_nonneg hq0]
        exact (mul_le_mul_of_nonneg_left herrj hq0).trans herr
    _ = D.ε / 4 := by ring

end ResetData

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: the reset word `rev(W 0^E)` at the level
`k + C₀ + J₀ + K + E` forces the band word `W` of length `2C₀` at the center `k`. -/
theorem bandWord_of_window (hP : IsPisot β) {W : List (Dig β)} {E : ℕ}
    (D : ResetData β ((W ++ zs β E).map Fin.val).reverse) {x : ℝ} (hx : 0 ≤ x) {k C₀ : ℕ}
    (hk : C₀ ≤ k) (hW : W.length = 2 * C₀) {c : Fin (dimP β) → ℤ}
    (hb : D.NearBox x (k + C₀ + D.J₀ + D.K + E) c D.ε) : bandWord β x k C₀ = W := by
  have hlen : (W ++ zs β E).length = 2 * C₀ + E := by
    simp [hW, zs, zeros_length]
  obtain ⟨hw, -⟩ := D.window hP hx (by omega) hb
  have hd : ∀ i (hi : i < W.length), digitAt β x (k - C₀ + (0 + i)) = (W[i] : ℕ) := by
    intro i hi
    have := hw i (by omega)
    rw [show k + C₀ + D.J₀ + D.K + E - D.J₀ - D.K - (W ++ zs β E).length + i = k - C₀ + (0 + i)
      by omega] at this
    rw [this, List.getElem_append_left]
  have h1 := mid_band_eq_word (x := x) (k := k) (C₀ := C₀) (c := 0) W (by omega) hd
  rw [mid_eq, List.drop_zero, zero_add, hW, Nat.sub_zero,
    List.take_of_length_le (by rw [length_bandWord (β := β) x k C₀])] at h1
  exact h1

end

end GelfondSarnak.Pisot
