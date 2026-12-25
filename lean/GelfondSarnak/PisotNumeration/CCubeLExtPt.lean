import GelfondSarnak.PisotNumeration.CCubeLZero

/-!
# A successful external point (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "The strings agree outside
`[−U/2, U/2]` except on mass tending to zero. Their finite physical difference is `Δ` … Separated
trials give a common zero run in each outer band … Between these runs the forward replacement is
unique and injective by greedy uniqueness."

`ccubeL_ext_pt`: let `q` be a point whose codings of depth `2u₁` have a common lower half on a
`σ`-neighbourhood, whose codings agree with those of `q + π(physPoint(−s₀))` on two stretches
(above and below the change), and which has zero runs at `o` (upper stretch) and `o₂` (lower
stretch). Then the window `[o, o₂ + g₀)` is a valid change with shift `s₀` carried by all codings
of all points of the neighbourhood.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Agreement of codings on a stretch, from a common lower half at the depth `d`. -/
theorem ccubeL_agree_of_window (hP : IsPisot β) {q q₂ : CTorV β} {d U n : ℕ}
    (hn : d + 2 * U ≤ n) {w : List ℕ}
    (hw : ∀ κ : CTorCoding β ((ctorA β)^[d] q) (2 * U), κ.word.drop U = w)
    (hw₂ : ∀ κ : CTorCoding β ((ctorA β)^[d] q₂) (2 * U), κ.word.drop U = w)
    (κ : CTorCoding β q n) (κ₂ : CTorCoding β q₂ n) :
    (κ.word.drop (d + U)).take U = (κ₂.word.drop (d + U)).take U := by
  have key : ∀ (p : CTorV β) (κp : CTorCoding β p n),
      (∀ κ : CTorCoding β ((ctorA β)^[d] p) (2 * U), κ.word.drop U = w) →
      (κp.word.drop (d + U)).take U = w := by
    intro p κp hp
    obtain ⟨κ₀, -, hκ₀w⟩ := ccubeL_trunc hP hn κp
    obtain ⟨κ₁, -, hκ₁w⟩ := CTorCoding.restrict' hP (j := d) (k := 2 * U) rfl κ₀
    have := hp κ₁
    rw [hκ₁w, hκ₀w, List.drop_drop, List.drop_take] at this
    rw [← this]
    congr 1; omega
  rw [key q κ hw, key q₂ κ₂ hw₂]

theorem ccubeL_has_of_agree {u U o : ℕ} {P w w' : List ℕ}
    (hag : (w.drop u).take U = (w'.drop u).take U) (hu : u ≤ o) (ho : o + P.length ≤ u + U)
    (h : CCubeHas o P w) : CCubeHas o P w' := by
  unfold CCubeHas at h ⊢
  have e : ∀ x : List ℕ, (x.drop o).take P.length =
      (((x.drop u).take U).drop (o - u)).take P.length := by
    intro x
    rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega),
      show u + (o - u) = o by omega]
  rw [e] at h ⊢
  rw [← hag]; exact h

/-- Paper: c:cube (a successful external point). -/
theorem ccubeL_ext_pt (hP : IsPisot β) {s₀ σ : ℝ} (hs₀ : 0 ≤ s₀) {u₁ U d' o o₂ : ℕ}
    (q : CTorV β) {wr : List ℕ}
    (hrob : ∀ q' : CTorV β, (∀ i, dist (q' i) (q i) ≤ σ) →
      ∀ κ : CTorCoding β q' (2 * u₁), κ.word.drop u₁ = wr)
    (hup : ∀ (κ : CTorCoding β q (2 * u₁))
      (κ' : CTorCoding β (q + ctorProj (physPoint β (-s₀))) (2 * u₁)),
      (κ.word.drop u₁).take U = (κ'.word.drop u₁).take U)
    (hlow : ∀ (κ : CTorCoding β q (2 * u₁))
      (κ' : CTorCoding β (q + ctorProj (physPoint β (-s₀))) (2 * u₁)),
      (κ.word.drop (d' + U)).take U = (κ'.word.drop (d' + U)).take U)
    (hz1 : ∀ w ∈ ccubeWords (2 * u₁) q, CCubeHas o (List.replicate (g0 β) 0) w)
    (hz2 : ∀ w ∈ ccubeWords (2 * u₁) q, CCubeHas o₂ (List.replicate (g0 β) 0) w)
    (h1 : u₁ ≤ o) (h2 : o + g0 β ≤ u₁ + U) (h3 : d' + U ≤ o₂) (h4 : o + g0 β ≤ o₂)
    (h5 : o₂ + g0 β ≤ d' + U + U) (h6 : d' + U + U ≤ 2 * u₁)
    (cs : Fin (dimP β) → ℤ)
    (hcs : phys β (fun k => (cs k : ℝ)) = β ^ (o₂ + g0 β) * s₀) (Bs : ℝ)
    (hBs : ∀ σ' : Emb β, σ' ≠ realEmb β → ‖conjF β σ' (fun k => (cs k : ℝ))‖ ≤ Bs)
    (m₁ m₂ : ℝ)
    (hm₁ : ∀ c : Fin (dimP β) → ℤ,
      (∀ σ' : Emb β, σ' ≠ realEmb β → ‖conjF β σ' (fun k => (c k : ℝ))‖ ≤ 2 * ccubeLBc β) →
      |phys β (fun k => (c k : ℝ))| < m₁ → c = 0)
    (hm₂ : ∀ c : Fin (dimP β) → ℤ,
      (∀ σ' : Emb β, σ' ≠ realEmb β → ‖conjF β σ' (fun k => (c k : ℝ))‖ ≤ 2 * ccubeLBc β + Bs) →
      |phys β (fun k => (c k : ℝ))| < m₂ → c = 0)
    (hsm₁ : β ^ u₁ * s₀ + 1 / β ^ (o - u₁) < m₁)
    (hsm₂ : 1 / β ^ (d' + U + U - (o₂ + g0 β)) < m₂) :
    ∃ e ∈ ccubeLAllCh β (2 * u₁) s₀, ∀ q' : CTorV β, (∀ i, dist (q' i) (q i) ≤ σ) →
      ∀ w ∈ ccubeWords (2 * u₁) q', CCubeHas e.1 e.2.1 w := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set g := g0 β with hg
  obtain ⟨w₀, ⟨κ, rfl⟩⟩ := ccubeK_codings_exist hP (2 * u₁) q
  obtain ⟨w₁, ⟨κ', rfl⟩⟩ := ccubeK_codings_exist hP (2 * u₁) (q + ctorProj (physPoint β (-s₀)))
  have hup' := hup κ κ'
  have hlow' := hlow κ κ'
  -- the zero runs of both words
  have hz1κ := hz1 _ ⟨κ, rfl⟩
  have hz2κ := hz2 _ ⟨κ, rfl⟩
  have hz1κ' : CCubeHas o (List.replicate g 0) κ'.word :=
    ccubeL_has_of_agree hup' h1 (by simpa using h2) hz1κ
  have hz2κ' : CCubeHas o₂ (List.replicate g 0) κ'.word :=
    ccubeL_has_of_agree hlow' h3 (by simpa using h5) hz2κ
  have hlenκ : κ.word.length = 2 * u₁ := κ.length_word
  have hlenκ' : κ'.word.length = 2 * u₁ := κ'.length_word
  set ℓ := o₂ + g - o with hℓ
  set I := (κ.word.drop o).take ℓ with hI
  set I' := (κ'.word.drop o).take ℓ with hI'
  have hgI : CCubeGuarded β I :=
    ccubeL_guarded_of hβ0 κ.legal_word h4 hz1κ hz2κ (by omega)
  have hgI' : CCubeGuarded β I' :=
    ccubeL_guarded_of hβ0 κ'.legal_word h4 hz1κ' hz2κ' (by omega)
  have hIlen : I.length = ℓ := by simp [hI, hlenκ]; omega
  have hI'len : I'.length = ℓ := by simp [hI', hlenκ']; omega
  -- the restricted codings at the depth `u₁`
  obtain ⟨κr, -, hκrw⟩ := CTorCoding.restrict' hP (j := u₁) (k := 2 * u₁ - u₁) (by omega) κ
  obtain ⟨κr', -, hκr'w⟩ := CTorCoding.restrict' hP (j := u₁) (k := 2 * u₁ - u₁) (by omega) κ'
  have hpt : (ctorA β)^[u₁] (q + ctorProj (physPoint β (-s₀))) =
      (ctorA β)^[u₁] q + ctorProj (physPoint β (-(β ^ u₁ * s₀))) := by
    rw [ctorTor_iter_add_proj, Amul_iterate_physPoint, mul_neg]
  obtain ⟨κr'', -, hκr''w⟩ := CTorCoding.castPt hpt κr'
  have hval := ccubeL_window_val hP (s := β ^ u₁ * s₀) (o := o - u₁) (ℓ := ℓ)
    (L := d' + U + U - (o₂ + g)) (by positivity) κr κr''
    (by
      rw [hκr''w, hκr'w, hκrw]
      have e : ∀ x : List ℕ, (x.drop u₁).take (o - u₁) = ((x.drop u₁).take U).take (o - u₁) := by
        intro x; rw [List.take_take, min_eq_left (by omega)]
      rw [e κ'.word, e κ.word, hup'])
    (by
      rw [hκr''w, hκr'w, hκrw, List.drop_drop, List.drop_drop,
        show u₁ + (o - u₁ + ℓ) = o₂ + g by omega]
      have e : ∀ x : List ℕ, (x.drop (o₂ + g)).take (d' + U + U - (o₂ + g)) =
          ((x.drop (d' + U)).take U).drop (o₂ + g - (d' + U)) := by
        intro x
        rw [List.drop_take, List.drop_drop, show d' + U + (o₂ + g - (d' + U)) = o₂ + g by omega]
        congr 1; omega
      rw [e κ'.word, e κ.word, hlow'])
    (by omega) cs
    (by rw [hcs, ← mul_assoc, ← pow_add]; congr 2; omega) Bs hBs m₁ m₂ hm₁ hm₂ hsm₁
    (by rwa [show d' + U + U - (o₂ + g) = d' + U + U - (o₂ + g0 β) from rfl])
  rw [hκr''w, hκr'w, hκrw, List.drop_drop, List.drop_drop, show u₁ + (o - u₁) = o by omega]
    at hval
  -- the change
  set e : ℕ × List ℕ × List ℕ := (o, I, I') with he
  have hch : CCubeKChange β (2 * u₁) e := ⟨hgI, hgI', by rw [hIlen, hI'len], by
    simp only [he]; rw [hIlen]; omega⟩
  have hdelta : ccubeKDelta β e = s₀ := by
    unfold ccubeKDelta
    simp only [he]
    rw [hIlen, hval, ← mul_assoc, ← pow_add, show o - u₁ + ℓ + u₁ = o + ℓ by omega]
    field_simp
  refine ⟨e, ccubeL_mem_allCh hP hch hdelta, fun q' hq' w hw => ?_⟩
  obtain ⟨κ'', rfl⟩ := hw
  have hd := hrob q' hq' κ''
  have hσ0 : 0 ≤ σ := le_trans dist_nonneg (hq' ⟨0, dimP_pos⟩)
  have hd₀ := hrob q (fun i => by rw [dist_self]; exact hσ0) κ
  unfold CCubeHas
  simp only [he]
  rw [hIlen]
  have e : ∀ x : List ℕ, (x.drop o).take ℓ = ((x.drop u₁).drop (o - u₁)).take ℓ := by
    intro x; rw [List.drop_drop, show u₁ + (o - u₁) = o by omega]
  rw [e, hd, ← hd₀, ← e]

end GelfondSarnak.PisotNumeration
