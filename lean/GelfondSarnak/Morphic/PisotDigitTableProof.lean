import GelfondSarnak.Morphic.PisotDigits
import GelfondSarnak.Morphic.PisotOrbitTable
import GelfondSarnak.Pisot.DigitTableHeads

/-!
# The machine part of `d:pisot-pair` from its three analytic steps

Paper, Appendix E, proof of Theorem `d:pisot-pair`, paragraphs "For a future cylinder on `H`
letters …" to "We have proved the asserted approximation `Z`". `PisotDigitTable` follows from the
existence of frame data (`Pisot.PisotFrameExists`), the common-upper-word estimate
(`Pisot.CommonUpperWord`), Proposition `d:pisot-integer-change` (`Pisot.PisotIntegerChange`) and
the approximation `Z` of the orbit table (`Pisot.OrbitTableApprox`) (`pisotDigitTable_of`):

* the cylinder readouts are terminal tables on the same machine (`Pisot.cylTable`); on the
  common-upper-word event they are the actual readouts (`Pisot.cyl_eq_finalTable`);
* "To include the common factor `mD`, use the new index `n' = mDn` and expand `mD 1_{mD ∣ n'}` in
  its finite Fourier series. The proposition allows its resulting linear phases."
  (`sum_mul_index_eq`);
* "In (d:pisot-one) use the constant second output; intervals follow by subtracting prefixes,
  treating prefixes of length `o(N)` by boundedness."
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Filter Finset GelfondSarnak.Automata

open scoped ComplexConjugate

noncomputable section

/-- The finite Fourier series of `k 1_{k ∣ n}`. -/
theorem sum_exp_div_eq (k n : ℕ) (hk : 0 < k) :
    ∑ a ∈ range k, Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / k) * n)) =
      if k ∣ n then (k : ℂ) else 0 := by
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n / k)) with hζ
  have hterm : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / k) * n)) = ζ ^ a := by
    intro a
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  simp_rw [hterm]
  have hζk : ζ ^ k = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨n, ?_⟩
    push_cast
    field_simp
  split_ifs with hdvd
  · obtain ⟨r, rfl⟩ := hdvd
    have h1 : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]
      refine ⟨r, ?_⟩
      push_cast
      field_simp
    simp [h1]
  · have h1 : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨r, hr⟩ := h
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : ((n : ℂ) / k) = r := by
        have := hr
        field_simp at this ⊢
        linear_combination this
      have hnr : (n : ℂ) = r * k := by rw [← this]; field_simp
      have hnr' : (n : ℤ) = r * k := by exact_mod_cast hnr
      apply hdvd
      have : (k : ℤ) ∣ (n : ℤ) := ⟨r, by rw [hnr']; ring⟩
      exact_mod_cast this
    rw [geom_sum_eq h1, hζk, sub_self, zero_div]

/-- `∑_{n<N} X(kn) = k⁻¹ ∑_{a<k} ∑_{n'<kN} X(n') e(an'/k)`. -/
theorem sum_mul_index_eq (X : ℕ → ℂ) (k N : ℕ) (hk : 0 < k) :
    ∑ n ∈ range N, X (k * n) =
      (k : ℂ)⁻¹ * ∑ a ∈ range k, ∑ n ∈ range (k * N),
        X n * Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / k) * n)) := by
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_exp_div_eq k _ hk]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show k * (N + 1) = k * N + k by ring, Finset.sum_range_add,
      mul_add]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp only [add_zero, dvd_mul_right, ite_true]
      field_simp
    · intro r hr hr0
      have hr' : r < k := Finset.mem_range.mp hr
      have : ¬ k ∣ k * N + r := by
        intro h
        have := (Nat.dvd_add_right (dvd_mul_right k N)).mp h
        exact hr0 (Nat.eq_zero_of_dvd_of_lt this hr')
      simp [this]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h

/-- Sums supported on a bad set. -/
theorem sum_norm_le_of_bad {N : ℕ} (Q : ℕ → Prop) [DecidablePred Q] (h : ℕ → ℂ) {c : ℝ}
    (hQ : ∀ n, ¬ Q n → h n = 0) (hb : ∀ n, ‖h n‖ ≤ c) :
    ∑ n ∈ range N, ‖h n‖ ≤ c * ((range N).filter Q).card := by
  calc ∑ n ∈ range N, ‖h n‖ ≤ ∑ n ∈ range N, (if Q n then c else 0) := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs with h'
        · exact hb n
        · simp [hQ n h']
    _ = c * ((range N).filter Q).card := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Fourier step for the factor `k`: a bound for all phases at length `kN` gives a bound for the
`k`-subsampled sum with any phase. -/
theorem norm_sum_subsample_le (Y : ℕ → ℂ) {k N : ℕ} (hk : 0 < k) {ε : ℝ}
    (hY : ∀ θ : ℝ, ‖∑ n ∈ range (k * N), Y n * Complex.exp (2 * Real.pi * Complex.I * (θ * n))‖ ≤
      ε * ((k * N : ℕ) : ℝ)) (θ₀ : ℝ) :
    ‖∑ n ∈ range N, Y (k * n) * Complex.exp (2 * Real.pi * Complex.I * (θ₀ * n))‖ ≤
      ε * k * N := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set X : ℕ → ℂ := fun n => Y n * Complex.exp (2 * Real.pi * Complex.I * ((θ₀ / k) * n)) with hX
  have h1 : ∀ n, Y (k * n) * Complex.exp (2 * Real.pi * Complex.I * (θ₀ * n)) = X (k * n) := by
    intro n
    simp only [hX]
    congr 2
    push_cast
    field_simp
  simp_rw [h1]
  rw [sum_mul_index_eq X k N hk]
  have h2 : ∀ a : ℕ, ∑ n ∈ range (k * N),
      X n * Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / k) * n)) =
      ∑ n ∈ range (k * N), Y n * Complex.exp (2 * Real.pi * Complex.I *
        (((θ₀ / k + (a : ℝ) / k : ℝ) : ℂ) * n)) := by
    intro a
    apply Finset.sum_congr rfl
    intro n _
    simp only [hX, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h3 : ∀ a ∈ range k, ‖∑ n ∈ range (k * N),
      X n * Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / k) * n))‖ ≤ ε * ((k * N : ℕ) : ℝ) := by
    intro a _
    rw [h2 a]
    exact hY (θ₀ / k + (a : ℝ) / k)
  have h4 := (norm_sum_le (range k) _).trans (Finset.sum_le_sum h3)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (k : ℝ)⁻¹ * ‖∑ a ∈ range k, ∑ n ∈ range (k * N),
          X n * Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / k) * n))‖
      ≤ (k : ℝ)⁻¹ * ((k : ℝ) * (ε * ((k * N : ℕ) : ℝ))) := by gcongr
    _ = ε * k * N := by
        push_cast
        field_simp

/-- Prefix bounds give interval bounds. -/
theorem norm_sum_Ico_le_of_prefix (Y : ℕ → ℂ) {c e : ℝ} {N₀ N : ℕ} (hc : 0 ≤ c)
    (he : 0 ≤ e) (hY : ∀ n, ‖Y n‖ ≤ c)
    (hpre : ∀ t, N₀ ≤ t → t ≤ N → ‖∑ n ∈ range t, Y n‖ ≤ e * N) {s t : ℕ} (hst : s ≤ t)
    (htN : t ≤ N) : ‖∑ n ∈ Ico s t, Y n‖ ≤ 2 * (e * N + c * N₀) := by
  have hb : ∀ u, u ≤ N → ‖∑ n ∈ range u, Y n‖ ≤ e * N + c * N₀ := by
    intro u hu
    by_cases h : N₀ ≤ u
    · have := hpre u h hu
      have : 0 ≤ c * N₀ := by positivity
      linarith
    · have h1 : ‖∑ n ∈ range u, Y n‖ ≤ c * u := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ range u, ‖Y n‖ ≤ ∑ _n ∈ range u, c := Finset.sum_le_sum fun n _ => hY n
          _ = c * u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      have h2 : c * (u : ℝ) ≤ c * N₀ := by
        gcongr; exact_mod_cast (le_of_lt (not_le.mp h))
      have : 0 ≤ e * (N : ℝ) := by positivity
      linarith
  rw [Finset.sum_Ico_eq_sub _ hst]
  calc ‖∑ n ∈ range t, Y n - ∑ n ∈ range s, Y n‖
      ≤ ‖∑ n ∈ range t, Y n‖ + ‖∑ n ∈ range s, Y n‖ := norm_sub_le _ _
    _ ≤ (e * N + c * N₀) + (e * N + c * N₀) := add_le_add (hb t htN) (hb s (hst.trans htN))
    _ = 2 * (e * N + c * N₀) := by ring

theorem conj_exp_two_pi (θ : ℝ) (n : ℕ) :
    conj (Complex.exp (2 * Real.pi * Complex.I * (θ * n))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-θ : ℝ) : ℂ) * n)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  push_cast
  ring

theorem norm_exp_two_pi (x : ℝ) (n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * n))‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I * ((x : ℂ) * n) : ℂ) = ((2 * Real.pi * x * n : ℝ) : ℂ) *
      Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem torusPoly_eq_trigPoly {k : ℕ} (A : Fin k → ℂ) (θ : Fin k → ℝ) (n : ℕ) :
    torusPoly A (rotPt θ n) = Pisot.trigPoly A θ n := by
  rw [torusPoly_rotPt]; rfl

/-- (Paper, Appendix E, proof of Theorem `d:pisot-pair`, from "For a future cylinder
on `H` letters" to "We have proved the asserted approximation `Z`"): the machine part
`PisotDigitTable` from frame data (`c:frames`), the common-upper-word estimate, Proposition
`d:pisot-integer-change` and the approximation `Z` of the orbit table. The orbit table is
`V(n) = V_L(m(b₁ + Dpn))` at `L = A₃w + ⌊w/3⌋` for a large fixed `w`. -/
theorem pisotDigitTable_of (h0 : Pisot.PisotFrameExists) (h1 : Pisot.CommonUpperWord)
    (h2 : Pisot.PisotIntegerChange) (h3 : Pisot.OrbitTableApprox) : PisotDigitTable := by
  classical
  intro P _hne _hprim β hβ hnint _hPR _i0 _hrel m hm S _hS M o hword
  have hβ1 : 1 < β := hβ.2.1
  obtain ⟨Fr⟩ := h0 β hβ hnint S M
  obtain ⟨p₀, hp₀⟩ := h2 β hβ hnint S M Fr
  refine ⟨p₀, ?_⟩
  intro D hD p q hp hq hp₀q hqp H₁ H₂ Φ Ψ B hB δ hδ
  -- bounds
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB (fun _ => 0))
  have : Nonempty S := ⟨M.initial⟩
  obtain ⟨B₂, hB₂def⟩ : ∃ B₂ : ℝ, B₂ = Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin H₂ → S => ‖Ψ (fun j => o (x j))‖) := ⟨_, rfl⟩
  have hB₂ : ∀ x : Fin H₂ → S, ‖Ψ (fun j => o (x j))‖ ≤ B₂ := fun x => by
    rw [hB₂def]
    exact Finset.le_sup' (fun x : Fin H₂ → S => ‖Ψ (fun j => o (x j))‖) (Finset.mem_univ x)
  have hB₂0 : 0 ≤ B₂ := le_trans (norm_nonneg _) (hB₂ (fun _ => M.initial))
  have hw' : ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
      P.word v = o (M.run (Pisot.toLetters β (Pisot.greedyDigitsAt β (m * v : ℕ) K)) M.initial) :=
    fun v K h => hword v K h
  have hwo : ∀ v, ∃ s : S, P.word v = o s := by
    intro v
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((m * v : ℕ) : ℝ) hβ1
    exact ⟨_, hword v K (lt_of_lt_of_le hK (pow_le_pow_right₀ hβ1.le (Nat.le_succ K)))⟩
  choose st hst using hwo
  have hgB : ∀ v, ‖Ψ (fun j : Fin H₂ => P.word (v + j))‖ ≤ B₂ := by
    intro v
    have : (fun j : Fin H₂ => P.word (v + j)) = fun j : Fin H₂ => o (st (v + j)) :=
      funext fun j => hst _
    rw [this]; exact hB₂ (fun j : Fin H₂ => st (v + j))
  -- tables
  obtain ⟨k, hk⟩ : ∃ k, k = m * D := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact Nat.mul_pos hm hD
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : Fin H₁ → ℕ, I₁ = fun j : Fin H₁ => m * (j : ℕ) := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂ : Fin H₂ → ℕ, I₂ = fun j : Fin H₂ => m * (j : ℕ) := ⟨_, rfl⟩
  obtain ⟨tab₁, htab₁def⟩ : ∃ t : Pisot.TermTable β S H₁, t = Pisot.cylTable M o Φ := ⟨_, rfl⟩
  obtain ⟨tab₂, htab₂def⟩ : ∃ t : Pisot.TermTable β S H₂, t = Pisot.cylTable M o Ψ := ⟨_, rfl⟩
  obtain ⟨tab₀, htab₀def⟩ : ∃ t : Pisot.TermTable β S 0, t = fun _ _ => 1 := ⟨_, rfl⟩
  have htab₁ : ∀ lw T, ‖tab₁ lw T‖ ≤ B := fun lw T => by rw [htab₁def]; exact hB _
  have htab₂ : ∀ lw T, ‖tab₂ lw T‖ ≤ B₂ := fun lw T => by
    rw [htab₂def]; exact hB₂ (fun j => M.run (lw j) (T M.initial))
  have htab₀ : ∀ lw T, ‖tab₀ lw T‖ ≤ 1 := fun _ _ => by simp [htab₀def]
  -- constants
  obtain ⟨c₁, hc₁def⟩ : ∃ c : ℝ, c = 6 * (B + 1) * (B₂ + 1) + 2 * (B + 1) * (B + 1) + 1 :=
    ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [hc₁def]; positivity
  obtain ⟨ε₁, hε₁def⟩ : ∃ e : ℝ, e = δ / (2 * c₁) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; positivity
  have hε₁c : ε₁ * c₁ = δ / 2 := by rw [hε₁def]; field_simp
  have hpk : 1 ≤ p * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hk0.ne')
  have hqk : 1 ≤ q * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne_zero hk0.ne')
  obtain ⟨w₁, hw₁⟩ := h1 β hβ hnint (p * k) hpk H₁ I₁ ε₁ hε₁
  obtain ⟨w₂, hw₂⟩ := h1 β hβ hnint (q * k) hqk H₂ I₂ ε₁ hε₁
  obtain ⟨w₃, hw₃⟩ := h3 β hβ hnint S M Fr (p * k) hpk H₁ I₁ tab₁ B htab₁ ε₁ hε₁
  obtain ⟨w, hw⟩ : ∃ w, w = max w₁ (max w₂ w₃) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Pisot.lowCut β w := ⟨_, rfl⟩
  obtain ⟨K', θ, C, J, hev3⟩ := hw₃ w (by omega)
  refine ⟨K', θ, C, J, ?_⟩
  obtain ⟨c₂, hc₂def⟩ : ∃ c : ℝ, c = (J : ℝ) * K' * (|C| + 1) + 1 := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by rw [hc₂def]; positivity
  obtain ⟨ε₂, hε₂def⟩ : ∃ e : ℝ, e = δ / (8 * k * c₂) := ⟨_, rfl⟩
  have hε₂ : 0 < ε₂ := by rw [hε₂def]; positivity
  have hε₂c : ε₂ * k * c₂ = δ / 8 := by rw [hε₂def]; field_simp
  have hpq := hp₀ p q hp (by omega) (by have := hq.two_le; omega) hqp
    ((Nat.coprime_primes hp hq).mpr (by omega))
  have hX := hpq L H₁ H₂ I₁ I₂ tab₁ tab₂ ⟨B, htab₁⟩ ⟨B₂, htab₂⟩ ε₂ hε₂
  have hY := hpq L H₁ 0 I₁ Fin.elim0 tab₁ tab₀ ⟨B, htab₁⟩ ⟨1, htab₀⟩ ε₂ hε₂
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hY
  have hkt : Tendsto (fun N : ℕ => k * N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hk0) tendsto_id
  have hX' := hkt.eventually hX
  have hE5 : ∀ᶠ N : ℕ in atTop, 4 * c₂ * (B + 1) * N₀ ≤ δ / 4 * N := by
    have := tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (4 * c₂ * (B + 1) * N₀ / (δ / 4)))
    filter_upwards [this] with N hN
    have h4 : 0 < δ / 4 := by positivity
    rw [div_le_iff₀ h4] at hN
    linarith
  filter_upwards [hw₁ w (by omega), hw₂ w (by omega), hev3, hX', hE5] with N hN1 hN2 hN3 hN4 hN5
  intro b₁ b₂
  obtain ⟨c, A, hcm, hc0, hcJ, hA, hZB, hZ⟩ := hN3 (m * b₁)
  rw [← hL] at hZ
  -- the sampled functions
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ,
      F = fun n => Pisot.finalTable M tab₁ I₁ L (p * k * n + m * b₁) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℂ,
      V = fun n => Pisot.orbitTable Fr tab₁ I₁ L (p * k * n + m * b₁) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℂ,
      G = fun n => Pisot.finalTable M tab₂ I₂ L (q * k * n + m * b₂) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ,
      f = fun n => Φ (fun j : Fin H₁ => P.word (b₁ + D * p * n + j)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ,
      g = fun n => Ψ (fun j : Fin H₂ => P.word (b₂ + D * q * n + j)) := ⟨_, rfl⟩
  have hfn : ∀ n, Φ (fun j : Fin H₁ => P.word (b₁ + D * p * n + j)) = f n := fun n => by rw [hf]
  have hgn : ∀ n, Ψ (fun j : Fin H₂ => P.word (b₂ + D * q * n + j)) = g n := fun n => by rw [hg]
  have hFB : ∀ n, ‖F n‖ ≤ B := fun n => by
    rw [hF]; exact Pisot.norm_finalTable_le M tab₁ htab₁ I₁ L _
  have hVB : ∀ n, ‖V n‖ ≤ B := fun n => by
    rw [hV]; exact Pisot.norm_orbitTable_le Fr tab₁ htab₁ I₁ L _
  have hGB : ∀ n, ‖G n‖ ≤ B₂ := fun n => by
    rw [hG]; exact Pisot.norm_finalTable_le M tab₂ htab₂ I₂ L _
  have hfB : ∀ n, ‖f n‖ ≤ B := fun n => by rw [hf]; exact hB _
  have hgB' : ∀ n, ‖g n‖ ≤ B₂ := fun n => by rw [hg]; exact hgB _
  -- on the common-upper-word event the tables are the actual readouts
  have hfF : ∀ n, Pisot.UpperAgree β I₁ L (p * k * n + m * b₁) → f n = F n := by
    intro n hag
    have hu : m * (b₁ + D * p * n) = p * k * n + m * b₁ := by rw [hk]; ring
    have h := Pisot.cyl_eq_finalTable hβ1 M o Φ P.word hw' (b₁ + D * p * n) L
      (by subst hI₁; rw [hu]; exact hag)
    rw [hf, hF]
    simp only
    rw [h, hu, hI₁, htab₁def]
  have hgG : ∀ n, Pisot.UpperAgree β I₂ L (q * k * n + m * b₂) → g n = G n := by
    intro n hag
    have hu : m * (b₂ + D * q * n) = q * k * n + m * b₂ := by rw [hk]; ring
    have h := Pisot.cyl_eq_finalTable hβ1 M o Ψ P.word hw' (b₂ + D * q * n) L
      (by subst hI₂; rw [hu]; exact hag)
    rw [hg, hG]
    simp only
    rw [h, hu, hI₂, htab₂def]
  have hbad1 := hN1 (m * b₁)
  have hbad2 := hN2 (m * b₂)
  rw [← hL] at hbad1 hbad2
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the bad parts
  have hfFsum : ∑ n ∈ range N, ‖f n - F n‖ ≤ 2 * B * (ε₁ * N) := by
    have h := sum_norm_le_of_bad (N := N)
      (fun n => ¬ Pisot.UpperAgree β I₁ L (p * k * n + m * b₁))
      (fun n => f n - F n) (c := 2 * B)
      (fun n hn => by show f n - F n = 0; rw [hfF n (not_not.mp hn), sub_self])
      (fun n => (norm_sub_le _ _).trans (by linarith [hfB n, hFB n]))
    refine h.trans ?_
    have h2B : 0 ≤ 2 * B := by positivity
    gcongr
  have hT1 : ∑ n ∈ range N, ‖(f n - F n) * conj (g n)‖ ≤ 2 * B * B₂ * (ε₁ * N) := by
    calc ∑ n ∈ range N, ‖(f n - F n) * conj (g n)‖
        ≤ ∑ n ∈ range N, ‖f n - F n‖ * B₂ := by
          apply Finset.sum_le_sum
          intro n _
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (hgB' n) (norm_nonneg _)
      _ = (∑ n ∈ range N, ‖f n - F n‖) * B₂ := by rw [Finset.sum_mul]
      _ ≤ (2 * B * (ε₁ * N)) * B₂ := by gcongr
      _ = 2 * B * B₂ * (ε₁ * N) := by ring
  have hT2 : ∑ n ∈ range N, ‖(F n - V n) * conj (g n - G n)‖ ≤ 2 * B * (2 * B₂) * (ε₁ * N) := by
    have h := sum_norm_le_of_bad (N := N)
      (fun n => ¬ Pisot.UpperAgree β I₂ L (q * k * n + m * b₂))
      (fun n => (F n - V n) * conj (g n - G n)) (c := 2 * B * (2 * B₂))
      (fun n hn => by
        show (F n - V n) * conj (g n - G n) = 0
        rw [hgG n (not_not.mp hn), sub_self, map_zero, mul_zero])
      (fun n => by
        show ‖(F n - V n) * conj (g n - G n)‖ ≤ 2 * B * (2 * B₂)
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul ((norm_sub_le _ _).trans (by linarith [hFB n, hVB n]))
          ((norm_sub_le _ _).trans (by linarith [hgB' n, hGB n])) (norm_nonneg _)
          (by positivity))
    refine h.trans ?_
    have h2B : 0 ≤ 2 * B * (2 * B₂) := by positivity
    gcongr
  -- the change of index `n' = kn` and Proposition `d:pisot-integer-change`
  have hT3 : ‖∑ n ∈ range N, (F n - V n) * conj (G n)‖ ≤ ε₂ * k * N := by
    have h := norm_sum_subsample_le
      (fun n' => (Pisot.finalTable M tab₁ I₁ L (p * n' + m * b₁) -
        Pisot.orbitTable Fr tab₁ I₁ L (p * n' + m * b₁)) *
          conj (Pisot.finalTable M tab₂ I₂ L (q * n' + m * b₂))) hk0 (N := N) (ε := ε₂)
      (fun θ => hN4 (m * b₁) (m * b₂) θ) 0
    have e : ∀ n ∈ range N, (F n - V n) * conj (G n) =
        (fun n' => (Pisot.finalTable M tab₁ I₁ L (p * n' + m * b₁) -
          Pisot.orbitTable Fr tab₁ I₁ L (p * n' + m * b₁)) *
            conj (Pisot.finalTable M tab₂ I₂ L (q * n' + m * b₂))) (k * n) *
          Complex.exp (2 * Real.pi * Complex.I * (((0 : ℝ) : ℂ) * n)) := by
      intro n _
      rw [hF, hV, hG]
      simp only [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one, ← mul_assoc]
    rw [Finset.sum_congr rfl e]
    exact h
  have hc₁B : 6 * B * B₂ ≤ c₁ := by rw [hc₁def]; nlinarith
  have hc₁B' : 2 * B * B ≤ c₁ := by rw [hc₁def]; nlinarith
  have hc₂1 : 1 ≤ c₂ := by
    rw [hc₂def]
    have : 0 ≤ (J : ℝ) * K' * (|C| + 1) := by positivity
    linarith
  have hε₂k : ε₂ * k ≤ δ / 8 := by
    have : ε₂ * k * 1 ≤ ε₂ * k * c₂ := by gcongr
    linarith
  have hε₁δ : ε₁ ≤ δ := by
    have : ε₁ * 1 ≤ ε₁ * c₁ := by
      gcongr
      rw [hc₁def]; have : 0 ≤ 6 * (B + 1) * (B₂ + 1) + 2 * (B + 1) * (B + 1) := by positivity
      linarith
    linarith
  refine ⟨V, c, A, hcm, hc0, hcJ, hA, hVB, ?_, ?_, ?_, ?_⟩
  · simp only [torusPoly_eq_trigPoly]; exact hZB
  · simp only [torusPoly_eq_trigPoly]
    rw [hV]
    refine hZ.trans ?_
    gcongr
  · -- (d:pisot-cross)
    simp only [hfn, hgn]
    have hsplit : ∀ n, (f n - V n) * conj (g n) = (f n - F n) * conj (g n) +
        (F n - V n) * conj (g n - G n) + (F n - V n) * conj (G n) := by
      intro n; simp only [map_sub]; ring
    rw [Finset.sum_congr rfl (fun n _ => hsplit n), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    calc ‖∑ n ∈ range N, (f n - F n) * conj (g n) + ∑ n ∈ range N, (F n - V n) * conj (g n - G n) +
          ∑ n ∈ range N, (F n - V n) * conj (G n)‖
        ≤ ‖∑ n ∈ range N, (f n - F n) * conj (g n)‖ +
            ‖∑ n ∈ range N, (F n - V n) * conj (g n - G n)‖ +
              ‖∑ n ∈ range N, (F n - V n) * conj (G n)‖ := norm_add₃_le
      _ ≤ 2 * B * B₂ * (ε₁ * N) + 2 * B * (2 * B₂) * (ε₁ * N) + ε₂ * k * N :=
          add_le_add_three ((norm_sum_le _ _).trans hT1) ((norm_sum_le _ _).trans hT2) hT3
      _ ≤ δ * N := by
          have h1 : 6 * B * B₂ * ε₁ ≤ δ / 2 := by
            have := mul_le_mul_of_nonneg_right hc₁B hε₁.le
            linarith
          have h2 : (6 * B * B₂ * ε₁) * N ≤ δ / 2 * N := mul_le_mul_of_nonneg_right h1 hNR
          have h3 : (ε₂ * k) * N ≤ δ / 8 * N := mul_le_mul_of_nonneg_right hε₂k hNR
          have e : 2 * B * B₂ * (ε₁ * N) + 2 * B * (2 * B₂) * (ε₁ * N) + ε₂ * k * N =
              (6 * B * B₂ * ε₁) * N + (ε₂ * k) * N := by ring
          have hδN : 0 ≤ δ * N := by positivity
          rw [e]
          linarith
  · -- (d:pisot-one): constant second output, intervals by prefixes
    simp only [hfn, torusPoly_eq_trigPoly]
    -- the phase functions and their prefix bounds
    obtain ⟨Y, hYdef⟩ : ∃ Y : Fin K' → ℕ → ℂ, Y = fun j n => (F n - V n) *
        Complex.exp (2 * Real.pi * Complex.I * (((-θ j : ℝ) : ℂ) * n)) := ⟨_, rfl⟩
    have hYB : ∀ j n, ‖Y j n‖ ≤ 2 * B := by
      intro j n
      rw [hYdef]
      simp only
      rw [norm_mul, norm_exp_two_pi, mul_one]
      exact (norm_sub_le _ _).trans (by linarith [hFB n, hVB n])
    have hYpre : ∀ j t, N₀ ≤ t → t ≤ N → ‖∑ n ∈ range t, Y j n‖ ≤ (ε₂ * k) * N := by
      intro j t ht htN
      have hkt' : N₀ ≤ k * t := le_trans ht (Nat.le_mul_of_pos_left t hk0)
      have h := norm_sum_subsample_le
        (fun n' => (Pisot.finalTable M tab₁ I₁ L (p * n' + m * b₁) -
          Pisot.orbitTable Fr tab₁ I₁ L (p * n' + m * b₁)) *
            conj (Pisot.finalTable M tab₀ Fin.elim0 L (q * n' + 0))) hk0 (N := t) (ε := ε₂)
        (fun θ' => hN₀ (k * t) hkt' (m * b₁) 0 θ') (-θ j)
      have e : ∀ n ∈ range t, Y j n =
          (fun n' => (Pisot.finalTable M tab₁ I₁ L (p * n' + m * b₁) -
            Pisot.orbitTable Fr tab₁ I₁ L (p * n' + m * b₁)) *
              conj (Pisot.finalTable M tab₀ Fin.elim0 L (q * n' + 0))) (k * n) *
            Complex.exp (2 * Real.pi * Complex.I * (((-θ j : ℝ) : ℂ) * n)) := by
        intro n _
        rw [hYdef, hF, hV]
        simp only [Pisot.finalTable, htab₀def, map_one, mul_one, ← mul_assoc]
      rw [Finset.sum_congr rfl e]
      refine h.trans ?_
      have : (t : ℝ) ≤ N := by exact_mod_cast htN
      have : 0 ≤ ε₂ * k := by positivity
      calc ε₂ * k * t ≤ ε₂ * k * N := by gcongr
        _ = (ε₂ * k) * N := rfl
    -- split the summand
    have hsplit : ∀ i n, (f n - V n) * conj (Pisot.trigPoly (A i) θ n) =
        (f n - F n) * conj (Pisot.trigPoly (A i) θ n) + ∑ j : Fin K', conj (A i j) * Y j n := by
      intro i n
      rw [hYdef]
      simp only [Pisot.trigPoly, map_sum, map_mul, conj_exp_two_pi, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    -- the bad part
    have hU1 : ‖∑ i ∈ range J, ∑ n ∈ Ico (c i) (c (i + 1)),
        (f n - F n) * conj (Pisot.trigPoly (A i) θ n)‖ ≤ B * (2 * B * (ε₁ * N)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ range J, ‖∑ n ∈ Ico (c i) (c (i + 1)),
            (f n - F n) * conj (Pisot.trigPoly (A i) θ n)‖
          ≤ ∑ i ∈ range J, ∑ n ∈ Ico (c i) (c (i + 1)), ‖f n - F n‖ * B := by
            apply Finset.sum_le_sum
            intro i hi
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_left (hZB i (Finset.mem_range.mp hi) n hn) (norm_nonneg _)
        _ = ∑ n ∈ range N, ‖f n - F n‖ * B := by
            rw [sum_range_eq_sum_Ico_pieces (fun n => ‖f n - F n‖ * B) c hcm hc0 J, hcJ]
        _ = B * ∑ n ∈ range N, ‖f n - F n‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
        _ ≤ B * (2 * B * (ε₁ * N)) := by gcongr
    -- the phase part
    have hU2 : ‖∑ i ∈ range J, ∑ n ∈ Ico (c i) (c (i + 1)), ∑ j : Fin K', conj (A i j) * Y j n‖ ≤
        (J : ℝ) * K' * |C| * (2 * ((ε₂ * k) * N + 2 * B * N₀)) := by
      have hcN : ∀ i < J, c (i + 1) ≤ N := fun i hi => hcJ ▸ hcm (by omega)
      have hinner : ∀ i, ∑ n ∈ Ico (c i) (c (i + 1)), ∑ j : Fin K', conj (A i j) * Y j n =
          ∑ j : Fin K', conj (A i j) * ∑ n ∈ Ico (c i) (c (i + 1)), Y j n := by
        intro i
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      rw [Finset.sum_congr rfl (fun i _ => hinner i)]
      calc ‖∑ i ∈ range J, ∑ j : Fin K', conj (A i j) * ∑ n ∈ Ico (c i) (c (i + 1)), Y j n‖
          ≤ ∑ i ∈ range J, ∑ _j : Fin K', |C| * (2 * ((ε₂ * k) * N + 2 * B * N₀)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, Complex.norm_conj]
            have hA' : ‖A i j‖ ≤ |C| := (hA i j).trans (le_abs_self C)
            have hI := norm_sum_Ico_le_of_prefix (Y j) (c := 2 * B) (e := ε₂ * k) (N₀ := N₀)
              (N := N) (by positivity) (by positivity) (hYB j) (hYpre j)
              (hcm (Nat.le_succ i)) (hcN i (Finset.mem_range.mp hi))
            have h2B : (2 * ((ε₂ * k) * N + 2 * B * N₀)) = 2 * ((ε₂ * k) * N + (2 * B) * N₀) := by
              ring
            rw [h2B]
            exact mul_le_mul hA' hI (norm_nonneg _) (abs_nonneg _)
        _ = (J : ℝ) * K' * |C| * (2 * ((ε₂ * k) * N + 2 * B * N₀)) := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
            ring
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hU1 hU2).trans ?_
    -- the constants
    have hJK : (J : ℝ) * K' * |C| ≤ c₂ := by
      rw [hc₂def]
      have h0 : 0 ≤ (J : ℝ) * K' := by positivity
      have : (J : ℝ) * K' * |C| ≤ (J : ℝ) * K' * (|C| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have hJK0 : 0 ≤ (J : ℝ) * K' * |C| := by positivity
    have h1 : B * (2 * B * (ε₁ * N)) ≤ δ / 2 * N := by
      have : 2 * B * B * ε₁ ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hc₁B' hε₁.le
        linarith
      have e : B * (2 * B * (ε₁ * N)) = (2 * B * B * ε₁) * N := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right this hNR
    have h2 : (J : ℝ) * K' * |C| * (2 * ((ε₂ * k) * N)) ≤ δ / 4 * N := by
      have : (J : ℝ) * K' * |C| * (ε₂ * k) ≤ δ / 8 := by
        calc (J : ℝ) * K' * |C| * (ε₂ * k) ≤ c₂ * (ε₂ * k) := by gcongr
          _ = δ / 8 := by rw [← hε₂c]; ring
      have e : (J : ℝ) * K' * |C| * (2 * ((ε₂ * k) * N)) =
          2 * ((J : ℝ) * K' * |C| * (ε₂ * k)) * N := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right this hNR
      linarith
    have h3 : (J : ℝ) * K' * |C| * (2 * (2 * B * N₀)) ≤ δ / 4 * N := by
      have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      calc (J : ℝ) * K' * |C| * (2 * (2 * B * N₀)) ≤ c₂ * (2 * (2 * B * N₀)) := by gcongr
        _ ≤ 4 * c₂ * (B + 1) * N₀ := by
          have e1 : c₂ * (2 * (2 * B * N₀)) = (4 * c₂ * N₀) * B := by ring
          have e2 : 4 * c₂ * (B + 1) * N₀ = (4 * c₂ * N₀) * (B + 1) := by ring
          rw [e1, e2]
          have hpos : 0 ≤ 4 * c₂ * (N₀ : ℝ) :=
            mul_nonneg (mul_nonneg (by norm_num) hc₂.le) hN0
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hpos
        _ ≤ δ / 4 * N := hN5
    have e : (J : ℝ) * K' * |C| * (2 * ((ε₂ * k) * N + 2 * B * N₀)) =
        (J : ℝ) * K' * |C| * (2 * ((ε₂ * k) * N)) + (J : ℝ) * K' * |C| * (2 * (2 * B * N₀)) := by
      ring
    rw [e]
    linarith only [h1, h2, h3]

end

end GelfondSarnak.Morphic
