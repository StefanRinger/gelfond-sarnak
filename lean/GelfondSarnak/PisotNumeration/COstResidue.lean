import GelfondSarnak.PisotNumeration.COstCircle
import GelfondSarnak.PisotNumeration.COstStatement

/-!
# The exact Ostrowski resonance: residue identity

Paper: c:ostrowski-resonance, the choice of `j₀, r_*, s_*`, the finite arc readings `C`,
`G_c`, and c:ostrowski-residue-identity `z_α(v) ≡ G_v(αv/d_α) (mod d_α)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### `d_α` and the choice of `j₀, r_*, s_*` -/

open Classical in
lemma cost_eventually_mem (hb : Bounded a A) :
    ∃ N, ∀ i, N ≤ i →
      a i ∈ (Finset.Icc 1 A).filter (fun x => ∀ N, ∃ i, N ≤ i ∧ a i = x) := by
  have hfin : ∀ x ∈ (Finset.Icc 1 A).filter (fun x => ¬ ∀ N, ∃ i, N ≤ i ∧ a i = x),
      ∃ N, ∀ i, N ≤ i → a i ≠ x := by
    intro x hx
    have := (Finset.mem_filter.mp hx).2
    push Not at this
    obtain ⟨N, hN⟩ := this
    exact ⟨N, fun i hi h' => hN i hi h'⟩
  choose! Nf hNf using hfin
  refine ⟨((Finset.Icc 1 A).filter (fun x => ¬ ∀ N, ∃ i, N ≤ i ∧ a i = x)).sup Nf + 1,
    fun i hi => ?_⟩
  have hai : a i ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hb.pos i (by omega), hb.le i (by omega)⟩
  rw [Finset.mem_filter]
  refine ⟨hai, ?_⟩
  by_contra hcon
  have hmem : a i ∈ (Finset.Icc 1 A).filter (fun x => ¬ ∀ N, ∃ i, N ≤ i ∧ a i = x) :=
    Finset.mem_filter.mpr ⟨hai, hcon⟩
  have hle := Finset.le_sup (f := Nf) hmem
  exact hNf _ hmem i (by omega) rfl

lemma cost_dAlpha_pos (hb : Bounded a A) : 1 ≤ dAlpha a A := by
  classical
  obtain ⟨N, hN⟩ := cost_eventually_mem hb
  have hmem := hN N le_rfl
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  unfold dAlpha at h0
  rw [Finset.gcd_eq_zero_iff] at h0
  have := h0 _ (by convert hmem)
  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
  simp_all

lemma cost_dAlpha_dvd (hb : Bounded a A) :
    ∃ j₀, ∀ j, j₀ + 1 ≤ j → (dAlpha a A : ℤ) ∣ (a (j + 1) : ℤ) := by
  classical
  obtain ⟨N, hN⟩ := cost_eventually_mem hb
  refine ⟨N, fun j hj => ?_⟩
  have hmem := hN (j + 1) (by omega)
  have : dAlpha a A ∣ a (j + 1) := by unfold dAlpha; exact Finset.gcd_dvd hmem
  exact Int.natCast_dvd_natCast.mpr this

/-- Exact solutions `r q_j + s p_j = 1` for two consecutive `j`. -/
lemma cost_rs_exact (j : ℕ) :
    ∃ r s : ℤ, r * q a j + s * p a j = 1 ∧ r * q a (j + 1) + s * p a (j + 1) = 1 := by
  set ε : ℤ := (-1) ^ j
  have hε : ε * ε = 1 := by rw [← mul_pow]; simp
  have hd := cost_det (a := a) j
  refine ⟨ε * (p a (j + 1) - p a j), ε * (q a j - q a (j + 1)), ?_, ?_⟩
  · linear_combination ε * hd + hε
  · linear_combination ε * hd + hε

/-- Paper: c:ostrowski-resonance. `d_α ≥ 1`, and `j₀`, `r_*`, `s_*` exist. -/
theorem cost_residue_choice (hb : Bounded a A) : 1 ≤ dAlpha a A ∧
    ∃ j₀, (∀ j, j₀ + 1 ≤ j → (dAlpha a A : ℤ) ∣ (a (j + 1) : ℤ)) ∧
      ∃ r s : ℤ, ResChoice a (dAlpha a A) j₀ r s := by
  refine ⟨cost_dAlpha_pos hb, ?_⟩
  obtain ⟨j₀, hj₀⟩ := cost_dAlpha_dvd hb
  obtain ⟨r, s, h1, h2⟩ := cost_rs_exact (a := a) j₀
  exact ⟨j₀, hj₀, r, s, hj₀, by rw [h1], by rw [h2]⟩

/-! ### The residue identity -/

/-- The congruence `r_* q_j + s_* p_j ≡ 1` propagates to every `j ≥ j₀`. -/
lemma cost_rs_all {d j₀ : ℕ} {r s : ℤ} (hc : ResChoice a d j₀ r s) :
    ∀ k, r * q a (j₀ + k) + s * p a (j₀ + k) ≡ 1 [ZMOD d] := by
  obtain ⟨hdvd, h0, h1⟩ := hc
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simpa using h0
    | 1, _ => simpa using h1
    | k + 2, ih =>
      have ihk := ih k (by omega)
      rw [show j₀ + (k + 2) = (j₀ + k) + 2 by ring, q_add_two, p_add_two]
      obtain ⟨m, hm⟩ := hdvd (j₀ + k + 1) (by omega)
      push_cast
      have : (r * (a (j₀ + k + 2) * q a (j₀ + k + 1) + q a (j₀ + k)) +
          s * (a (j₀ + k + 2) * p a (j₀ + k + 1) + p a (j₀ + k)) : ℤ) =
          r * q a (j₀ + k) + s * p a (j₀ + k) +
            d * (m * (r * q a (j₀ + k + 1) + s * p a (j₀ + k + 1))) := by
        rw [show j₀ + k + 1 + 1 = j₀ + k + 2 by ring] at hm
        rw [hm]; ring
      rw [this]
      have h2 : r * q a (j₀ + k) + s * p a (j₀ + k) +
          d * (m * (r * q a (j₀ + k + 1) + s * p a (j₀ + k + 1))) ≡
          r * q a (j₀ + k) + s * p a (j₀ + k) [ZMOD d] :=
        Int.modEq_iff_dvd.mpr ⟨-(m * (r * q a (j₀ + k + 1) + s * p a (j₀ + k + 1))), by ring⟩
      exact h2.trans ihk

lemma cost_circDigit_periodic (hb : Bounded a A) (i : ℕ) (x : ℝ) :
    circDigit a i (x + 1) = circDigit a i x := by
  unfold circDigit
  obtain ⟨hlt, n, hn⟩ := cost_cellIndex_spec hb (i + 1) x
  rw [cost_cellIndex_eq hb hlt (x := x + 1) ⟨n + 1, by push_cast; convert hn using 1; ring⟩]

lemma cost_circDigit_add_nat (hb : Bounded a A) (i : ℕ) (x : ℝ) (k : ℕ) :
    circDigit a i (x + k) = circDigit a i x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, cost_circDigit_periodic hb, ih]

lemma cost_Ccorr_add_nat (hb : Bounded a A) (j₀ : ℕ) (r s : ℤ) (x : ℝ) (k : ℕ) :
    Ccorr a j₀ r s (x + k) = Ccorr a j₀ r s x := by
  unfold Ccorr; simp only [cost_circDigit_add_nat hb]

/-- Paper: c:ostrowski-residue-identity. -/
theorem cost_residue_identity (hb : Bounded a A) {j₀ : ℕ} {r s : ℤ}
    (hc : ResChoice a (dAlpha a A) j₀ r s) (v : ℕ) :
    (z a v : ℤ) ≡ Gres a (dAlpha a A) j₀ r s v (alpha a * v / dAlpha a A) [ZMOD (dAlpha a A)] := by
  set d := dAlpha a A with hd
  have hd1 : 1 ≤ d := cost_dAlpha_pos hb
  have hdR : (d : ℝ) ≠ 0 := by positivity
  set H := max (v + 1) j₀ with hH
  have hv : v < q a H := Nat.lt_of_lt_of_le (cost_lt_q_succ hb v) (cost_q_mono hb (le_max_left _ _))
  have hj₀H : j₀ ≤ H := le_max_right _ _
  -- the three sums over `range H`
  have hz : (z a v : ℤ) = ∑ i ∈ range H, (digit a i v : ℤ) := by
    rw [cost_z_eq hb hv]; push_cast; rfl
  have hval : (v : ℤ) = ∑ i ∈ range H, (digit a i v : ℤ) * q a i := by
    have := cost_value_digit hb hv; unfold value at this; exact_mod_cast this.symm
  have hfl : ⌊alpha a * ((v : ℝ) + 1)⌋ = ∑ i ∈ range H, (digit a i v : ℤ) * p a i := by
    rw [← cost_floor hb v]
    have := cost_sum_range_supp (cost_digit_supp hb (cost_lt_q_succ hb v))
      (fun i x => x * p a i) (fun _ => zero_mul _) H (le_max_left _ _)
    rw [← this]; push_cast; rfl
  -- the arc readings at `x = αv/d`
  set x := alpha a * v / d with hx
  have hdx : (d : ℝ) * x = alpha a * v := by rw [hx]; field_simp
  have hC : Ccorr a j₀ r s (d * x) = ∑ i ∈ range j₀, (1 - r * q a i - s * p a i) * (digit a i v : ℤ) := by
    rw [hdx]; unfold Ccorr
    exact sum_congr rfl fun i _ => by rw [cost_circDigit_alpha hb]
  have hfloor : ⌊alpha a * ((v : ℝ) + 1)⌋ = d * ⌊x⌋ + ⌊(d : ℝ) * Int.fract x + alpha a⌋ := by
    have : alpha a * ((v : ℝ) + 1) = ((d * ⌊x⌋ : ℤ) : ℝ) + ((d : ℝ) * Int.fract x + alpha a) := by
      rw [mul_add, mul_one, ← hdx, Int.fract]; push_cast; ring
    rw [this, Int.floor_intCast_add]
  -- assemble
  unfold Gres
  rw [hC, Int.modEq_iff_dvd]
  have hsplit : ∀ f : ℕ → ℤ, ∑ i ∈ range H, f i = ∑ i ∈ range j₀, f i + ∑ i ∈ Ico j₀ H, f i :=
    fun f => (sum_range_add_sum_Ico f hj₀H).symm
  set f : ℕ → ℤ := fun i => (digit a i v : ℤ) * (r * q a i + s * p a i - 1) with hfdef
  have hf : ∑ i ∈ range H, f i = r * ∑ i ∈ range H, (digit a i v : ℤ) * q a i +
      s * ∑ i ∈ range H, (digit a i v : ℤ) * p a i - ∑ i ∈ range H, (digit a i v : ℤ) := by
    simp only [hfdef, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hf0 : ∑ i ∈ range j₀, (1 - r * q a i - s * p a i) * (digit a i v : ℤ) =
      -∑ i ∈ range j₀, f i := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by simp only [hfdef]; ring
  have hsp := hsplit f
  have hkey : r * (v : ℤ) + s * ⌊(d : ℝ) * Int.fract x + alpha a⌋ +
      ∑ i ∈ range j₀, (1 - r * q a i - s * p a i) * (digit a i v : ℤ) - z a v =
      ∑ i ∈ Ico j₀ H, f i - s * (d * ⌊x⌋) := by
    have e1 : s * ⌊(d : ℝ) * Int.fract x + alpha a⌋ =
        s * ⌊alpha a * ((v : ℝ) + 1)⌋ - s * (d * ⌊x⌋) := by
      rw [hfloor]; ring
    rw [e1, hfl, hz, hval, hf0]
    linear_combination (-1 : ℤ) * hf + hsp
  rw [hkey]
  refine dvd_sub (dvd_sum fun i hi => ?_) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨k, hk⟩ : ∃ k, i = j₀ + k := ⟨i - j₀, by have := (mem_Ico.mp hi).1; omega⟩
  have := cost_rs_all hc k
  rw [← hk] at this
  exact dvd_mul_of_dvd_right (Int.ModEq.dvd this.symm) _

/-! ### Finite arc readings -/

/-- A cell index is constant between consecutive right endpoints of the cells. -/
lemma cost_cellIndex_const (hb : Bounded a A) (h : ℕ) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy1 : y < 1)
    (hF : ∀ u < q a h, ¬ (x < Int.fract (alpha a * u + Jright a h (cflag a h u)) ∧
      Int.fract (alpha a * u + Jright a h (cflag a h u)) ≤ y)) :
    cellIndex a h y = cellIndex a h x := by
  obtain ⟨hu, n, hn⟩ := cost_cellIndex_spec hb h x
  set u := cellIndex a h x
  obtain ⟨hn1, hn2⟩ := hn
  by_cases hyR : y - alpha a * u - n < Jright a h (cflag a h u)
  · exact cost_cellIndex_eq hb hu ⟨n, by constructor <;> linarith⟩
  · exfalso
    push Not at hyR
    set b := alpha a * u + n + Jright a h (cflag a h u)
    have hb1 : x < b := by linarith
    have hb2 : b ≤ y := by linarith
    have hfr : Int.fract (alpha a * u + Jright a h (cflag a h u)) = b := by
      have : alpha a * u + Jright a h (cflag a h u) = b - n := by ring
      rw [this, Int.fract_sub_intCast, Int.fract_eq_self]
      constructor <;> linarith
    exact hF u hu ⟨hfr ▸ hb1, hfr ▸ hb2⟩

open Classical in
/-- The right endpoints of all cells of levels `≤ j₀`. -/
def cellEnds (a : ℕ → ℕ) (j₀ : ℕ) : Finset ℝ :=
  (range (j₀ + 1)).biUnion fun h =>
    (range (q a h)).image fun u => Int.fract (alpha a * u + Jright a h (cflag a h u))

lemma cost_Ccorr_periodic (hb : Bounded a A) (j₀ : ℕ) (r s : ℤ) (x : ℝ) :
    Ccorr a j₀ r s (x + 1) = Ccorr a j₀ r s x := by
  simpa using cost_Ccorr_add_nat hb j₀ r s x 1

lemma cost_Ccorr_const (hb : Bounded a A) (j₀ : ℕ) (r s : ℤ) {x y : ℝ} (hx0 : 0 ≤ x)
    (hxy : x ≤ y) (hy1 : y < 1) (hF : ∀ b ∈ cellEnds a j₀, ¬ (x < b ∧ b ≤ y)) :
    Ccorr a j₀ r s x = Ccorr a j₀ r s y := by
  classical
  unfold Ccorr circDigit
  refine sum_congr rfl fun i hi => ?_
  rw [cost_cellIndex_const hb (i + 1) hx0 hxy hy1 fun u hu => hF _ ?_]
  unfold cellEnds
  exact mem_biUnion.mpr ⟨i + 1, mem_range.mpr (by have := mem_range.mp hi; omega),
    mem_image.mpr ⟨u, mem_range.mpr hu, rfl⟩⟩

/-- Paper: c:ostrowski-resonance. `C` is a finite arc reading. -/
theorem cost_Ccorr_arcs (hb : Bounded a A) (j₀ : ℕ) (r s : ℤ) : ArcReading (Ccorr a j₀ r s) :=
  ⟨cost_Ccorr_periodic hb j₀ r s, cellEnds a j₀, fun _ _ hx hxy hy hF =>
    cost_Ccorr_const hb j₀ r s hx hxy hy hF⟩

open Classical in
/-- The break points of `G_c`. -/
def gresEnds (a : ℕ → ℕ) (d j₀ : ℕ) : Finset ℝ :=
  (range (d + 1)).image (fun k : ℕ => ((k : ℝ) - alpha a) / d) ∪
    (range (d + 1)).image (fun k : ℕ => (k : ℝ) / d) ∪
    (cellEnds a j₀ ×ˢ range d).image (fun bk => (bk.1 + bk.2) / d)

lemma cost_alpha_pos (hb : Bounded a A) : 0 < alpha a := by
  rw [← cost_alpha_eq_t0]; exact cost_t_pos hb 0

lemma cost_alpha_lt_one (hb : Bounded a A) : alpha a < 1 := by
  rw [← cost_alpha_eq_t0]; exact lt_of_lt_of_le (cost_t_le_tPrev hb 0) (by simp)

/-- Paper: c:ostrowski-resonance. `C` and `G_c` are finite arc readings. -/
theorem cost_residue_arcs (hb : Bounded a A) (j₀ : ℕ) (r s : ℤ) :
    ArcReading (Ccorr a j₀ r s) ∧ ∀ c : ℤ, ArcReading (Gres a (dAlpha a A) j₀ r s c) := by
  classical
  refine ⟨cost_Ccorr_arcs hb j₀ r s, fun c => ⟨fun x => ?_, gresEnds a (dAlpha a A) j₀,
    fun x y hx hxy hy hF => ?_⟩⟩
  · unfold Gres
    rw [Int.fract_add_one, mul_add, mul_one]
    have := cost_Ccorr_add_nat hb j₀ r s ((dAlpha a A : ℝ) * x) (dAlpha a A)
    rw [this]
  · set d := dAlpha a A
    have hd1 : 1 ≤ d := cost_dAlpha_pos hb
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hα0 := cost_alpha_pos hb
    have hα1 := cost_alpha_lt_one hb
    have hfx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx, by linarith⟩
    have hfy : Int.fract y = y := Int.fract_eq_self.mpr ⟨by linarith, hy⟩
    unfold Gres
    rw [hfx, hfy]
    have hmono : (d : ℝ) * x ≤ d * y := mul_le_mul_of_nonneg_left hxy hdR.le
    -- the floor term
    have hfl : ⌊(d : ℝ) * x + alpha a⌋ = ⌊(d : ℝ) * y + alpha a⌋ := by
      by_contra hne
      have hle : ⌊(d : ℝ) * x + alpha a⌋ ≤ ⌊(d : ℝ) * y + alpha a⌋ := Int.floor_mono (by linarith)
      have hlt : ⌊(d : ℝ) * x + alpha a⌋ < ⌊(d : ℝ) * y + alpha a⌋ := lt_of_le_of_ne hle hne
      set k := ⌊(d : ℝ) * x + alpha a⌋ + 1
      have hk1 : (d : ℝ) * x + alpha a < k := by push_cast [k]; exact Int.lt_floor_add_one _
      have hk2 : (k : ℝ) ≤ d * y + alpha a :=
        le_trans (by exact_mod_cast hlt) (Int.floor_le _)
      have hk0 : 0 ≤ ⌊(d : ℝ) * x + alpha a⌋ := Int.floor_nonneg.mpr (by positivity)
      have hkd : (k : ℝ) < d + 1 := by
        have : (d : ℝ) * y < d := by nlinarith
        linarith
      have hkd' : k < d + 1 := by exact_mod_cast hkd
      refine hF ((((k.toNat : ℕ) : ℝ) - alpha a) / d) ?_ ?_
      · refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨k.toNat, ?_, rfl⟩))
        exact mem_range.mpr (by omega)
      · have hkn : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hkn]
        constructor
        · rw [lt_div_iff₀ hdR]; linarith
        · rw [div_le_iff₀ hdR]; linarith
    -- the correction term
    have hC : Ccorr a j₀ r s (d * x) = Ccorr a j₀ r s (d * y) := by
      have hX0 : 0 ≤ (d : ℝ) * x := by positivity
      have hYd : (d : ℝ) * y < d := by nlinarith
      have hfloor : ⌊(d : ℝ) * x⌋ = ⌊(d : ℝ) * y⌋ := by
        by_contra hne
        have hle : ⌊(d : ℝ) * x⌋ ≤ ⌊(d : ℝ) * y⌋ := Int.floor_mono hmono
        have hlt := lt_of_le_of_ne hle hne
        set k := ⌊(d : ℝ) * x⌋ + 1
        have hk1 : (d : ℝ) * x < k := by push_cast [k]; exact Int.lt_floor_add_one _
        have hk2 : (k : ℝ) ≤ d * y := le_trans (by exact_mod_cast hlt) (Int.floor_le _)
        have hk0 : 0 ≤ ⌊(d : ℝ) * x⌋ := Int.floor_nonneg.mpr hX0
        have hkd : (k : ℝ) < d := lt_of_le_of_lt hk2 hYd
        have hkd' : k < d := by exact_mod_cast hkd
        refine hF (((k.toNat : ℕ) : ℝ) / d) ?_ ?_
        · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨k.toNat, ?_, rfl⟩))
          exact mem_range.mpr (by omega)
        · have hkn : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [hkn]
          constructor
          · rw [lt_div_iff₀ hdR]; linarith
          · rw [div_le_iff₀ hdR]; linarith
      set k := ⌊(d : ℝ) * x⌋
      have hk0 : 0 ≤ k := Int.floor_nonneg.mpr hX0
      have hkd : k < d := by
        have : (k : ℝ) < d := lt_of_le_of_lt (hfloor ▸ Int.floor_le _) hYd
        exact_mod_cast this
      have hkn : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
      have ex : (d : ℝ) * x = (d * x - k) + (k.toNat : ℕ) := by rw [hkn]; ring
      have ey : (d : ℝ) * y = (d * y - k) + (k.toNat : ℕ) := by rw [hkn]; ring
      rw [ex, ey, cost_Ccorr_add_nat hb, cost_Ccorr_add_nat hb]
      have hxk : (0 : ℝ) ≤ d * x - k := by have := Int.floor_le ((d : ℝ) * x); linarith
      have hyk : (d : ℝ) * y - k < 1 := by
        have := Int.lt_floor_add_one ((d : ℝ) * y); rw [← hfloor] at this; linarith
      refine cost_Ccorr_const hb j₀ r s hxk (by linarith) hyk fun b hb' hbin => ?_
      apply hF ((b + (k.toNat : ℕ)) / d)
      · exact mem_union_right _ (mem_image.mpr ⟨(b, k.toNat), mem_product.mpr
          ⟨hb', mem_range.mpr (by omega)⟩, rfl⟩)
      · rw [hkn]
        constructor
        · rw [lt_div_iff₀ hdR]; linarith [hbin.1]
        · rw [div_le_iff₀ hdR]; linarith [hbin.2]
    rw [hfl, hC]

end GelfondSarnak.PisotNumeration.COst
