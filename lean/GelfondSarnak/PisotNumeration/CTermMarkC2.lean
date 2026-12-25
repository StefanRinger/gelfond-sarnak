import GelfondSarnak.PisotNumeration.CTermMarkC1
import GelfondSarnak.PisotNumeration.CTorLegal

/-!
# High cylinders are intervals

Paper, Lemma `c:marker-failure` (3), proof.  For `r ∈ [0, 1)` let `W_J(r)` be its first `J`
greedy digits.  The set of `r` with a given legal word `u` is the interval
`[val(u)β^{−J}, (val(u) + cap(u))β^{−J})` (`ctorCyl`), so `W_J` is a convex labelling along any
monotone sequence, and distinct words have left endpoints at least `c_min β^{−J}` apart: the
number of words met by `r ∈ [r₀, r₁]` is `≤ ((r₁ − r₀)β^J + 1)/c_min + 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-- The first `J` greedy digits of `r`. -/
def ctermW (β r : ℝ) (J : ℕ) : List ℕ := (List.range J).map (dg β r)

theorem cterm_W_length (r : ℝ) (J : ℕ) : (ctermW β r J).length = J := by simp [ctermW]

theorem cterm_W_legal (hβ : 1 < β) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    Legal β (ctermW β r J) :=
  legalFrom_greedy hβ J r 1 hr0 hr1 le_rfl

theorem cterm_mem_cyl_W (hβ : 1 < β) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    r ∈ ctorCyl β (ctermW β r J) := by
  rw [ctorTor_mem_cyl (by linarith), cterm_W_length]
  have h := pow_mul_eq_horner_add (by linarith : (0 : ℝ) ≤ β) hr0 hr1 J
  have h2 := iterate_lt_capAfter hβ J r 1 hr0 hr1 le_rfl
  have h3 := iterate_betaMap_mem (β := β) hr0 hr1 J
  unfold ctermW dg
  constructor
  · rw [h]; linarith [h3.1]
  · rw [h]; linarith

theorem cterm_W_convex (hβ : 1 < β) (J : ℕ) {r r' r'' : ℝ} (hr0 : 0 ≤ r) (h1 : r ≤ r')
    (h2 : r' ≤ r'') (hr1 : r'' < 1) (h : ctermW β r J = ctermW β r'' J) :
    ctermW β r' J = ctermW β r J := by
  have hc := cterm_mem_cyl_W hβ hr0 (by linarith) J
  have hc'' := cterm_mem_cyl_W hβ (by linarith) hr1 J
  rw [← h] at hc''
  have hc' : r' ∈ ctorCyl β (ctermW β r J) := by
    unfold ctorCyl at hc hc'' ⊢
    exact ⟨le_trans hc.1 h1, lt_of_le_of_lt h2 hc''.2⟩
  have hc2 := cterm_mem_cyl_W hβ (by linarith) (by linarith) (r := r') J
  exact (ctorTor_cyl_eq hβ (cterm_W_legal hβ hr0 (by linarith) J)
    (cterm_W_legal hβ (by linarith) (by linarith) J) (by simp [cterm_W_length]) hc' hc2).symm

theorem cterm_cap_pos {u : List ℕ} (hu : Legal β u) : 0 < capAfter β 1 u :=
  (capAfter_mem u 1 one_pos le_rfl hu).1

/-- Distinct legal words of length `J` have left endpoints `c_min β^{−J}` apart. -/
theorem cterm_W_sep (hβ : 1 < β) {cmin : ℝ} (hcmin : ∀ c ∈ caps β, cmin ≤ c) {J : ℕ}
    {u v : List ℕ} (hu : Legal β u) (hv : Legal β v) (hlu : u.length = J) (hlv : v.length = J)
    (huv : u ≠ v) : cmin / β ^ J ≤ |hornerR β u / β ^ J - hornerR β v / β ^ J| := by
  have hp : 0 < β ^ J := pow_pos (by linarith) J
  have key : ∀ {a b : List ℕ}, Legal β a → Legal β b → a.length = J → b.length = J → a ≠ b →
      hornerR β a / β ^ J ≤ hornerR β b / β ^ J →
        hornerR β a / β ^ J + cmin / β ^ J ≤ hornerR β b / β ^ J := by
    intro a b ha hb hla hlb hab hle
    by_contra hlt
    push Not at hlt
    have hca : cmin ≤ capAfter β 1 a := hcmin _ ⟨a, ha, rfl⟩
    have hmem_a : hornerR β b / β ^ J ∈ ctorCyl β a := by
      unfold ctorCyl
      rw [hla]
      refine ⟨hle, ?_⟩
      rw [add_div]
      have : cmin / β ^ J ≤ capAfter β 1 a / β ^ J := div_le_div_of_nonneg_right hca hp.le
      linarith
    have hmem_b : hornerR β b / β ^ J ∈ ctorCyl β b := by
      unfold ctorCyl
      rw [hlb]
      refine ⟨le_rfl, ?_⟩
      rw [add_div]
      have := div_pos (cterm_cap_pos hb) hp
      linarith
    exact hab (ctorTor_cyl_eq hβ ha hb (by rw [hla, hlb]) hmem_a hmem_b)
  rcases le_total (hornerR β u / β ^ J) (hornerR β v / β ^ J) with h | h
  · have := key hu hv hlu hlv huv h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have := key hv hu hlv hlu (Ne.symm huv) h
    rw [abs_of_nonneg (by linarith)]; linarith

/-- Paper: c:marker-failure (3), proof. The number of `J`-digit words of the points of a set
of `r ∈ [r₀, r₁] ⊆ [0, 1)`. -/
theorem cterm_W_count (hβ : 1 < β) {cmin : ℝ} (hcmin0 : 0 < cmin)
    (hcmin : ∀ c ∈ caps β, cmin ≤ c) (J : ℕ) {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    {r0 r1 : ℝ} (h0 : 0 ≤ r0) (h01 : r0 ≤ r1) (h1 : r1 < 1) (hs : ∀ n ∈ s, r0 ≤ r n ∧ r n ≤ r1) :
    (((s.image fun n => ctermW β (r n) J).card : ℕ) : ℝ) ≤
      ((r1 - r0) * β ^ J + 1) / cmin + 1 := by
  classical
  have hp : 0 < β ^ J := pow_pos (by linarith) J
  set Wset := s.image fun n => ctermW β (r n) J with hW
  set Lf : List ℕ → ℝ := fun u => hornerR β u / β ^ J with hLf
  have hWl : ∀ u ∈ Wset, Legal β u ∧ u.length = J ∧ ∃ n ∈ s, ctermW β (r n) J = u := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hu
    have := hs n hn
    exact ⟨cterm_W_legal hβ (by linarith) (by linarith) J, cterm_W_length _ _, n, hn, rfl⟩
  have hinj : Set.InjOn Lf Wset := by
    intro u hu v hv huv
    by_contra hne
    have := cterm_W_sep hβ hcmin (hWl u hu).1 (hWl v hv).1 (hWl u hu).2.1 (hWl v hv).2.1 hne
    simp only [hLf] at huv
    rw [huv, sub_self, abs_zero] at this
    have : 0 < cmin / β ^ J := div_pos hcmin0 hp
    linarith
  have hrange : ∀ x ∈ Wset.image Lf, r0 - 1 / β ^ J ≤ x ∧ x ≤ r1 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    obtain ⟨hleg, hlen, n, hn, rfl⟩ := hWl u hu
    have hr := hs n hn
    have hc := cterm_mem_cyl_W hβ (by linarith) (by linarith) (r := r n) J
    unfold ctorCyl at hc
    rw [cterm_W_length] at hc
    have hcap := (capAfter_mem (ctermW β (r n) J) 1 one_pos le_rfl hleg).2
    have : (hornerR β (ctermW β (r n) J) + capAfter β 1 (ctermW β (r n) J)) / β ^ J ≤
        hornerR β (ctermW β (r n) J) / β ^ J + 1 / β ^ J := by
      rw [add_div]; linarith [div_le_div_of_nonneg_right hcap hp.le]
    exact ⟨by linarith [hc.2], le_trans hc.1 hr.2⟩
  have hsep : ∀ x ∈ Wset.image Lf, ∀ y ∈ Wset.image Lf, x ≠ y → cmin / β ^ J ≤ |x - y| := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
    have huv : u ≠ v := fun h => hxy (by rw [h])
    exact cterm_W_sep hβ hcmin (hWl u hu).1 (hWl v hv).1 (hWl u hu).2.1 (hWl v hv).2.1 huv
  have hcount := cterm_separated_card (div_pos hcmin0 hp)
    (by have : 0 < 1 / β ^ J := by positivity
        linarith) hrange hsep
  rw [card_image_of_injOn hinj] at hcount
  refine hcount.trans (le_of_eq ?_)
  field_simp
  ring

end GelfondSarnak.PisotNumeration
