import GelfondSarnak.Pisot.FrameXi
import GelfondSarnak.Pisot.MarkerAux
import GelfondSarnak.Pisot.Represent

/-!
# Fine certificates for the frame subgroup (Appendix C, Lemma `c:contact-edges`, and Appendix E,
"Four reference words at each contact")

"A certificate for `y, y + Δ` consists of their two words …, followed below by a common reset. …
Their left frame quotient is the color. … Following paths expresses every difference of two colors
as products of consecutive left quotients. Taking all conjugates therefore includes every defining
normal generator of `K`." and "Choose `t_e^0, t_e^1` … as close to `y_e` as needed, with finite
expansions for them and their `Δ`-translates and with `t_e^1 − t_e^0 ∈ p𝒪_∞`. To do this first
choose both points in the dense set `p𝒪_∞` and apply the simultaneous-finiteness Lemma; its
sufficiently small common positive addition preserves certificates and the congruence."

We formalize the contact-edge argument by a chain of finitely many finite expansions instead of a
coloring: for a defining difference `R_U(a⁺, a⁻) R_{U'}(b⁺, b⁻)⁻¹` of `K` the two colors are
represented at `V₀` by the words `T z c a^±` and `T z c' b^±` (any padded prefix `T`); a residue
shift of the second prefix makes the normalized values congruent modulo `p𝒪_∞`, and a chain of
small steps in `p𝒪_∞`, made finite by one common addition (Lemma `c:simultaneous-finiteness`),
telescopes the difference into fine certificates.

* `IsCert`: four legal padded words `Y(a, τ)` of a common length `m`, with `τ`-change `β^m δ`
  (`δ` from a prescribed set) and a small nonnegative `a`-change `< η β^m` lying in `pℤ[β]`;
  `certGen Y = R(Y₁₁, Y₁₀) R(Y₀₁, Y₀₀)⁻¹`.
* `frameK_le_fine`: for a fixed finite set of `δ ≥ 0`, every `p` with `β` invertible modulo `p`
  and every `η > 0`, the fine certificate generators generate a group containing `K`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {q : ℕ} {β : ℝ}

/-! ### Finite expansions: scaling and words of a prescribed length -/

theorem finExp_div_pow {y : ℝ} (hy : FinExp β y) (n : ℕ) : FinExp β (y / β ^ n) := by
  obtain ⟨l, e, hl, rfl⟩ := hy
  exact ⟨l, e + n, hl, by rw [div_div, pow_add]⟩

theorem finExp_pow_mul (hβ : 1 < β) {y : ℝ} (hy : FinExp β y) (n : ℕ) : FinExp β (β ^ n * y) := by
  obtain ⟨l, e, hl, rfl⟩ := hy
  have hβ0 : (β : ℝ) ≠ 0 := by linarith
  by_cases hne : n ≤ e
  · refine ⟨l, e - n, hl, ?_⟩
    have : β ^ e = β ^ (e - n) * β ^ n := by rw [← pow_add, Nat.sub_add_cancel hne]
    rw [this]; field_simp
  · refine ⟨l ++ List.replicate (n - e) 0, 0, ?_, ?_⟩
    · have := legal_zeros_append hβ hl 0 (n - e)
      simpa using this
    · rw [hornerR_append', hornerR_replicate_zero, add_zero, List.length_replicate, pow_zero,
        div_one]
      have : β ^ n = β ^ (n - e) * β ^ e := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [this]; field_simp

/-- A finite expansion `0 ≤ y` with `β^{g₀} y < 1` is `β^{−L}` times the value of a legal padded
low-first word of length `L`, for every large `L`. -/
theorem exists_wordFor (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) {y : ℝ} (hy : FinExp β y)
    (hy1 : β ^ g0 β * y < 1) :
    ∃ e : ℕ, ∀ L : ℕ, e ≤ L → ∃ w : List (Fin q), w.length = L ∧ LegalLF β w ∧ Padded β w ∧
      valLF β w = β ^ L * y := by
  have hβ : 1 < β := hP.2.1
  have hq : 0 < q := by omega
  obtain ⟨e, he⟩ := (finExp_pow_mul hβ hy (g0 β)).exists_word_len hβ hy1
  refine ⟨e + g0 β, fun L hL => ?_⟩
  obtain ⟨u, hu, hlen, hval⟩ := he (L - g0 β) (by omega)
  have hdig : ∀ d ∈ u, d < q := by
    intro d hd
    have h1 := legalFrom_digit_lt (by linarith) u 1 one_pos le_rfl hu d hd
    have h2 : d ≤ ⌊β⌋₊ := Nat.le_floor h1.le
    omega
  refine ⟨toWord hq u ++ zeros hq (g0 β), ?_, ?_, padded_append_zeros hq le_rfl, ?_⟩
  · simp [toWord, zeros_length, hlen]; omega
  · refine legalLF_append_zeros hβ hq ?_ _
    unfold LegalLF
    rw [toWord_val hq hdig]
    exact hu
  · rw [valLF_append, valLF_zeros, mul_zero, add_zero, valLF_eq_hornerR, toWord_val hq hdig, hval,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

theorem valLF_eq_zero_of {w : List (Fin q)} (h : ∀ d ∈ w, (d : ℕ) = 0) : valLF β w = 0 := by
  unfold valLF
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (List.get_mem w i)]
  simp

/-- The value of a legal low-first word of length `n` is below `β^n`. -/
theorem valLF_lt_pow (hβ : 1 < β) {w : List (Fin q)} (hw : LegalLF β w) :
    valLF β w < β ^ w.length := by
  have hβ0 : 0 < β := by linarith
  rw [valLF_eq_hornerR]
  have hl : Legal β (w.map Fin.val).reverse := hw
  have h1 := hornerR_add_capAfter_le hβ0.le _ 1 hl
  have h2 := (capAfter_mem _ 1 one_pos le_rfl hl).1
  simp only [List.length_reverse, List.length_map, mul_one] at h1
  linarith

/-- The value of a legal padded word of length `L` is below `β^{L − g₀}`. -/
theorem valLF_lt_of_padded (hβ : 1 < β) {w : List (Fin q)} (hw : LegalLF β w) (hp : Padded β w) :
    β ^ g0 β * valLF β w < β ^ w.length := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨hlen, hzero⟩ := hp
  set n := w.length - g0 β with hn
  have hsplit : w = w.take n ++ w.drop n := (List.take_append_drop n w).symm
  have hw1 : LegalLF β (w.take n) := by
    have h0 : LegalLF β ([] ++ w.take n ++ w.drop n) := by rw [List.nil_append, ← hsplit]; exact hw
    exact LegalLF.infix hβ h0
  have hv : valLF β w = valLF β (w.take n) := by
    conv_lhs => rw [hsplit]
    rw [valLF_append, valLF_eq_zero_of hzero, mul_zero, add_zero]
  have hlt' : (w.take n).length = n := by simp; omega
  have hlt : valLF β (w.take n) < β ^ n := by
    have := valLF_lt_pow hβ hw1; rwa [hlt'] at this
  rw [hv]
  have : β ^ w.length = β ^ g0 β * β ^ n := by rw [← pow_add]; congr 1; omega
  rw [this]
  exact mul_lt_mul_of_pos_left hlt (pow_pos hβ0 _)

/-! ### Divisibility by `p` in `ℤ[β]` -/

theorem zinv_mul_pow_mem (hP : IsPisot β) {w : ℝ} (hw : w ∈ ZInv β) :
    ∃ M : ℕ, β ^ M * w ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hb : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.subset_adjoin rfl
  have hw' : w ∈ Algebra.adjoin ℤ ({β⁻¹} : Set ℝ) := hw
  clear hw
  induction hw' using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hβ0]; exact Subalgebra.one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨M₁, h₁⟩ := hx
    obtain ⟨M₂, h₂⟩ := hy
    refine ⟨M₁ + M₂, ?_⟩
    have e : β ^ (M₁ + M₂) * (x + y) = β ^ M₂ * (β ^ M₁ * x) + β ^ M₁ * (β ^ M₂ * y) := by ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb _) h₁)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb _) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨M₁, h₁⟩ := hx
    obtain ⟨M₂, h₂⟩ := hy
    refine ⟨M₁ + M₂, ?_⟩
    have e : β ^ (M₁ + M₂) * (x * y) = (β ^ M₁ * x) * (β ^ M₂ * y) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ h₁ h₂

theorem one_add_pow_eq (p v : ℤ) (M : ℕ) : ∃ k : ℤ, (1 + p * v) ^ M = 1 + p * k := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + v + p * k * v, by rw [pow_succ, hk]; ring⟩

/-- An element of `ℤ[β]` lying in `p ℤ[β, β⁻¹]` lies in `p ℤ[β]` when `β` is invertible modulo
`p`. -/
theorem dvd_adjoin_of_zinv (hP : IsPisot β) {p : ℕ}
    (hinv : ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v) {x w : ℝ}
    (hx : x ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) (hw : w ∈ ZInv β) (h : x = p * w) :
    ∃ u ∈ Algebra.adjoin ℤ ({β} : Set ℝ), x = p * u := by
  obtain ⟨y, hy, v, hyv⟩ := hinv
  obtain ⟨M, hM⟩ := zinv_mul_pow_mem hP hw
  obtain ⟨k, hk⟩ := one_add_pow_eq p v M
  have hk' : (β * y) ^ M = 1 + p * (k : ℝ) := by
    rw [hyv]; exact_mod_cast hk
  refine ⟨y ^ M * (β ^ M * w) - k * x, Subalgebra.sub_mem _
    (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hy _) hM)
    (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) hx), ?_⟩
  have e : x = (β * y) ^ M * x - p * k * x := by rw [hk']; ring
  rw [mul_pow] at e
  calc x = β ^ M * y ^ M * x - p * k * x := e
    _ = p * (y ^ M * (β ^ M * w) - k * x) := by rw [h]; ring

theorem valLF_nonneg (hβ : 0 ≤ β) (w : List (Fin q)) : 0 ≤ valLF β w := by
  unfold valLF
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ _)

theorem valLF_mem_adjoin (w : List (Fin q)) : valLF β w ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  rw [valLF_eq_hornerR]; exact hornerR_mem_adjoin β _

/-! ### Frame actions under common prefixes and suffixes -/

variable {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

/-- A common prefix ending with `z` does not change `R` at `V₀`. -/
theorem R_prefix_z {T wp wm : List (Fin q)} (hT : FullLegal β T) (hp : FullLegal β wp)
    (hm : FullLegal β wm) :
    F.R F.V0 (T ++ F.z ++ wp) (T ++ F.z ++ wm) = F.R F.V0 wp wm := by
  have hTz : FullLegal β (T ++ F.z) := hT.append F.endsFull.fullLegal
  have himg : N.image F.V0 (T ++ F.z) = F.V0 := by
    rw [N.image_append, F.image_z_eq (minImage_image F.V0_minImage hT).1]
  unfold R
  rw [F.toPerm_gAct_append F.V0_minImage hTz hp, F.toPerm_gAct_append F.V0_minImage hTz hm, himg]
  group

/-- A prefix leading from `V₀` to a minimal image `U` turns `R_U` into `R` at `V₀`. -/
theorem exists_prefix {U : Finset Q} (hU : MinImage N β U) :
    ∃ c : List (Fin q), FullLegal β c ∧ ∀ wp wm : List (Fin q), FullLegal β wp →
      FullLegal β wm → F.R F.V0 (c ++ wp) (c ++ wm) = F.R U wp wm := by
  obtain ⟨⟨u, hu, huf, rfl⟩, hmin⟩ := hU
  have hU' : MinImage N β (N.image Finset.univ u) := ⟨⟨u, hu, huf, rfl⟩, hmin⟩
  have himg := F.image_V0_eq huf hU'
  refine ⟨u, huf.fullLegal, fun wp wm hp hm => ?_⟩
  unfold R
  rw [F.toPerm_gAct_append F.V0_minImage huf.fullLegal hp,
    F.toPerm_gAct_append F.V0_minImage huf.fullLegal hm, himg]
  group

/-- A common suffix `z s` conjugates `R` at `V₀` by `g(V₀, s)`. -/
theorem R_suffix_z {wp wm s : List (Fin q)} (hp : FullLegal β wp) (hm : FullLegal β wm)
    (hs : FullLegal β s) :
    F.R F.V0 (wp ++ F.z ++ s) (wm ++ F.z ++ s) =
      F.toPerm (F.gAct F.V0 s) * F.R F.V0 wp wm * (F.toPerm (F.gAct F.V0 s))⁻¹ := by
  have hz := F.endsFull.fullLegal
  have key : ∀ w : List (Fin q), FullLegal β w → F.toPerm (F.gAct F.V0 (w ++ F.z ++ s)) =
      F.toPerm (F.gAct F.V0 s) * F.toPerm (F.gAct F.V0 w) := by
    intro w hw
    have hwz : FullLegal β (w ++ F.z) := hw.append hz
    rw [F.toPerm_gAct_append F.V0_minImage hwz hs, N.image_append,
      F.image_z_eq (minImage_image F.V0_minImage hw).1, F.toPerm_gAct_append_z F.V0_minImage hw]
  unfold R
  rw [key wp hp, key wm hm]
  group

/-- Every element of the frame group is the action at `V₀` of a word of full type. -/
theorem exists_word_of_mem {σ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup) :
    ∃ s : List (Fin q), FullLegal β s ∧ F.toPerm (F.gAct F.V0 s) = σ := by
  have hz := F.endsFull.fullLegal
  have hmul : ∀ {σ₁ σ₂ : Equiv.Perm F.V0},
      (∃ s, FullLegal β s ∧ F.toPerm (F.gAct F.V0 s) = σ₁) →
      (∃ s, FullLegal β s ∧ F.toPerm (F.gAct F.V0 s) = σ₂) →
      ∃ s, FullLegal β s ∧ F.toPerm (F.gAct F.V0 s) = σ₁ * σ₂ := by
    rintro σ₁ σ₂ ⟨s₁, h₁, rfl⟩ ⟨s₂, h₂, rfl⟩
    refine ⟨s₂ ++ (F.z ++ s₁), h₂.append (hz.append h₁), ?_⟩
    rw [F.toPerm_gAct_append F.V0_minImage h₂ (hz.append h₁),
      F.toPerm_gAct_z_append (minImage_image F.V0_minImage h₂).1 h₁]
  have hone : ∃ s, FullLegal β s ∧ F.toPerm (F.gAct F.V0 s) = 1 := by
    refine ⟨[], fullLegal_nil β, ?_⟩
    ext y
    rw [F.toPerm_gAct_apply F.V0_minImage (fullLegal_nil β)]
    simp only [gAct, Automaton.run_nil, Equiv.Perm.coe_one, id_eq]
    rw [F.frameMap_V0 y.2]
    exact F.fixes _ y.2
  have hpow : ∀ {σ : Equiv.Perm F.V0}, (∃ s, FullLegal β s ∧ F.toPerm (F.gAct F.V0 s) = σ) →
      ∀ n : ℕ, ∃ s, FullLegal β s ∧ F.toPerm (F.gAct F.V0 s) = σ ^ n := by
    intro σ h n
    induction n with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ]; exact hmul ih h
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, -, hyf, himg, rfl⟩ := hx
    refine ⟨y, hyf.fullLegal, F.toPerm_congr fun x hx => ?_⟩
    unfold gAct
    rw [F.frameMap_V0 hx]
    have : N.run y x ∈ F.V0 := himg ▸ N.run_mem_image y hx
    exact F.fixes _ this
  | one => exact hone
  | mul x y _ _ hx hy => exact hmul hx hy
  | inv x _ hx =>
    have hn := orderOf_pos x
    have e : x ^ (orderOf x - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hn, pow_orderOf_eq_one]
    rw [← e]
    exact hpow hx _

/-! ### Fine certificates -/

/-- `certGen Y = R(Y₁₁, Y₁₀) R(Y₀₁, Y₀₀)⁻¹` at `V₀`. -/
def certGen (Y : Bool → Bool → List (Fin q)) : Equiv.Perm F.V0 :=
  F.R F.V0 (Y true true) (Y true false) * (F.R F.V0 (Y false true) (Y false false))⁻¹

end PisotFrame

/-- Paper, Appendix E, "Four reference words at each contact": four legal padded words of a
common length `m`, with `τ`-change `β^m δ` (`δ ∈ Ds`) for both `a`, and a nonnegative `a`-change
below `η β^m` lying in `pℤ[β]`. -/
def IsCert (p : ℕ) (η : ℝ) (Ds : Set (Fld β)) (m : ℕ) (Y : Bool → Bool → List (Fin q)) : Prop :=
  (∀ a τ, (Y a τ).length = m ∧ LegalLF β (Y a τ) ∧ Padded β (Y a τ)) ∧
    (∃ δ ∈ Ds, ∀ a, valLF β (Y a true) - valLF β (Y a false) = β ^ m * ((δ : Fld β) : ℝ)) ∧
    0 ≤ valLF β (Y true false) - valLF β (Y false false) ∧
    valLF β (Y true false) - valLF β (Y false false) < η * β ^ m ∧
    ∃ u ∈ Algebra.adjoin ℤ ({β} : Set ℝ), valLF β (Y true false) - valLF β (Y false false) = p * u

namespace PisotFrame

variable (F : PisotFrame N β)

/-- The generators of fine certificates. -/
def fineGen (p : ℕ) (η : ℝ) (Ds : Set (Fld β)) : Set (Equiv.Perm F.V0) :=
  {x | ∃ m Y, IsCert p η Ds m Y ∧ x = F.certGen Y}

theorem fineGen_mono {p : ℕ} {η : ℝ} {Ds Ds' : Set (Fld β)} (h : Ds ⊆ Ds') :
    F.fineGen p η Ds ⊆ F.fineGen p η Ds' := by
  rintro x ⟨m, Y, ⟨h1, ⟨δ, hδ, h2⟩, h3⟩, rfl⟩
  exact ⟨m, Y, ⟨h1, ⟨δ, h hδ, h2⟩, h3⟩, rfl⟩

/-- Conjugating by `σ ∈ G`: append `z s z` to the four words, `g(V₀, s) = σ`. -/
theorem conj_fineGen (hP : IsPisot β) {σ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup) :
    ∃ j : ℕ, ∀ (p : ℕ) (η : ℝ) (Ds : Set (Fld β)), 0 < η →
      ∀ x ∈ F.fineGen p η Ds, σ * x * σ⁻¹ ∈ F.fineGen p η ((fun δ => (gen β)⁻¹ ^ j * δ) '' Ds) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  have hz := F.endsFull.fullLegal
  obtain ⟨s, hs, hsσ⟩ := F.exists_word_of_mem hσ
  set s' := s ++ F.z with hs'
  have hs'f : FullLegal β s' := hs.append hz
  have hs'σ : F.toPerm (F.gAct F.V0 s') = σ := by
    rw [hs', F.toPerm_gAct_append_z F.V0_minImage hs, hsσ]
  refine ⟨F.z.length + s'.length, fun p η Ds hη x hx => ?_⟩
  obtain ⟨m, Y, ⟨hY, ⟨δ, hδ, hτ⟩, ha0, haη, hap⟩, rfl⟩ := hx
  set j := F.z.length + s'.length
  have hval : ∀ a τ, valLF β (Y a τ ++ F.z ++ s') =
      valLF β (Y a τ) + β ^ m * valLF β (F.z ++ s') := by
    intro a τ
    rw [List.append_assoc, valLF_append, (hY a τ).1]
  refine ⟨m + j, fun a τ => Y a τ ++ F.z ++ s', ⟨fun a τ => ⟨?_, ?_, ?_⟩, ⟨_, ⟨δ, hδ, rfl⟩, ?_⟩,
    ?_, ?_, ?_⟩, ?_⟩
  · simp [(hY a τ).1, j]
  · exact ((fullLegal_of_padded hP (hY a τ).2.1 (hY a τ).2.2).append (hz.append hs'f)).legalLF
      |> fun h => by rwa [← List.append_assoc] at h
  · show Padded β (Y a τ ++ F.z ++ (s ++ F.z))
    rw [← List.append_assoc]; exact Padded.append_left F.padded
  · intro a
    rw [hval, hval, add_sub_add_right_eq_sub, hτ a]
    have hg : ((gen β : Fld β) : ℝ) = β := rfl
    push_cast [hg]
    rw [pow_add, inv_pow]
    field_simp
  · rw [hval, hval, add_sub_add_right_eq_sub]; exact ha0
  · rw [hval, hval, add_sub_add_right_eq_sub]
    calc _ < η * β ^ m := haη
      _ ≤ η * β ^ (m + j) := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hβ.le (Nat.le_add_right _ _)) hη.le
  · rw [hval, hval, add_sub_add_right_eq_sub]; exact hap
  · unfold certGen
    have hf : ∀ a τ, FullLegal β (Y a τ) := fun a τ =>
      fullLegal_of_padded hP (hY a τ).2.1 (hY a τ).2.2
    rw [F.R_suffix_z (hf _ _) (hf _ _) hs'f, F.R_suffix_z (hf _ _) (hf _ _) hs'f, hs'σ]
    group

/-- Paper, Appendix C, Lemma `c:contact-edges`: an anchor of a color, two equal-length padded
words `E^±` of full type such that every prefix of full type gives the same `R` at `V₀`. -/
structure Anchor where
  Ep : List (Fin q)
  Em : List (Fin q)
  ρ : Equiv.Perm F.V0
  hlen : Ep.length = Em.length
  hp : FullLegal β Ep
  hm : FullLegal β Em
  hpadp : Padded β Ep
  hpadm : Padded β Em
  hR : ∀ T : List (Fin q), FullLegal β T → F.R F.V0 (T ++ Ep) (T ++ Em) = ρ

set_option maxHeartbeats 1000000 in
/-- Paper, Appendix E, the chain of fine certificates between two anchors with a common
normalized increment `δ`, the first anchor at the lower normalized value: a residue shift of the
second prefix, a chain of steps in `pℤ[β, β⁻¹]` below `η`, and one common finite addition. -/
theorem chain_core (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) {p : ℕ} (hp : 0 < p)
    (hinv : ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v) {η : ℝ}
    (hη : 0 < η) (δK : Fld β) (A B : F.Anchor)
    (hA : valLF β A.Ep - valLF β A.Em = β ^ A.Em.length * ((δK : Fld β) : ℝ))
    (hB : valLF β B.Ep - valLF β B.Em = β ^ B.Em.length * ((δK : Fld β) : ℝ))
    (hle : valLF β A.Em / β ^ A.Em.length ≤ valLF β B.Em / β ^ B.Em.length) :
    A.ρ * B.ρ⁻¹ ∈ Subgroup.closure (F.fineGen p η {δK}) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  have hβne : β ≠ 0 := hβ0.ne'
  have hint : IsIntegral ℤ β := hP.1
  set δ : ℝ := ((δK : Fld β) : ℝ) with hδdef
  set ℓA := A.Em.length with hℓA
  set ℓB := B.Em.length with hℓB
  set yA : ℝ := valLF β A.Em / β ^ ℓA with hyAdef
  set yB : ℝ := valLF β B.Em / β ^ ℓB with hyBdef
  have hpA : 0 < β ^ ℓA := pow_pos hβ0 _
  have hpB : 0 < β ^ ℓB := pow_pos hβ0 _
  have hg0 : 0 < β ^ g0 β := pow_pos hβ0 _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  -- memberships in `ℤ[β, β⁻¹]`
  have hvz : ∀ w : List (Fin q), valLF β w ∈ ZInv β := fun w => by
    rw [valLF_eq_hornerR]; exact hornerR_mem_zinv hint hβne _
  have hinvpow : ∀ n : ℕ, (β ^ n)⁻¹ ∈ ZInv β := fun n => by
    rw [← inv_pow]; exact Subalgebra.pow_mem _ (inv_mem_zinv β) n
  have hβz : β ∈ ZInv β := mem_zinv_self hint hβne
  have hdivz : ∀ (x : ℝ) (n : ℕ), x ∈ ZInv β → x / β ^ n ∈ ZInv β := fun x n hx => by
    rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ hx (hinvpow n)
  have hyA : yA ∈ ZInv β := hdivz _ _ (hvz _)
  have hyB : yB ∈ ZInv β := hdivz _ _ (hvz _)
  have hδA : yA + δ = valLF β A.Ep / β ^ ℓA := by
    rw [hyAdef, eq_div_iff hpA.ne']; field_simp; linarith [hA]
  have hδB : yB + δ = valLF β B.Ep / β ^ ℓB := by
    rw [hyBdef, eq_div_iff hpB.ne']; field_simp; linarith [hB]
  have hδz : δ ∈ ZInv β := by
    have : δ = (valLF β A.Ep - valLF β A.Em) / β ^ ℓA := by
      rw [hA]; field_simp
    rw [this]; exact hdivz _ _ (Subalgebra.sub_mem _ (hvz _) (hvz _))
  have hyA0 : 0 ≤ yA := div_nonneg (valLF_nonneg hβ0.le _) hpA.le
  have hyAδ0 : 0 ≤ yA + δ := by rw [hδA]; exact div_nonneg (valLF_nonneg hβ0.le _) hpA.le
  -- the residue shift `s` of the second prefix
  set X : ℝ := β ^ ℓB * (yA - yB) with hX
  have hX0 : X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpB.le (by linarith)
  obtain ⟨M', hM'⟩ := pow_unbounded_of_one_lt ((p : ℝ) * (2 * β ^ g0 β)) hβ
  set ε' : ℝ := p / β ^ M' with hε'def
  have hpM' : 0 < β ^ M' := pow_pos hβ0 _
  have hε'0 : 0 < ε' := div_pos hp0 hpM'
  have hε'g : β ^ g0 β * ε' < 1 / 2 := by
    rw [hε'def, mul_div_assoc', div_lt_iff₀ hpM']
    have e : β ^ g0 β * (p : ℝ) = (p * (2 * β ^ g0 β)) / 2 := by ring
    rw [e]; linarith
  set jW : ℕ := ⌊-X / ε'⌋₊ + 1 with hjW
  set w : ℝ := (jW : ℝ) / β ^ M' with hwdef
  set s : ℝ := X + p * w with hsdef
  have hpw : (p : ℝ) * w = jW * ε' := by rw [hwdef, hε'def]; ring
  have hXe : 0 ≤ -X / ε' := div_nonneg (by linarith) hε'0.le
  have hs0 : 0 < s := by
    have h1 : -X / ε' < jW := by rw [hjW]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hε'0] at h1
    rw [hsdef, hpw]; linarith
  have hsε : s ≤ ε' := by
    have h1 : (⌊-X / ε'⌋₊ : ℝ) ≤ -X / ε' := Nat.floor_le hXe
    rw [le_div_iff₀ hε'0] at h1
    rw [hsdef, hpw, hjW]; push_cast; linarith
  have hsz : s ∈ ZInv β := by
    refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβz _)
      (Subalgebra.sub_mem _ hyA hyB)) (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) ?_)
    exact hdivz _ _ (Subalgebra.natCast_mem _ _)
  have hwz : w ∈ ZInv β := hdivz _ _ (Subalgebra.natCast_mem _ _)
  -- the total step `D`
  set D : ℝ := yB - yA + s / β ^ ℓB with hDdef
  have hD : D = p * (w / β ^ ℓB) := by
    rw [hDdef, hsdef, hX]; field_simp; ring
  have hD0 : 0 ≤ D := by rw [hD]; exact mul_nonneg hp0.le (div_nonneg (by positivity) hpB.le)
  -- the step `u`
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((p : ℝ) / η) hβ
  set u : ℝ := p / β ^ M with hudef
  have hpM : 0 < β ^ M := pow_pos hβ0 _
  have hu0 : 0 < u := div_pos hp0 hpM
  have huη : u < η := by
    rw [hudef, div_lt_iff₀ hpM]; rw [div_lt_iff₀ hη] at hM; linarith
  have huz : u / p ∈ ZInv β := by
    have : u / p = (β ^ M)⁻¹ := by rw [hudef]; field_simp
    rw [this]; exact hinvpow M
  set k : ℕ := ⌊D / u⌋₊ with hkdef
  have hku : (k : ℝ) * u ≤ D := by
    have := Nat.floor_le (div_nonneg hD0 hu0.le)
    rw [← hkdef, le_div_iff₀ hu0] at this; exact this
  have hDk : D - k * u < u := by
    have := Nat.lt_floor_add_one (D / u)
    rw [← hkdef, div_lt_iff₀ hu0] at this; push_cast at this; linarith
  -- one common finite addition
  set zs : List ℝ := (s / β ^ ℓB) :: ((List.range k).map (fun i : ℕ => yA + ((i : ℝ) + 1) * u) ++
    (List.range k).map (fun i : ℕ => yA + ((i : ℝ) + 1) * u + δ)) with hzs
  have hzs' : ∀ z ∈ zs, z ∈ ZInv β ∧ 0 ≤ z := by
    intro z hz
    have huZ : u ∈ ZInv β := by
      have : u = p * (u / p) := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) huz
    rw [hzs, List.mem_cons, List.mem_append, List.mem_map, List.mem_map] at hz
    rcases hz with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact ⟨hdivz _ _ hsz, div_nonneg hs0.le hpB.le⟩
    · refine ⟨Subalgebra.add_mem _ hyA (Subalgebra.mul_mem _ ?_ huZ), by positivity⟩
      exact Subalgebra.add_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.one_mem _)
    · refine ⟨Subalgebra.add_mem _ (Subalgebra.add_mem _ hyA (Subalgebra.mul_mem _ ?_ huZ)) hδz,
        by have : 0 ≤ ((i : ℝ) + 1) * u := by positivity
           linarith⟩
      exact Subalgebra.add_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.one_mem _)
  set ε : ℝ := min (1 / (2 * β ^ g0 β * β ^ ℓA)) (1 / (2 * β ^ g0 β * β ^ ℓB)) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨t, ht0, htε, htF, hzF⟩ := simultaneousFiniteness_of hW hP zs hzs' ε hε0
  have htA : β ^ g0 β * (β ^ ℓA * t) < 1 := by
    have h1 : t < 1 / (2 * β ^ g0 β * β ^ ℓA) := htε.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have e : β ^ g0 β * (β ^ ℓA * t) = t * (2 * β ^ g0 β * β ^ ℓA) / 2 := by ring
    rw [e]; linarith
  have htB : β ^ g0 β * (s + β ^ ℓB * t) < 1 := by
    have h1 : t < 1 / (2 * β ^ g0 β * β ^ ℓB) := htε.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : β ^ g0 β * s ≤ β ^ g0 β * ε' := mul_le_mul_of_nonneg_left hsε hg0.le
    have e : β ^ g0 β * (s + β ^ ℓB * t) = β ^ g0 β * s + t * (2 * β ^ g0 β * β ^ ℓB) / 2 := by
      ring
    rw [e]; linarith
  -- prefix words of the two anchors
  have hFA : FinExp β (β ^ ℓA * t) := finExp_pow_mul hβ htF ℓA
  have hFB : FinExp β (s + β ^ ℓB * t) := by
    have := finExp_pow_mul hβ (hzF (s / β ^ ℓB) List.mem_cons_self) ℓB
    convert this using 1; field_simp
  obtain ⟨eA, hTA⟩ := exists_wordFor hP hqβ hFA htA
  obtain ⟨eB, hTB⟩ := exists_wordFor hP hqβ hFB htB
  -- the word of a prefix followed by an anchor word
  have hcat : ∀ {T E : List (Fin q)}, LegalLF β T → Padded β T → FullLegal β E → Padded β E →
      LegalLF β (T ++ E) ∧ Padded β (T ++ E) := fun hT hTp hE hEp =>
    ⟨((fullLegal_of_padded hP hT hTp).append hE).legalLF, Padded.append_left hEp⟩
  -- the bound at the second anchor
  have hBpt : ∀ τ : Bool, β ^ g0 β * (yA + D + t + (if τ then δ else 0)) < 1 := by
    intro τ
    obtain ⟨T, hTl, hT, hTp, hTv⟩ := hTB eB le_rfl
    set E := if τ then B.Ep else B.Em with hE
    have hEf : FullLegal β E := by rw [hE]; split_ifs; exacts [B.hp, B.hm]
    have hEp : Padded β E := by rw [hE]; split_ifs; exacts [B.hpadp, B.hpadm]
    have hEl : E.length = ℓB := by rw [hE]; split_ifs; exacts [B.hlen, rfl]
    have hEv : valLF β E = β ^ ℓB * (yB + if τ then δ else 0) := by
      rw [hE]; split_ifs
      · rw [hδB]; field_simp
      · rw [add_zero, hyBdef]; field_simp
    obtain ⟨hl, hpd⟩ := hcat hT hTp hEf hEp
    have h1 := valLF_lt_of_padded hβ hl hpd
    rw [valLF_append, hTl, hTv, hEv, List.length_append, hTl, hEl, pow_add] at h1
    have e : β ^ eB * (s + β ^ ℓB * t) + β ^ eB * (β ^ ℓB * (yB + if τ then δ else 0)) =
        β ^ eB * β ^ ℓB * (yA + D + t + if τ then δ else 0) := by
      rw [hDdef]; field_simp; ring
    rw [e] at h1
    have hpos : 0 < β ^ eB * β ^ ℓB := by positivity
    have h2 : (β ^ eB * β ^ ℓB) * (β ^ g0 β * (yA + D + t + if τ then δ else 0)) <
        (β ^ eB * β ^ ℓB) * 1 := by
      have e : (β ^ eB * β ^ ℓB) * (β ^ g0 β * (yA + D + t + if τ then δ else 0)) =
          β ^ g0 β * (β ^ eB * β ^ ℓB * (yA + D + t + if τ then δ else 0)) := by ring
      rw [e, mul_one]; exact h1
    exact lt_of_mul_lt_mul_left h2 hpos.le
  -- words for the interior points
  have hint_word : ∀ (i : ℕ) (τ : Bool), ∃ e : ℕ, ∀ L : ℕ, e ≤ L → i < k →
      ∃ w : List (Fin q), w.length = L ∧ LegalLF β w ∧ Padded β w ∧
        valLF β w = β ^ L * (yA + ((i : ℝ) + 1) * u + t + if τ then δ else 0) := by
    intro i τ
    by_cases hi : i < k
    · have hfin : FinExp β (yA + ((i : ℝ) + 1) * u + t + if τ then δ else 0) := by
        cases τ
        · have := hzF (yA + ((i : ℝ) + 1) * u) (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
          simpa using this
        · have := hzF (yA + ((i : ℝ) + 1) * u + δ) (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
          simp only [ite_true]
          convert this using 1; ring
      have hbd : β ^ g0 β * (yA + ((i : ℝ) + 1) * u + t + if τ then δ else 0) < 1 := by
        have h1 := hBpt τ
        have h2 : ((i : ℝ) + 1) * u ≤ D := by
          have : ((i : ℝ) + 1) ≤ k := by exact_mod_cast hi
          have := mul_le_mul_of_nonneg_right this hu0.le
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hg0.le
        have e1 : β ^ g0 β * (yA + ((i : ℝ) + 1) * u + t + if τ then δ else 0) =
            β ^ g0 β * (yA + D + t + if τ then δ else 0) - (β ^ g0 β * D -
              β ^ g0 β * (((i : ℝ) + 1) * u)) := by ring
        rw [e1]; linarith
      obtain ⟨e, he⟩ := exists_wordFor hP hqβ hfin hbd
      exact ⟨e, fun L hL _ => he L hL⟩
    · exact ⟨0, fun L _ h => absurd h hi⟩
  choose eI heI using hint_word
  set L : ℕ := eA + ℓA + eB + ℓB + ∑ i ∈ Finset.range k, (eI i false + eI i true) with hLdef
  have heIL : ∀ i τ, i < k → eI i τ ≤ L := by
    intro i τ hi
    have h1 : eI i false + eI i true ≤ ∑ j ∈ Finset.range k, (eI j false + eI j true) :=
      Finset.single_le_sum (f := fun j => eI j false + eI j true) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hi)
    cases τ <;> omega
  obtain ⟨TA, hTAl, hTA', hTAp, hTAv⟩ := hTA (L - ℓA) (by omega)
  obtain ⟨TB, hTBl, hTB', hTBp, hTBv⟩ := hTB (L - ℓB) (by omega)
  have hWI : ∀ (i : ℕ) (τ : Bool), ∃ w : List (Fin q), i < k → (w.length = L ∧ LegalLF β w ∧
      Padded β w ∧ valLF β w = β ^ L * (yA + ((i : ℝ) + 1) * u + t + if τ then δ else 0)) := by
    intro i τ
    by_cases hi : i < k
    · obtain ⟨w, hw⟩ := heI i τ L (heIL i τ hi) hi
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun h => absurd h hi⟩
  choose WI hWI using hWI
  -- the chain
  set Wd : ℕ → Bool → List (Fin q) := fun i τ =>
    if i = 0 then TA ++ (if τ then A.Ep else A.Em)
    else if i ≤ k then WI (i - 1) τ else TB ++ (if τ then B.Ep else B.Em) with hWd
  set P : ℕ → ℝ := fun i => if i ≤ k then yA + i * u + t else yA + D + t with hPdef
  have hWdp : ∀ i, i ≤ k + 1 → ∀ τ : Bool, (Wd i τ).length = L ∧ LegalLF β (Wd i τ) ∧
      Padded β (Wd i τ) ∧ valLF β (Wd i τ) = β ^ L * (P i + if τ then δ else 0) := by
    intro i hi τ
    by_cases h0 : i = 0
    · subst h0
      simp only [hWd, hPdef, ite_true, Nat.zero_le, Nat.cast_zero, zero_mul, add_zero]
      set E := if τ then A.Ep else A.Em with hE
      have hEf : FullLegal β E := by rw [hE]; split_ifs; exacts [A.hp, A.hm]
      have hEp : Padded β E := by rw [hE]; split_ifs; exacts [A.hpadp, A.hpadm]
      have hEl : E.length = ℓA := by rw [hE]; split_ifs; exacts [A.hlen, rfl]
      have hEv : valLF β E = β ^ ℓA * (yA + if τ then δ else 0) := by
        rw [hE]; split_ifs
        · rw [hδA]; field_simp
        · rw [add_zero, hyAdef]; field_simp
      obtain ⟨hl, hpd⟩ := hcat hTA' hTAp hEf hEp
      refine ⟨by rw [List.length_append, hTAl, hEl]; omega, hl, hpd, ?_⟩
      rw [valLF_append, hTAl, hTAv, hEv]
      have : β ^ L = β ^ (L - ℓA) * β ^ ℓA := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    · by_cases hik : i ≤ k
      · have hWd' : Wd i τ = WI (i - 1) τ := by simp only [hWd, h0, ite_false, hik, ite_true]
        have hP' : P i = yA + i * u + t := by simp only [hPdef, hik, ite_true]
        obtain ⟨h1, h2, h3, h4⟩ := hWI (i - 1) τ (by omega)
        refine ⟨by rw [hWd']; exact h1, by rw [hWd']; exact h2, by rw [hWd']; exact h3, ?_⟩
        rw [hWd', h4, hP']
        have : ((i - 1 : ℕ) : ℝ) + 1 = i := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this]
      · have hik' : i = k + 1 := by omega
        have hWd' : Wd i τ = TB ++ (if τ then B.Ep else B.Em) := by
          simp only [hWd, h0, ite_false, hik]
        have hP' : P i = yA + D + t := by simp only [hPdef, hik, ite_false]
        set E := if τ then B.Ep else B.Em with hE
        have hEf : FullLegal β E := by rw [hE]; split_ifs; exacts [B.hp, B.hm]
        have hEp : Padded β E := by rw [hE]; split_ifs; exacts [B.hpadp, B.hpadm]
        have hEl : E.length = ℓB := by rw [hE]; split_ifs; exacts [B.hlen, rfl]
        have hEv : valLF β E = β ^ ℓB * (yB + if τ then δ else 0) := by
          rw [hE]; split_ifs
          · rw [hδB]; field_simp
          · rw [add_zero, hyBdef]; field_simp
        obtain ⟨hl, hpd⟩ := hcat hTB' hTBp hEf hEp
        refine ⟨by rw [hWd', List.length_append, hTBl, hEl]; omega, by rw [hWd']; exact hl,
          by rw [hWd']; exact hpd, ?_⟩
        rw [hWd', valLF_append, hTBl, hTBv, hEv, hP']
        have : β ^ L = β ^ (L - ℓB) * β ^ ℓB := by rw [← pow_add]; congr 1; omega
        rw [this, hDdef]; field_simp; ring
  set Col : ℕ → Equiv.Perm F.V0 := fun i => F.R F.V0 (Wd i true) (Wd i false) with hCol
  have hCol0 : Col 0 = A.ρ := by
    simp only [hCol, hWd, ite_true]
    exact A.hR TA (fullLegal_of_padded hP hTA' hTAp)
  have hColk : Col (k + 1) = B.ρ := by
    simp only [hCol, hWd, Nat.add_one_ne_zero, ite_false, show ¬ (k + 1 ≤ k) by omega, ite_true]
    exact B.hR TB (fullLegal_of_padded hP hTB' hTBp)
  -- consecutive certificates
  have hstep : ∀ i, i ≤ k → Col (i + 1) * (Col i)⁻¹ ∈ F.fineGen p η {δK} := by
    intro i hi
    set Y : Bool → Bool → List (Fin q) := fun a τ => if a then Wd (i + 1) τ else Wd i τ with hY
    have hstepP : P (i + 1) - P i = if i < k then u else D - k * u := by
      by_cases hik : i < k
      · simp only [hPdef, show i + 1 ≤ k by omega, hi, ite_true, hik]; push_cast; ring
      · have hik' : i = k := by omega
        rw [hik']
        simp only [hPdef, show ¬ (k + 1 ≤ k) by omega, le_refl, ite_true, ite_false, lt_irrefl]
        ring
    have hval : ∀ a τ, valLF β (Y a τ) = β ^ L * (P (if a then i + 1 else i) + if τ then δ else 0) := by
      intro a τ; cases a
      · simp only [hY, Bool.false_eq_true, ite_false]; exact (hWdp i (by omega) τ).2.2.2
      · simp only [hY, ite_true]; exact (hWdp (i + 1) (by omega) τ).2.2.2
    have hachg : valLF β (Y true false) - valLF β (Y false false) = β ^ L * (P (i + 1) - P i) := by
      rw [hval, hval]; simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]; ring
    have hpL : 0 < β ^ L := pow_pos hβ0 _
    have hst0 : 0 ≤ P (i + 1) - P i := by
      rw [hstepP]; split_ifs; exacts [hu0.le, by linarith]
    have hstη : P (i + 1) - P i < η := by
      rw [hstepP]; split_ifs; exacts [huη, by linarith]
    have hstz : (P (i + 1) - P i) / p ∈ ZInv β := by
      rw [hstepP]; split_ifs
      · exact huz
      · have : (D - k * u) / p = w / β ^ ℓB - k * (u / p) := by rw [hD]; field_simp
        rw [this]
        exact Subalgebra.sub_mem _ (hdivz _ _ hwz) (Subalgebra.mul_mem _
          (Subalgebra.natCast_mem _ _) huz)
    refine ⟨L, Y, ⟨fun a τ => ?_, ⟨δK, rfl, fun a => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · cases a
      · simp only [hY, Bool.false_eq_true, ite_false]
        exact ⟨(hWdp i (by omega) τ).1, (hWdp i (by omega) τ).2.1, (hWdp i (by omega) τ).2.2.1⟩
      · simp only [hY, ite_true]
        exact ⟨(hWdp (i + 1) (by omega) τ).1, (hWdp (i + 1) (by omega) τ).2.1,
          (hWdp (i + 1) (by omega) τ).2.2.1⟩
    · rw [hval, hval]; simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]; ring
    · rw [hachg]; exact mul_nonneg hpL.le hst0
    · rw [hachg, mul_comm η]; exact mul_lt_mul_of_pos_left hstη hpL
    · refine dvd_adjoin_of_zinv hP hinv (Subalgebra.sub_mem _ (valLF_mem_adjoin _)
        (valLF_mem_adjoin _)) (w := β ^ L * ((P (i + 1) - P i) / p))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβz _) hstz) ?_
      rw [hachg]; field_simp
    · simp only [certGen, hY, ite_true, Bool.false_eq_true, ite_false, hCol]
  -- telescoping
  have htel : ∀ j, j ≤ k + 1 → Col j * (Col 0)⁻¹ ∈ Subgroup.closure (F.fineGen p η {δK}) := by
    intro j
    induction j with
    | zero => intro _; rw [mul_inv_cancel]; exact Subgroup.one_mem _
    | succ j ih =>
      intro hj
      have e : Col (j + 1) * (Col 0)⁻¹ = (Col (j + 1) * (Col j)⁻¹) * (Col j * (Col 0)⁻¹) := by
        group
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (hstep j (by omega))) (ih (by omega))
  have hfin := htel (k + 1) le_rfl
  rw [hCol0, hColk] at hfin
  have e : A.ρ * B.ρ⁻¹ = (B.ρ * A.ρ⁻¹)⁻¹ := by group
  rw [e]
  exact Subgroup.inv_mem _ hfin

/-- The anchor of a color `R_U(w⁺, w⁻)`: the words `z c w^±`, `c` a prefix from `V₀` to `U`. -/
theorem exists_anchor (hP : IsPisot β) {U : Finset Q} {wp wm : List (Fin q)}
    (h : Admissible N β U wp wm) :
    ∃ A : F.Anchor, A.ρ = F.R U wp wm ∧
      valLF β A.Ep - valLF β A.Em = β ^ (A.Em.length - wm.length) * (valLF β wp - valLF β wm) ∧
      wm.length ≤ A.Em.length := by
  obtain ⟨hU, hp, hm, hpp, hpm, hlen⟩ := h
  obtain ⟨c, hc, hcR⟩ := F.exists_prefix hU
  have hz := F.endsFull.fullLegal
  have hpf := fullLegal_of_padded hP hp hpp
  have hmf := fullLegal_of_padded hP hm hpm
  refine ⟨⟨F.z ++ c ++ wp, F.z ++ c ++ wm, F.R U wp wm, by simp [hlen],
    (hz.append hc).append hpf, (hz.append hc).append hmf, Padded.append_left hpp,
    Padded.append_left hpm, fun T hT => ?_⟩, rfl, ?_, by simp only [List.length_append]; omega⟩
  · have e1 : T ++ (F.z ++ c ++ wp) = T ++ F.z ++ (c ++ wp) := by simp
    have e2 : T ++ (F.z ++ c ++ wm) = T ++ F.z ++ (c ++ wm) := by simp
    rw [e1, e2, F.R_prefix_z hT (hc.append hpf) (hc.append hmf), hcR wp wm hpf hmf]
  · simp only [valLF_append, List.length_append, Nat.add_sub_cancel]
    ring

/-- A defining difference of `K` with a nonnegative normalized increment `δ` lies in the group
generated by the fine certificates with `τ`-increment `δ`. -/
theorem diff_mem_closure (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) {p : ℕ}
    (hp : 0 < p) (hinv : ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v)
    {η : ℝ} (hη : 0 < η) {U U' : Finset Q} {wp wm wp' wm' : List (Fin q)}
    (h : Admissible N β U wp wm) (h' : Admissible N β U' wp' wm') (hlen : wp.length = wp'.length)
    (hval : valLF β wp - valLF β wm = valLF β wp' - valLF β wm') (δK : Fld β)
    (hδ : valLF β wp - valLF β wm = β ^ wm.length * ((δK : Fld β) : ℝ)) :
    F.R U wp wm * (F.R U' wp' wm')⁻¹ ∈ Subgroup.closure (F.fineGen p η {δK}) := by
  obtain ⟨A, hAρ, hA, hAl⟩ := F.exists_anchor hP h
  obtain ⟨B, hBρ, hB, hBl⟩ := F.exists_anchor hP h'
  have hlm : wm.length = wm'.length := by
    rw [← h.2.2.2.2.2, ← h'.2.2.2.2.2, hlen]
  have hA' : valLF β A.Ep - valLF β A.Em = β ^ A.Em.length * ((δK : Fld β) : ℝ) := by
    rw [hA, hδ, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hAl]
  have hB' : valLF β B.Ep - valLF β B.Em = β ^ B.Em.length * ((δK : Fld β) : ℝ) := by
    rw [hB, ← hval, hδ, hlm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hBl]
  rw [← hAρ, ← hBρ]
  rcases le_total (valLF β A.Em / β ^ A.Em.length) (valLF β B.Em / β ^ B.Em.length) with hle | hle
  · exact F.chain_core hW hP hqβ hp hinv hη δK A B hA' hB' hle
  · have := F.chain_core hW hP hqβ hp hinv hη δK B A hB' hA' hle
    have e : A.ρ * B.ρ⁻¹ = (B.ρ * A.ρ⁻¹)⁻¹ := by group
    rw [e]; exact Subgroup.inv_mem _ this

/-- Conjugation by `τ` maps the closure of `S` into the closure of any set containing `τ S τ⁻¹`. -/
theorem conj_mem_closure {S T : Set (Equiv.Perm F.V0)} (τ : Equiv.Perm F.V0)
    (hST : ∀ x ∈ S, τ * x * τ⁻¹ ∈ T) {x : Equiv.Perm F.V0} (hx : x ∈ Subgroup.closure S) :
    τ * x * τ⁻¹ ∈ Subgroup.closure T := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (hST x hx)
  | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    have e : τ * (x * y) * τ⁻¹ = (τ * x * τ⁻¹) * (τ * y * τ⁻¹) := by group
    rw [e]; exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have e : τ * x⁻¹ * τ⁻¹ = (τ * x * τ⁻¹)⁻¹ := by group
    rw [e]; exact Subgroup.inv_mem _ hx

/-- The value of a low-first word in `ℚ(β)`. -/
def valK (w : List (Fin q)) : Fld β := hornerK β (w.map Fin.val).reverse

theorem coe_valK (w : List (Fin q)) : ((valK (β := β) w : Fld β) : ℝ) = valLF β w := by
  rw [valK, coe_hornerK, valLF_eq_hornerR]

theorem R_swap (U : Finset Q) (wp wm : List (Fin q)) : F.R U wm wp = (F.R U wp wm)⁻¹ := by
  unfold R; group

/-- A defining generator `σ d σ⁻¹` of `K` is a `G`-conjugate of an element of the fine closure for
one nonnegative increment `δ` (independent of `p` and `η`). -/
theorem frameK_gen_rep (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q)
    {k : Equiv.Perm F.V0}
    (hk : k ∈ {k | ∃ σ ∈ F.frameGroup, ∃ d ∈ F.diffs, k = σ * d * σ⁻¹}) :
    ∃ τ ∈ F.frameGroup, ∃ δ : Fld β, 0 ≤ (δ : ℝ) ∧
      (∃ M : ℕ, β ^ M * (δ : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) ∧ ∃ e, k = τ * e * τ⁻¹ ∧
      ∀ p : ℕ, 0 < p → (∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v) →
        ∀ η : ℝ, 0 < η → e ∈ Subgroup.closure (F.fineGen p η {δ}) := by
  obtain ⟨σ, hσ, d, ⟨U, wp, wm, U', wp', wm', h, h', hlen, hval, rfl⟩, rfl⟩ := hk
  have hβ0 : (0 : ℝ) < β := by linarith [hP.2.1]
  have hlm : wm.length = wm'.length := by rw [← h.2.2.2.2.2, ← h'.2.2.2.2.2, hlen]
  rcases le_total 0 (valLF β wp - valLF β wm) with hs | hs
  · set δK : Fld β := (valK wp - valK wm) / gen β ^ wm.length with hδK
    have hδ : valLF β wp - valLF β wm = β ^ wm.length * ((δK : Fld β) : ℝ) := by
      rw [hδK]; push_cast [coe_valK, coe_gen]; field_simp
    refine ⟨σ, hσ, δK, ?_, ⟨wm.length, ?_⟩, _, rfl, fun p hp hinv η hη =>
      F.diff_mem_closure hW hP hqβ hp hinv hη h h' hlen hval δK hδ⟩
    swap
    · rw [← hδ]
      exact Subalgebra.sub_mem _ (valLF_mem_adjoin _) (valLF_mem_adjoin _)
    by_contra hneg
    push Not at hneg
    have : β ^ wm.length * ((δK : Fld β) : ℝ) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  · have hs' : 0 ≤ valLF β wm - valLF β wp := by linarith
    have hsw : Admissible N β U wm wp :=
      ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.symm⟩
    have hsw' : Admissible N β U' wm' wp' :=
      ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.symm⟩
    set δK : Fld β := (valK wm - valK wp) / gen β ^ wp.length with hδK
    have hδ : valLF β wm - valLF β wp = β ^ wp.length * ((δK : Fld β) : ℝ) := by
      rw [hδK]; push_cast [coe_valK, coe_gen]; field_simp
    have hval' : valLF β wm - valLF β wp = valLF β wm' - valLF β wp' := by linarith
    refine ⟨σ * F.R U wp wm, F.frameGroup.mul_mem hσ (F.R_mem hP h), δK, ?_, ⟨wp.length, ?_⟩,
      (F.R U wm wp * (F.R U' wm' wp')⁻¹)⁻¹, ?_, fun p hp hinv η hη =>
        Subgroup.inv_mem _ (F.diff_mem_closure hW hP hqβ hp hinv hη hsw hsw' hlm hval' δK hδ)⟩
    · by_contra hneg
      push Not at hneg
      have : β ^ wp.length * ((δK : Fld β) : ℝ) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      linarith
    · rw [← hδ]
      exact Subalgebra.sub_mem _ (valLF_mem_adjoin _) (valLF_mem_adjoin _)
    · rw [F.R_swap U wp wm, F.R_swap U' wp' wm']; group

/-- Paper, Appendix C, Lemma `c:contact-edges` (fine form): a fixed finite set `Ds` of
nonnegative increments such that for every `p` with `β` invertible modulo `p` and every `η > 0`
the fine certificate generators generate a group containing `K`. -/
theorem frameK_le_fine (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) :
    ∃ Ds : Finset (Fld β), (∀ δ ∈ Ds, 0 ≤ (δ : ℝ) ∧
        ∃ M : ℕ, β ^ M * (δ : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) ∧ ∀ p : ℕ, 0 < p →
      (∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v) → ∀ η : ℝ, 0 < η →
      F.frameK ≤ Subgroup.closure (F.fineGen p η (Ds : Set (Fld β))) := by
  classical
  set S : Set (Equiv.Perm F.V0) := {k | ∃ σ ∈ F.frameGroup, ∃ d ∈ F.diffs, k = σ * d * σ⁻¹}
    with hSdef
  have hS : S.Finite := Set.toFinite S
  have hrep : ∀ k ∈ S, ∃ δ' : Fld β, (0 ≤ (δ' : ℝ) ∧
      ∃ M : ℕ, β ^ M * (δ' : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) ∧ ∀ p : ℕ, 0 < p →
      (∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v) → ∀ η : ℝ, 0 < η →
      k ∈ Subgroup.closure (F.fineGen p η {δ'}) := by
    intro k hk
    obtain ⟨τ, hτ, δ, hδ, ⟨M, hM⟩, e, rfl, he⟩ := F.frameK_gen_rep hW hP hqβ hk
    obtain ⟨j, hj⟩ := F.conj_fineGen hP hτ
    have hβ0 : (0 : ℝ) < β := by linarith [hP.2.1]
    refine ⟨(gen β)⁻¹ ^ j * δ, ⟨?_, M + j, ?_⟩, fun p hp hinv η hη => ?_⟩
    · push_cast [coe_gen]; positivity
    · push_cast [coe_gen]
      have : β ^ (M + j) * ((β⁻¹) ^ j * (δ : ℝ)) = β ^ M * (δ : ℝ) := by
        rw [pow_add, inv_pow]; field_simp
      rw [this]; exact hM
    · have := F.conj_mem_closure τ (fun x hx => hj p η {δ} hη x hx) (he p hp hinv η hη)
      simpa only [Set.image_singleton] using this
  choose! δf hδf0 hδf using hrep
  refine ⟨hS.toFinset.image δf, ?_, ?_⟩
  · intro δ hδ
    rw [Finset.mem_image] at hδ
    obtain ⟨k, hk, rfl⟩ := hδ
    exact hδf0 k ((Set.Finite.mem_toFinset hS).1 hk)
  · intro p hp hinv η hη
    rw [frameK, Subgroup.closure_le]
    intro k hk
    refine Subgroup.closure_mono (F.fineGen_mono ?_) (hδf k hk p hp hinv η hη)
    rw [Set.singleton_subset_iff, Finset.mem_coe, Finset.mem_image]
    exact ⟨k, (Set.Finite.mem_toFinset hS).2 hk, rfl⟩

/-- The fine generators as a family indexed by `Fin n`, `n ≤ |Sym(V₀)|` independent of `p`. -/
theorem frameK_le_family (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) :
    ∃ Ds : Finset (Fld β), (∀ δ ∈ Ds, 0 ≤ (δ : ℝ) ∧
        ∃ M : ℕ, β ^ M * (δ : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) ∧ ∀ p : ℕ, 0 < p →
      (∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v) → ∀ η : ℝ, 0 < η →
      ∃ n ≤ Nat.card (Equiv.Perm F.V0), ∃ m : Fin n → ℕ,
        ∃ Y : Fin n → Bool → Bool → List (Fin q),
          (∀ e, IsCert p η (Ds : Set (Fld β)) (m e) (Y e)) ∧
          F.frameK ≤ Subgroup.closure (Set.range fun e => F.certGen (Y e)) := by
  obtain ⟨Ds, hDs0, hK⟩ := F.frameK_le_fine hW hP hqβ
  refine ⟨Ds, hDs0, fun p hp hinv η hη => ?_⟩
  classical
  set T := (Set.toFinite (F.fineGen p η (Ds : Set (Fld β)))).toFinset with hT
  have hcert : ∀ x : T, ∃ mY : ℕ × (Bool → Bool → List (Fin q)),
      IsCert p η (Ds : Set (Fld β)) mY.1 mY.2 ∧ x.1 = F.certGen mY.2 := by
    rintro ⟨x, hx⟩
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨m, Y, h1, h2⟩ := hx
    exact ⟨(m, Y), h1, h2⟩
  choose mY hmY using hcert
  refine ⟨T.card, ?_, fun i => (mY (T.equivFin.symm i)).1, fun i => (mY (T.equivFin.symm i)).2,
    fun i => (hmY (T.equivFin.symm i)).1, ?_⟩
  · rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ T
  · refine (hK p hp hinv η hη).trans (Subgroup.closure_mono ?_)
    intro x hx
    have hxT : x ∈ T := (Set.Finite.mem_toFinset _).2 hx
    refine ⟨T.equivFin ⟨x, hxT⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (hmY ⟨x, hxT⟩).2.symm

end PisotFrame

end

end GelfondSarnak.Pisot
