import GelfondSarnak.Effective.MomentBound

/-!
# The certificate algorithm

Paper: e:effective. The two searches as executable functions. Their only inputs are the
substitution, the base (full torus or the line of an integral column) and the word output; the
Perron value is not an input. The searches enumerate all certificates and return the first one which
passes the exact rational check. The returned savings and constants are the rational numbers
`EffCert.momentSaving`, `EffCert.momentConst` and `effWord`, computed from the certificate.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

variable {d : ℕ}

/-! ### Moment certificates -/

/-- Paper: e:effective. The search on a base finds a certificate. -/
def EffTerminates (σ : Substitution (Fin d)) (base : EffBase d) : Prop :=
  ∃ n, effSearch σ base n = true

instance effSearch_decidable (σ : Substitution (Fin d)) (base : EffBase d) :
    DecidablePred fun n => effSearch σ base n = true := fun _ => inferInstance

theorem effSearch_some {σ : Substitution (Fin d)} {base : EffBase d} {n : ℕ}
    (h : effSearch σ base n = true) :
    ∃ c : EffCert d, (Encodable.decode n : Option (EffCert d)) = some c ∧
      effCheck σ base c = true := by
  unfold effSearch at h
  split at h
  · next c hc => exact ⟨c, hc, h⟩
  · exact absurd h (by simp)

theorem effSearch_encode {σ : Substitution (Fin d)} {base : EffBase d} {c : EffCert d}
    (h : effCheck σ base c = true) : effSearch σ base (Encodable.encode c) = true := by
  simp [effSearch, h]

/-- Paper: e:effective. The algorithm on a base: the first certificate which passes. -/
def effRun (σ : Substitution (Fin d)) (base : EffBase d) (h : EffTerminates σ base) : EffCert d :=
  (Encodable.decode (Nat.find h) : Option (EffCert d)).get (by
    obtain ⟨c, hc, -⟩ := effSearch_some (Nat.find_spec h)
    rw [hc]; rfl)

/-- The returned certificate passes the check. -/
theorem effRun_check (σ : Substitution (Fin d)) (base : EffBase d) (h : EffTerminates σ base) :
    effCheck σ base (effRun σ base h) = true := by
  obtain ⟨c, hc, hc'⟩ := effSearch_some (Nat.find_spec h)
  have : effRun σ base h = c := by simp only [effRun, hc, Option.get_some]
  rw [this]; exact hc'

/-! ### Word certificates -/

/-- The line of the output word lengths of level `B`. -/
def effWordBase {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (B : ℕ) : EffBase d :=
  .line fun k => (outputWord σ π B k).length

/-- Paper: e:effective. The check of a certificate for a word output. -/
def effWordCheck {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (c : EffCert d) : Bool :=
  effCheck σ (effWordBase σ π c.B) c

/-- Paper: e:effective. One step of the search for a word output. -/
def effWordSearch {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (n : ℕ) : Bool :=
  match (Encodable.decode n : Option (EffCert d)) with
  | some c => effWordCheck σ π c
  | none => false

/-- Paper: e:effective. The search for a word output finds a certificate. -/
def EffWordTerminates {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) : Prop :=
  ∃ n, effWordSearch σ π n = true

theorem effWordSearch_some {b : ℕ} {σ : Substitution (Fin d)} {π : WordOutput d b} {n : ℕ}
    (h : effWordSearch σ π n = true) :
    ∃ c : EffCert d, (Encodable.decode n : Option (EffCert d)) = some c ∧
      effWordCheck σ π c = true := by
  unfold effWordSearch at h
  split at h
  · next c hc => exact ⟨c, hc, h⟩
  · exact absurd h (by simp)

theorem effWordSearch_encode {b : ℕ} {σ : Substitution (Fin d)} {π : WordOutput d b}
    {c : EffCert d} (h : effWordCheck σ π c = true) :
    effWordSearch σ π (Encodable.encode c) = true := by
  simp [effWordSearch, h]

/-- Paper: e:effective. The algorithm for a word output: the first certificate which passes. -/
def effWordRun {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b)
    (h : EffWordTerminates σ π) : EffCert d :=
  (Encodable.decode (Nat.find h) : Option (EffCert d)).get (by
    obtain ⟨c, hc, -⟩ := effWordSearch_some (Nat.find_spec h)
    rw [hc]; rfl)

theorem effWordRun_check {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b)
    (h : EffWordTerminates σ π) : effWordCheck σ π (effWordRun σ π h) = true := by
  obtain ⟨c, hc, hc'⟩ := effWordSearch_some (Nat.find_spec h)
  have : effWordRun σ π h = c := by simp only [effWordRun, hc, Option.get_some]
  rw [this]; exact hc'

end GelfondSarnak.Spectral
