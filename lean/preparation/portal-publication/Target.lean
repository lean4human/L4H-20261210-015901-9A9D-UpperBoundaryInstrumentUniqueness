import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

abbrev DeferredInstrumentTarget.Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev DeferredInstrumentTarget.OutcomeMap (d : ℕ) :=
  DeferredInstrumentTarget.Mat d →ₗ[ℂ] DeferredInstrumentTarget.Mat d

/-- The projector onto the basis vector given by column x of U. -/
noncomputable def DeferredInstrumentTarget.Q {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) : DeferredInstrumentTarget.Mat d :=
  (U : DeferredInstrumentTarget.Mat d) * Matrix.single x x (1 : ℂ) *
    (U : DeferredInstrumentTarget.Mat d).conjTranspose

noncomputable def DeferredInstrumentTarget.Qs {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (s : ℝ) (x : Fin d) :
    DeferredInstrumentTarget.Mat d :=
  (s : ℂ) • DeferredInstrumentTarget.Q U x + (((1 - s) / (d : ℝ) : ℝ) : ℂ) • 1

noncomputable def DeferredInstrumentTarget.It {d : ℕ} (t : ℝ) :
    DeferredInstrumentTarget.OutcomeMap d :=
  (t : ℂ) • LinearMap.id +
    (((1 - t) / (d : ℝ) : ℝ) : ℂ) •
      (Matrix.traceLinearMap (Fin d) ℂ ℂ).smulRight (1 : DeferredInstrumentTarget.Mat d)

/-- The upper boundary of the compatibility region in Eq. (33). -/
noncomputable def DeferredInstrumentTarget.sMax (d : ℕ) (t : ℝ) : ℝ :=
  (((d : ℝ) ^ 2 - 2) * (1 - t) +
      2 * Real.sqrt ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1)) /
    (d : ℝ) ^ 2

noncomputable def DeferredInstrumentTarget.a2 (d : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (t * ((d : ℝ) ^ 2 - 1) + 1) - Real.sqrt (1 - t)) / (d : ℝ)

noncomputable def DeferredInstrumentTarget.b (t : ℝ) : ℝ := Real.sqrt (1 - t)

/-- The outcome map of the instrument in Eq. (43). -/
noncomputable def DeferredInstrumentTarget.Itilde {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ) (x : Fin d) :
    DeferredInstrumentTarget.OutcomeMap d where
  toFun ρ := (1 / (d : ℂ)) •
    (((((DeferredInstrumentTarget.b t) ^ 2 : ℝ) : ℂ) *
        Matrix.trace (ρ * DeferredInstrumentTarget.Q U x)) • 1 +
      (((DeferredInstrumentTarget.a2 d t * DeferredInstrumentTarget.b t : ℝ) : ℂ) •
        (ρ * DeferredInstrumentTarget.Q U x + DeferredInstrumentTarget.Q U x * ρ)) +
      (((DeferredInstrumentTarget.a2 d t) ^ 2 : ℝ) : ℂ) • ρ)
  map_add' ρ σ := by
    ext i j
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, smul_add, add_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    ring_nf
  map_smul' c ρ := by
    ext i j
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply]
    split_ifs <;> ring

/-- Complete positivity expressed by positivity of the Choi matrix. -/
def DeferredInstrumentTarget.isCompletelyPositive {d : ℕ}
    (J : DeferredInstrumentTarget.OutcomeMap d) : Prop :=
  (show Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ from
    fun (j₁, i₁) (j₂, i₂) ↦ J (Matrix.single i₁ i₂ 1) j₁ j₂).PosSemidef

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ),
      -1 / ((d : ℝ) ^ 2 - 1) ≤ t → t ≤ 1 →
      ∀ (J : Fin d → DeferredInstrumentTarget.OutcomeMap d),
        ((∀ x, DeferredInstrumentTarget.isCompletelyPositive (J x)) ∧
          (∑ x, J x = DeferredInstrumentTarget.It t) ∧
          (∀ x ρ, Matrix.trace (J x ρ) =
            Matrix.trace (ρ * DeferredInstrumentTarget.Qs U (DeferredInstrumentTarget.sMax d t) x))) ↔
        (∀ x, J x = DeferredInstrumentTarget.Itilde U t x)
