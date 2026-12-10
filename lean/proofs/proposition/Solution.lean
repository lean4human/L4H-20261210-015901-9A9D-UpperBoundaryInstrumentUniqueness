-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Quantum.Measurement.DeferredInstrumentUniqueness

open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.Quantum.Measurement

private theorem target_cp_iff {d : ℕ} (J : DeferredInstrumentTarget.OutcomeMap d) :
    DeferredInstrumentTarget.isCompletelyPositive J ↔ MatrixMap.IsCompletelyPositive J :=
  (MatrixMap.choi_PSD_iff_CP_map J).symm

private theorem target_channel_eq {d : ℕ} (t : ℝ) :
    DeferredInstrumentTarget.It (d := d) t = DeferredInstrumentUniqueness.It t := by
  simp only [DeferredInstrumentTarget.It, DeferredInstrumentUniqueness.It,
    D5.S3.Quantum.QuantumChannels.TracePreservingEigenvalueBound.depolarized, sub_sub_cancel]

private theorem target_effect_eq {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (s : ℝ) (x : Fin d) :
    DeferredInstrumentTarget.Qs U s x = DeferredInstrumentUniqueness.Qs U s x := rfl

private theorem target_boundary_eq (d : ℕ) (t : ℝ) :
    DeferredInstrumentTarget.sMax d t = DeferredInstrumentUniqueness.sMax d t := rfl

private theorem target_instrument_eq {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (t : ℝ) (x : Fin d) :
    DeferredInstrumentTarget.Itilde U t x = DeferredInstrumentUniqueness.Itilde U t x := rfl

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, DeferredInstrumentUniqueness.claim, target_cp_iff,
    target_channel_eq, target_effect_eq, target_boundary_eq, target_instrument_eq] using
    DeferredInstrumentUniqueness.result
