-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.Quantum.Divergence.FaithfulConditionalGap

open D5.S3.Quantum.Divergence.FaithfulConditionalGap

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨D, N, hComplete, hGap, hConditional⟩ := result
  let d : HGNWGap.Divergence := fun ρ σ => D.value ρ σ
  refine ⟨d, ⟨?_, ?_⟩, Fin 2, Fin 2, inferInstance, inferInstance,
    inferInstance, inferInstance, N.toCompletelyPositiveMap, N.trace_preserving, ?_⟩
  · intro A _ _ ρ σ
    exact ⟨D.nonnegative ρ σ, D.faithful ρ σ⟩
  · intro A B _ _ _ _ Φ hΦ ρ σ
    exact D.dataProcessing ⟨Φ, hΦ⟩ ρ σ
  · change completeCoefficient D N < conditionalCoefficient D N
    exact lt_of_le_of_lt hComplete (lt_of_lt_of_le hGap hConditional)
