import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Matrix.Order

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder

/-- A density matrix may be singular. -/
def HGNWGap.State (A : Type) [Fintype A] [DecidableEq A] :=
  {ρ : CStarMatrix A A ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

def HGNWGap.Divergence :=
  ∀ {A : Type} [Fintype A] [DecidableEq A], HGNWGap.State A → HGNWGap.State A → ℝ

def HGNWGap.TracePreserving {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ)) : Prop :=
  ∀ X : CStarMatrix A A ℂ, Matrix.trace (Φ X) = Matrix.trace X

open HGNWGap

noncomputable def HGNWGap.output {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
    (hΦ : TracePreserving Φ) (ρ : State A) : State B :=
  ⟨Φ ρ.val, map_nonneg Φ ρ.property.1, (hΦ ρ.val).trans ρ.property.2⟩

def HGNWGap.FaithfulDPI (D : Divergence) : Prop :=
  (∀ (A : Type) [Fintype A] [DecidableEq A] (ρ σ : State A),
    0 ≤ D ρ σ ∧ (D ρ σ = 0 ↔ ρ = σ)) ∧
  (∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
    (hΦ : TracePreserving Φ) (ρ σ : State A),
    D (output Φ hΦ ρ) (output Φ hΦ σ) ≤ D ρ σ)

noncomputable def HGNWGap.blocks (R A : Type)
    [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] :
    CStarMatrix R R (CStarMatrix A A ℂ) ≃⋆ₐ[ℂ] CStarMatrix (R × A) (R × A) ℂ :=
  StarAlgEquiv.ofAlgEquiv
    ((CStarMatrix.ofMatrixStarAlgEquiv (n := R)).symm.toAlgEquiv.trans
      ((Matrix.compAlgEquiv R A ℂ ℂ).trans
        (CStarMatrix.ofMatrixStarAlgEquiv (n := R × A)).toAlgEquiv))
    (by
      intro X
      ext ⟨i, a⟩ ⟨j, b⟩
      change (star X) i j a b = star (X j i b a)
      rw [CStarMatrix.star_apply, CStarMatrix.star_apply])

/-- Apply the channel entrywise to the reference-indexed blocks. -/
noncomputable def HGNWGap.jointOutput {R A B : Type}
    [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
    (hΦ : TracePreserving Φ) (ρ : State (R × A)) : State (R × B) := by
  let X := (blocks R A).symm ρ.val
  have hX : 0 ≤ X := map_nonneg (blocks R A).symm ρ.property.1
  refine ⟨blocks R B (X.map Φ), ?_, ?_⟩
  · exact map_nonneg (blocks R B) (CompletelyPositiveMap.map_cstarMatrix_nonneg Φ X hX)
  · calc
      Matrix.trace (blocks R B (X.map Φ)) = ∑ i : R, Matrix.trace (Φ (X i i)) := by
        change (∑ p : R × B, (blocks R B (X.map Φ)) p p) =
          ∑ i : R, ∑ b : B, Φ (X i i) b b
        rw [Fintype.sum_prod_type] <;> rfl
      _ = ∑ i : R, Matrix.trace (X i i) := by
        exact Finset.sum_congr rfl (fun i _ => hΦ (X i i))
      _ = Matrix.trace ρ.val := by
        change (∑ i : R, ∑ a : A, ρ.val (i, a) (i, a)) =
          ∑ p : R × A, ρ.val p p
        rw [Fintype.sum_prod_type]
      _ = 1 := ρ.property.2

/-- Trace out the channel input, retaining the reference state. -/
noncomputable def HGNWGap.marginal {R A : Type}
    [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
    (ρ : State (R × A)) : State R := by
  let X := CStarMatrix.ofMatrix.symm ρ.val
  let M : Matrix R R ℂ := fun i j => ∑ a : A, X (i, a) (j, a)
  refine ⟨CStarMatrix.ofMatrix M, ?_, ?_⟩
  · have hX : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
        (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.property.1)
    have hM : M = ∑ a : A, X.submatrix (fun i => (i, a)) (fun j => (j, a)) := by
      ext i j
      simp [M, Matrix.sum_apply, Matrix.submatrix_apply]
    apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    apply Matrix.PosSemidef.nonneg
    rw [hM]
    exact Matrix.posSemidef_sum _ (fun a _ => hX.submatrix (fun i => (i, a)))
  · change (∑ i : R, ∑ a : A, ρ.val (i, a) (i, a)) = 1
    have htrace : (∑ p : R × A, ρ.val p p) = 1 := ρ.property.2
    rw [Fintype.sum_prod_type] at htrace
    exact htrace

def HGNWGap.completeRatios {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (D : Divergence)
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
    (hΦ : TracePreserving Φ) : Set ℝ :=
  {x | ∃ (R : Type) (fR : Fintype R) (dR : DecidableEq R),
    letI := fR
    letI := dR
    ∃ ρ σ : State (R × A),
      marginal ρ = marginal σ ∧ 0 < D ρ σ ∧
      x = D (jointOutput Φ hΦ ρ) (jointOutput Φ hΦ σ) / D ρ σ}

def HGNWGap.conditionalRatios {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (D : Divergence)
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
    (hΦ : TracePreserving Φ) : Set ℝ :=
  {x | ∃ (R : Type) (fR : Fintype R) (dR : DecidableEq R),
    letI := fR
    letI := dR
    ∃ ρ σ : State (R × A),
      let m := D (marginal ρ) (marginal σ)
      0 < D ρ σ - m ∧
      x = (D (jointOutput Φ hΦ ρ) (jointOutput Φ hΦ σ) - m) / (D ρ σ - m)}

/-- The inserted zero gives the value prescribed for an empty feasible set. -/
def wishpool_target_prop : Prop :=
  ∃ D : Divergence, FaithfulDPI D ∧
    ∃ (A B : Type) (fA : Fintype A) (dA : DecidableEq A)
      (fB : Fintype B) (dB : DecidableEq B),
      letI := fA
      letI := dA
      letI := fB
      letI := dB
      ∃ (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
        (hΦ : TracePreserving Φ),
        sSup (insert 0 (HGNWGap.completeRatios D Φ hΦ)) <
          sSup (insert 0 (HGNWGap.conditionalRatios D Φ hΦ))
