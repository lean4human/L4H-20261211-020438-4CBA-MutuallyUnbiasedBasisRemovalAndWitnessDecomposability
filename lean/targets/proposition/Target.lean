import Mathlib

open scoped ComplexOrder

def wishpool_target_prop : Prop :=
  ∃ (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
      (U : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (s : Fin d) (S : Finset (Fin m)),
    let zeroBasis : Fin m := ⟨0, hm⟩
    let BipartiteMatrix := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
    let partialTranspose (M : BipartiteMatrix) : BipartiteMatrix :=
      Matrix.of fun x y => M (x.1, y.2) (y.1, x.2)
    let isDecomposable (M : BipartiteMatrix) : Prop :=
      ∃ A B : BipartiteMatrix,
        A.PosSemidef ∧ B.PosSemidef ∧ M = A + partialTranspose B
    let shiftedProjector : BipartiteMatrix :=
      Finset.univ.sum fun l : Fin d =>
        Matrix.single (l, l + s) (l, l + s) (1 : ℂ)
    let projector (α : Fin m) (i : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.vecMulVec (fun x => U α x i) (fun x => star (U α x i))
    let witness (T : Finset (Fin m)) : BipartiteMatrix :=
      (((d : ℂ) + (T.card : ℂ) - 1) / (d : ℂ)) • 1 - shiftedProjector -
        (T.erase zeroBasis).sum (fun α =>
          Finset.univ.sum fun i : Fin d =>
            Matrix.kronecker (projector α i) ((projector α i).map (star : ℂ → ℂ)))
    (∀ α, U α ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
    U zeroBasis = 1 ∧
    (∀ α β, α ≠ β → ∀ i j,
      ‖(Matrix.conjTranspose (U α) * U β) i j‖ ^ 2 = 1 / (d : ℝ)) ∧
    zeroBasis ∈ S ∧ S.card < m ∧
    ¬ (witness Finset.univ).PosSemidef ∧
    isDecomposable (witness Finset.univ) ∧
    ¬ isDecomposable (witness S)
