import Mathlib

namespace LadderTargetBridge

def coordinateWedge (copies : ℕ) :=
  {x : Fin copies × Fin 4 → ℝ // x = 0 ∨
    ∃ i : Fin copies,
      Finset.sum Finset.univ (fun j : Fin 4 =>
        (x (i, j) - (if j = 0 then 1 else 0)) ^ 2) = 1 ∧
      ∀ j : Fin copies, j ≠ i → ∀ a : Fin 4, x (j, a) = 0}

instance (copies : ℕ) : TopologicalSpace (coordinateWedge copies) :=
  inferInstanceAs (TopologicalSpace {x : Fin copies × Fin 4 → ℝ // x = 0 ∨
    ∃ i : Fin copies, Finset.sum Finset.univ (fun j : Fin 4 =>
      (x (i, j) - (if j = 0 then 1 else 0)) ^ 2) = 1 ∧
      ∀ j : Fin copies, j ≠ i → ∀ a : Fin 4, x (j, a) = 0})

end LadderTargetBridge
