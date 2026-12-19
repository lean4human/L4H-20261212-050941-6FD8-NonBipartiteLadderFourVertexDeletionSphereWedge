-- trureturing-ref: e40653c3d2b7d7a6f198e2ecb7b56436527c5e11
import Target
import GraphBridge
import WedgeBridge
import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionHomotopy

open LadderTargetBridge
open BipartiteLadder
open BipartiteLadder.FourDeletionCokernel
open D5.S3.Geometry
open Gluing.ReducedMappingCone

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro n twisted hn hparity
  let : NeZero n := ⟨by omega⟩
  obtain ⟨k, c, hk, hc, htop⟩ := fourDeletionHomotopy twisted hn
  have hcZero : c = 0 := by simpa [not_allowed twisted hparity] using hc
  rw [hcZero] at hk htop
  have hb : (k : ℤ) = frozenBeta n twisted := by
    rw [frozenBeta_eq twisted hn]
    simpa using hk
  use k
  constructor
  · rw [hb]
    symm
    unfold frozenBeta
    congr 3
    · apply congrArg Finset.card
      apply Finset.ext
      intro S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rfl
    · apply Finset.ext
      intro S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rfl
  obtain ⟨e⟩ := htop
  let f := (wedgeHomeomorphism k).toHomotopyEquiv
  have hreal := realization_eq twisted hn
  let eReal : ↥(targetRealization (graph n twisted)) ≃ₜ
      FiniteSubcomplexCylinder.Space (fourDeletionCutComplex twisted hn) :=
    Homeomorph.setCongr hreal.symm
  exact ⟨eReal.toHomotopyEquiv.trans (e.trans f)⟩
