import Mathlib
import CollapseOnePoint
import D5.S3.Geometry.Gluing.DiagonalReducedMappingCone

namespace LadderTargetBridge

open Set Topology Metric D5.S3.Geometry.FiniteConeUnionWedge
open D5.S3.Geometry.Gluing.ReducedMappingCone
open scoped unitInterval

noncomputable section

private theorem cubeBoundary_closed : IsClosed (Cube.boundary (Fin 3)) := by
  have h : Cube.boundary (Fin 3) = ⋃ i : Fin 3, {x : I^(Fin 3) | x i = 0 ∨ x i = 1} := by
    ext x
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_singleton.preimage (continuous_apply i)).union
      (isClosed_singleton.preimage (continuous_apply i))

private theorem cubeBoundary_nonempty : (Cube.boundary (Fin 3)).Nonempty :=
  ⟨fun _ => 0, 0, Or.inl rfl⟩

private theorem interior_iff (x : I^(Fin 3)) :
    x ∈ (Cube.boundary (Fin 3))ᶜ ↔ ∀ i, 0 < (x i).val ∧ (x i).val < 1 := by
  simp only [mem_compl_iff, Cube.boundary, mem_ofPred_eq, not_exists, not_or]
  constructor
  · intro h i
    obtain ⟨hnz, hno⟩ := h i
    exact ⟨lt_of_le_of_ne (x i).property.1 (fun e => hnz (Subtype.ext e.symm)),
      lt_of_le_of_ne (x i).property.2 (fun e => hno (Subtype.ext e))⟩
  · intro h i
    exact ⟨fun e => (ne_of_gt (h i).1) (congrArg Subtype.val e),
      fun e => (ne_of_lt (h i).2) (congrArg Subtype.val e)⟩

private def cubeInteriorEquiv :
    ↥((Cube.boundary (Fin 3))ᶜ) ≃ₜ (Fin 3 → Set.Ioo (0 : ℝ) 1) where
  toFun x i := ⟨(x.val i).val, (interior_iff x.val).mp x.property i⟩
  invFun x := ⟨fun i => ⟨(x i).val, ⟨(x i).property.1.le, (x i).property.2.le⟩⟩,
    (interior_iff _).mpr (fun i => (x i).property)⟩
  left_inv x := by ext i; rfl
  right_inv x := by ext i; rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

private def intervalEquivReal : Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  ((affineHomeomorph (2 : ℝ) (-1) (by norm_num)).subtype
    (p := fun x => x ∈ Set.Ioo (0 : ℝ) 1)
    (q := fun x => x ∈ Set.Ioo (-1 : ℝ) 1)
    (by intro x; change (0 < x ∧ x < 1) ↔ (-1 < 2*x-1 ∧ 2*x-1 < 1); constructor <;> intro h <;> constructor <;> linarith [h.1,h.2])).trans
    (orderIsoIooNegOneOne ℝ).symm.toHomeomorph

def cubeSphereHomeo : CubeSphereThree ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (collapseToOnePoint _ cubeBoundary_closed cubeBoundary_nonempty).trans
    (((cubeInteriorEquiv.trans (Homeomorph.piCongrRight fun _ => intervalEquivReal)).onePointCongr).trans
      (onePointEquivSphereOfFinrankEq (by simp : Module.finrank ℝ (Fin 3 → ℝ) + 1 = Fintype.card (Fin 4))))

def shiftedSphere : Type := {x : Fin 4 → ℝ //
  ∑ j, (x j - (if j = 0 then 1 else 0))^2 = 1}
instance : TopologicalSpace shiftedSphere := inferInstanceAs
  (TopologicalSpace {x : Fin 4 → ℝ // ∑ j, (x j - (if j = 0 then 1 else 0))^2 = 1})

def sphereOrigin : shiftedSphere := ⟨0, by norm_num [Fin.sum_univ_four]⟩

private def pole : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (-1)
private theorem pole_norm : ‖pole‖ = 1 := by simp [pole]

private def spherePoint : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pole, mem_sphere_zero_iff_norm.mpr pole_norm⟩

private def alignHomeo (b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    {e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 //
      e b = spherePoint} := by
  let R := (ℝ ∙ (b.val - pole))ᗮ.reflection
  let e := R.toHomeomorph.subtype (p := fun x => x ∈ sphere 0 1)
    (q := fun x => x ∈ sphere 0 1) (fun x => by
      simp only [mem_sphere_zero_iff_norm]
      change ‖x‖ = 1 ↔ ‖R x‖ = 1
      rw [R.norm_map])
  refine ⟨e, Subtype.ext ?_⟩
  exact Submodule.reflection_sub (by rw [mem_sphere_zero_iff_norm.mp b.property, pole_norm])

private def realCoordinates : EuclideanSpace ℝ (Fin 4) ≃ₜ (Fin 4 → ℝ) :=
  PiLp.homeomorph 2 _

private def shiftHomeo : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ shiftedSphere :=
  ((realCoordinates.trans (Homeomorph.addLeft (fun j : Fin 4 => if j = 0 then 1 else 0))).subtype
    (fun x => by
      rw [EuclideanSpace.sphere_zero_eq 1 (by norm_num)]
      change (∑ j, x j ^ 2 = (1 : ℝ)^2) ↔ (∑ j, ((if j = 0 then 1 else 0) + x j - (if j = 0 then 1 else 0)) ^ 2 = 1)
      simp))

def basedSphereHomeo : {e : CubeSphereThree ≃ₜ shiftedSphere //
    e cubeSphereThreeBase = sphereOrigin} := by
  let a := alignHomeo (cubeSphereHomeo cubeSphereThreeBase)
  refine ⟨cubeSphereHomeo.trans (a.val.trans shiftHomeo), ?_⟩
  change shiftHomeo (a.val (cubeSphereHomeo cubeSphereThreeBase)) = sphereOrigin
  rw [a.property]
  apply Subtype.ext
  funext i
  change ((if i = 0 then 1 else 0) : ℝ) + pole i = 0
  simp [pole, EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> norm_num

end
end LadderTargetBridge
