import CubeSphereBridge
import CoordinateWedge

namespace LadderTargetBridge
open D5.S3.Geometry
open Gluing.ReducedMappingCone
open FiniteConeUnionWedge CompactWedgeFiniteFactor
open scoped BigOperators

noncomputable section

private def origin (k : ℕ) : coordinateWedge k := ⟨0, Or.inl rfl⟩

private def embedSphere {k : ℕ} (i : Fin k) (x : shiftedSphere) : coordinateWedge k :=
  ⟨fun ij => if ij.1 = i then x.val ij.2 else 0,
    Or.inr ⟨i, by simpa using x.property, fun j h a => by simp [h]⟩⟩

private theorem embedSphere_origin {k : ℕ} (i : Fin k) :
    embedSphere i sphereOrigin = origin k := by
  apply Subtype.ext
  funext ij
  simp [embedSphere, sphereOrigin, origin]

private theorem embedSphere_continuous {k : ℕ} (i : Fin k) :
    Continuous (embedSphere i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ij
  by_cases h : ij.1 = i
  · simp [h]
    change Continuous (fun a : {x : Fin 4 → ℝ // ∑ j, (x j - (if j = 0 then 1 else 0)) ^ 2 = 1} => a.val ij.2)
    exact (continuous_apply ij.2).comp continuous_subtype_val
  · simpa [h] using (continuous_const : Continuous (fun _ : shiftedSphere => (0 : ℝ)))

private theorem embedSphere_injective {k : ℕ} (i : Fin k) :
    Function.Injective (embedSphere i) := by
  intro x y h
  apply Subtype.ext
  funext j
  simpa [embedSphere] using congrArg (fun z : coordinateWedge k => z.val (i,j)) h

private theorem embedSphere_intersection {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    {x y : shiftedSphere} (h : embedSphere i x = embedSphere j y) :
    x = sphereOrigin ∧ y = sphereOrigin := by
  constructor
  · apply Subtype.ext
    funext a
    simpa [embedSphere, hij, sphereOrigin] using congrArg (fun z : coordinateWedge k => z.val (i,a)) h
  · apply Subtype.ext
    funext a
    simpa [embedSphere, Ne.symm hij, sphereOrigin] using congrArg (fun z : coordinateWedge k => z.val (j,a)) h.symm

private theorem embedSphere_eq_origin {k : ℕ} (i : Fin k) (x : shiftedSphere) :
    embedSphere i x = origin k ↔ x = sphereOrigin := by
  rw [← embedSphere_origin i]
  exact (embedSphere_injective i).eq_iff

private abbrev factor {k : ℕ} (j : Fin 0 ⊕ Fin k) : Type :=
  Sum.elim (fun _ => CubeSphereWedge.Sphere) (fun _ => CubeSphereThree) j

private instance {k : ℕ} (j : Fin 0 ⊕ Fin k) : TopologicalSpace (factor j) := by
  cases j <;> dsimp [factor] <;> infer_instance

private abbrev marks {k : ℕ} (j : Fin 0 ⊕ Fin k) : factor j :=
  Sum.rec (motive := fun j => factor j) (fun _ => CubeSphereWedge.sphereBase)
    (fun _ => cubeSphereThreeBase) j

private def rawWedge (k : ℕ) : Unit ⊕ (Σ j : Fin 0 ⊕ Fin k, factor j) → coordinateWedge k
  | Sum.inl _ => origin k
  | Sum.inr ⟨Sum.inl i, _⟩ => Fin.elim0 i
  | Sum.inr ⟨Sum.inr i, x⟩ => embedSphere i (basedSphereHomeo.val x)

private theorem rawWedge_continuous (k : ℕ) : Continuous (rawWedge k) := by
  rw [continuous_sum_dom]
  refine ⟨continuous_const, continuous_sigma fun j => ?_⟩
  cases j with
  | inl i => exact Fin.elim0 i
  | inr i => exact (embedSphere_continuous i).comp basedSphereHomeo.val.continuous

private theorem rawWedge_base (k : ℕ) (x : Unit ⊕ (Σ j : Fin 0 ⊕ Fin k, factor j))
    (h : x ∈ basePoints (@marks k)) : rawWedge k x = origin k := by
  rcases h with rfl | ⟨j,rfl⟩
  · rfl
  · cases j with
    | inl i => exact Fin.elim0 i
    | inr i => change embedSphere i (basedSphereHomeo.val cubeSphereThreeBase) = _
               rw [basedSphereHomeo.property, embedSphere_origin]

private theorem rawWedge_eq_iff (k : ℕ) (x y : Unit ⊕ (Σ j : Fin 0 ⊕ Fin k, factor j)) :
    rawWedge k x = rawWedge k y ↔ (subsetSetoid (basePoints (@marks k))).r x y := by
  constructor
  · intro h
    rcases x with u | ⟨i,x⟩ <;> rcases y with v | ⟨j,y⟩
    · cases u; cases v; exact Or.inl rfl
    · cases u
      cases j with
      | inl j => exact Fin.elim0 j
      | inr j =>
        right
        refine ⟨Or.inl rfl, Or.inr ⟨Sum.inr j, ?_⟩⟩
        have he := basedSphereHomeo.val.injective
          ((embedSphere_eq_origin j _).mp h.symm |>.trans basedSphereHomeo.property.symm)
        subst y
        rfl
    · cases v
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i =>
        right
        refine ⟨Or.inr ⟨Sum.inr i, ?_⟩, Or.inl rfl⟩
        have he := basedSphereHomeo.val.injective
          ((embedSphere_eq_origin i _).mp h |>.trans basedSphereHomeo.property.symm)
        subst x
        rfl
    · cases i with
      | inl i => exact Fin.elim0 i
      | inr i =>
        cases j with
        | inl j => exact Fin.elim0 j
        | inr j =>
          by_cases he : i = j
          · subst j
            have he := basedSphereHomeo.val.injective ((embedSphere_injective i) h)
            subst y
            exact Or.inl rfl
          · have hxhy := embedSphere_intersection he h
            have hx := basedSphereHomeo.val.injective (hxhy.1.trans basedSphereHomeo.property.symm)
            have hy := basedSphereHomeo.val.injective (hxhy.2.trans basedSphereHomeo.property.symm)
            subst x; subst y
            exact Or.inr ⟨Or.inr ⟨Sum.inr i,rfl⟩, Or.inr ⟨Sum.inr j,rfl⟩⟩
  · rintro (rfl | ⟨hx,hy⟩)
    · rfl
    · rw [rawWedge_base k _ hx, rawWedge_base k _ hy]

private theorem rawWedge_surjective (k : ℕ) : Function.Surjective (rawWedge k) := by
  intro z
  rcases z.property with hz | ⟨i, hi, hj⟩
  · exact ⟨Sum.inl (), Subtype.ext hz.symm⟩
  · let s : shiftedSphere := ⟨fun a => z.val (i,a), hi⟩
    refine ⟨Sum.inr ⟨Sum.inr i, basedSphereHomeo.val.symm s⟩, ?_⟩
    change embedSphere i (basedSphereHomeo.val (basedSphereHomeo.val.symm s)) = z
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    funext ij
    by_cases he : ij.1 = i
    · have eq : ij = (i, ij.2) := Prod.ext he rfl
      rw [eq]
      simp [embedSphere, s]
    · simpa [embedSphere, he] using (hj ij.1 he ij.2).symm

def wedgeHomeomorphism (k : ℕ) : MixedSphereWedge (Fin k) (Fin 0) ≃ₜ coordinateWedge k := by
  let f : FamilyWedge (@marks k) → coordinateWedge k :=
    Quotient.lift (rawWedge k) (fun x y h => (rawWedge_eq_iff k x y).mpr h)
  have hf : Continuous f := (rawWedge_continuous k).quotient_lift _
  have hb : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y fun a b h => ?_
      exact Quotient.sound ((rawWedge_eq_iff k a b).mp h)
    · intro z
      obtain ⟨x, hx⟩ := rawWedge_surjective k z
      exact ⟨Quotient.mk _ x,hx⟩
  have hfactor (j : Fin 0 ⊕ Fin k) : CompactSpace (factor j) := by
    cases j with
    | inl i => exact Fin.elim0 i
    | inr _ => exact inferInstanceAs (CompactSpace CubeSphereThree)
  letI (j : Fin 0 ⊕ Fin k) : CompactSpace (factor j) := hfactor j
  letI : CompactSpace (FamilyWedge (@marks k)) := inferInstanceAs
    (CompactSpace (Collapse (basePoints (@marks k))))
  letI : T2Space (coordinateWedge k) := inferInstanceAs
    (T2Space {x : Fin k × Fin 4 → ℝ // x = 0 ∨
      ∃ i : Fin k, Finset.sum Finset.univ (fun j : Fin 4 =>
        (x (i,j) - (if j = 0 then 1 else 0))^2) = 1 ∧
        ∀ j : Fin k, j ≠ i → ∀ a : Fin 4, x (j,a) = 0})
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf

end

end LadderTargetBridge
