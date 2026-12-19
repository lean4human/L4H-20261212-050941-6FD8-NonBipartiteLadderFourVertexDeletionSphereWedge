import Mathlib
import D5.S3.Geometry.FiniteConeUnionWedge

namespace LadderTargetBridge
open Set Topology D5.S3.Geometry.FiniteConeUnionWedge

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (B : Set X)

noncomputable def rawCollapse (x : X) : OnePoint (Bᶜ : Set X) := by
  classical
  exact if h : x ∈ B then OnePoint.infty else OnePoint.some ⟨x, h⟩

omit [CompactSpace X] in
theorem rawCollapse_continuous (hB : IsClosed B) : Continuous (rawCollapse B) := by
  classical
  rw [continuous_def]
  intro s hs
  by_cases h : OnePoint.infty ∈ s
  · have hK := (OnePoint.isOpen_iff_of_mem h).mp hs
    let K : Set (Bᶜ : Set X) := ((↑) ⁻¹' s)ᶜ
    have hclosed : IsClosed (Subtype.val '' K : Set X) :=
      (hK.2.image continuous_subtype_val).isClosed
    have heq : rawCollapse B ⁻¹' s = (Subtype.val '' K : Set X)ᶜ := by
      ext x
      by_cases hx : x ∈ B
      · simp [rawCollapse, hx, h, K]
      · simp [rawCollapse, hx, K, Set.mem_image]
    rw [heq]
    exact hclosed.isOpen_compl
  · have ho := (OnePoint.isOpen_iff_of_notMem h).mp hs
    have hEmb : IsOpenEmbedding (Subtype.val : (Bᶜ : Set X) → X) :=
      hB.isOpen_compl.isOpenEmbedding_subtypeVal
    have heq : rawCollapse B ⁻¹' s = Subtype.val '' (((↑) : (Bᶜ : Set X) → OnePoint (Bᶜ : Set X)) ⁻¹' s) := by
      ext x
      by_cases hx : x ∈ B <;> simp [rawCollapse, hx, h, Set.mem_image]
    rw [heq]
    exact hEmb.isOpenMap _ ho

noncomputable def collapseToOnePoint (hB : IsClosed B) (hne : B.Nonempty) :
    Collapse B ≃ₜ OnePoint (Bᶜ : Set X) := by
  classical
  let : LocallyCompactSpace (Bᶜ : Set X) := hB.isOpen_compl.locallyCompactSpace
  let f : Collapse B → OnePoint (Bᶜ : Set X) :=
    Quotient.lift (rawCollapse B) (by
      intro x y he
      rcases he with rfl | ⟨hx, hy⟩
      · rfl
      · simp [rawCollapse, hx, hy])
  have hf : Continuous f := (rawCollapse_continuous B hB).quotient_lift _
  have hbij : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro u v h
      change rawCollapse B u = rawCollapse B v at h
      apply Quotient.sound
      by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
      · exact Or.inr ⟨hu,hv⟩
      · simp [rawCollapse, hu, hv] at h
      · simp [rawCollapse, hu, hv] at h
      · simp [rawCollapse, hu, hv] at h
        exact Or.inl h
    · intro y
      induction y using OnePoint.rec with
      | infty =>
        obtain ⟨x,hx⟩ := hne
        exact ⟨Quotient.mk _ x, by change rawCollapse B x = _; simp [rawCollapse,hx]⟩
      | coe x => exact ⟨Quotient.mk _ x.1, by
          change rawCollapse B x.1 = _
          simp [rawCollapse, show x.val ∉ B from x.property]⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf

end
end LadderTargetBridge
