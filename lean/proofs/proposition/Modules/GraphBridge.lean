import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix

namespace LadderTargetBridge
open BipartiteLadder
open BipartiteLadder.FourDeletionCokernel

def rail (n : ℕ) (twisted : Bool) (u v : Vertex n) : Prop :=
  v.1.val = (u.1.val + 1) % n ∧
    v.2 = (if u.1.val + 1 = n ∧ twisted = true then !u.2 else u.2)

def graph (n : ℕ) (twisted : Bool) : SimpleGraph (Vertex n) where
  Adj u v := u ≠ v ∧ ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ rail n twisted u v ∨ rail n twisted v u)
  symm := ⟨by
    intro u v h
    refine ⟨Ne.symm h.1, ?_⟩
    rcases h.2 with ⟨hcol, hrow⟩ | hrail | hrail
    · exact Or.inl ⟨hcol.symm, Ne.symm hrow⟩
    · exact Or.inr (Or.inr hrail)
    · exact Or.inr (Or.inl hrail)⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

theorem rail_rowGraph {n : ℕ} [NeZero n] (twisted : Bool) (hn : 2 ≤ n) :
    graph n twisted = rowGraph n twisted hn := by
  ext u v
  have next_iff (x y : Fin n) : y = next x ↔ y.val = (x.val + 1) % n := by
    rw [Fin.ext_iff]
    simp [next, Fin.val_add]
  have bool_iff (x y : Bool) : y = !x ↔ x ≠ y := by cases x <;> cases y <;> decide
  change _ ↔ (v.1 = u.1 ∧ v.2 = !u.2) ∨ _ ∨ _
  constructor
  · intro h
    rcases h.2 with ⟨hc, hr⟩ | h | h
    · exact Or.inl ⟨hc.symm, (bool_iff _ _).mpr hr⟩
    · exact Or.inr (Or.inl ⟨(next_iff _ _).mpr h.1, h.2⟩)
    · exact Or.inr (Or.inr ⟨(next_iff _ _).mpr h.1, h.2⟩)
  · intro h
    have hne : u ≠ v := (rowGraph n twisted hn).ne_of_adj h
    refine ⟨hne, ?_⟩
    rcases h with ⟨hc,hr⟩ | h | h
    · exact Or.inl ⟨hc.symm, (bool_iff _ _).mp hr⟩
    · exact Or.inr (Or.inl ⟨(next_iff _ _).mp h.1, h.2⟩)
    · exact Or.inr (Or.inr ⟨(next_iff _ _).mp h.1, h.2⟩)

theorem not_allowed {n : ℕ} (twisted : Bool)
    (h : (n + (if twisted = true then 1 else 0)) % 2 = 1) : ¬ Allowed n twisted := by
  cases twisted <;> simp [Allowed] at * <;> omega

end LadderTargetBridge

namespace LadderTargetBridge
open BipartiteLadder
open BipartiteLadder.FourDeletionCokernel

theorem connected_iff_preconnected {V : Type*} (G : SimpleGraph V) (s : Finset V)
    (h : s.Nonempty) : (G.induce (s : Set V)).Connected ↔
      (G.induce (s : Set V)).Preconnected := by
  rw [SimpleGraph.connected_iff]
  exact and_iff_left ⟨⟨h.choose, h.choose_spec⟩⟩

noncomputable def frozenBeta (n : ℕ) (twisted : Bool) : ℤ := by
  classical
  exact
    let G := graph n twisted
    let k := 2*n-4
    let connected : Finset (Vertex n) → Prop := fun s => (G.induce (s : Set (Vertex n))).Preconnected
    let subsets := (Finset.univ : Finset (Vertex n)).powerset
    let c := (subsets.filter fun s => s.card = k ∧ connected s).card
    let b := (subsets.filter fun s => s.card = k+1 ∧ 3 ≤ s.card ∧ connected s ∧
      ∀ v ∈ s, connected (s.erase v)).card
    (Nat.choose (2*n-1) (k-1) : ℤ) - c + b

theorem frozenBeta_eq {n : ℕ} [NeZero n] (twisted : Bool) (hn : 5 ≤ n) :
    frozenBeta n twisted = paperBeta (rowGraph n twisted (by omega)) (2*n-4) := by
  classical
  unfold frozenBeta paperBeta
  rw [← rail_rowGraph twisted (by omega : 2 ≤ n)]
  have hc : connectedVertexSetCount (graph n twisted) (2*n-4) =
      ((Finset.univ : Finset (Vertex n)).powerset.filter
        (fun (s : Finset (Vertex n)) => s.card = 2*n-4 ∧ ((graph n twisted).induce (s : Set (Vertex n))).Preconnected)).card := by
    unfold connectedVertexSetCount
    apply Nat.subtype_card
    intro s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hs,hp⟩
      exact ⟨hs, (connected_iff_preconnected _ _ (Finset.card_pos.mp (by omega))).mpr hp⟩
    · rintro ⟨hs,hc⟩
      exact ⟨hs, hc.preconnected⟩
  have hb : twoConnectedVertexSetCount (graph n twisted) (2*n-4+1) =
      ((Finset.univ : Finset (Vertex n)).powerset.filter
        (fun (s : Finset (Vertex n)) => s.card = 2*n-4+1 ∧ 3 ≤ s.card ∧
          ((graph n twisted).induce (s : Set (Vertex n))).Preconnected ∧
          ∀ v ∈ s, ((graph n twisted).induce ((s.erase v) : Set (Vertex n))).Preconnected)).card := by
    unfold twoConnectedVertexSetCount
    apply Nat.subtype_card
    intro s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hs, hb, hpre, herase⟩
      refine ⟨hs, hb, (connected_iff_preconnected _ _ (Finset.card_pos.mp (by omega))).mpr hpre, ?_⟩
      intro v hv
      have he : 0 < (s.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
      exact (connected_iff_preconnected _ _ (Finset.card_pos.mp he)).mpr (herase v hv)
    · rintro ⟨hs, hb, hcon, herase⟩
      exact ⟨hs, hb, hcon.preconnected, fun v hv => (herase v hv).preconnected⟩
  rw [hc, hb]
  simp [Vertex, Nat.mul_comm]

end LadderTargetBridge

namespace LadderTargetBridge
open BipartiteLadder
open D5.S3.Geometry.FiniteConeCollapse

def targetRealization (G : SimpleGraph (Vertex n)) : Set (Vertex n → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ Finset.sum Finset.univ x = 1 ∧
    ∃ d : Finset (Vertex n), d.card = 4 ∧
      ¬ (G.induce ((Finset.univ \ d : Finset (Vertex n)) : Set (Vertex n))).Preconnected ∧
      ∀ v, v ∉ d → x v = 0}

theorem survivor_connected_iff {n : ℕ} [NeZero n] (twisted : Bool) (hn : 5 ≤ n)
    (d : Finset (Vertex n)) (hd : d.card = 4) :
    (rowSurvivorGraph twisted (by omega) d).Connected ↔
      ((graph n twisted).induce ((Finset.univ \ d : Finset (Vertex n)) : Set (Vertex n))).Preconnected := by
  classical
  rw [rail_rowGraph twisted (by omega : 2 ≤ n)]
  have eq : ((Finset.univ \ d : Finset (Vertex n)) : Set (Vertex n)) = {v | v ∉ d} := by
    ext v
    simp
  have hne : (Finset.univ \ d : Finset (Vertex n)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ d), Finset.card_univ, hd]
    simp [Vertex]
    omega
  change ((rowGraph n twisted (by omega)).induce {v | v ∉ d}).Connected ↔ _
  have h := connected_iff_preconnected (rowGraph n twisted (by omega)) (Finset.univ \ d) hne
  exact (Iff.of_eq (congrArg (fun p : Set (Vertex n) => ((rowGraph n twisted (by omega)).induce p).Connected) eq).symm).trans h

theorem realization_eq {n : ℕ} [NeZero n] (twisted : Bool) (hn : 5 ≤ n) :
    realization (fourDeletionCutComplex twisted hn) = targetRealization (graph n twisted) := by
  classical
  ext x
  rw [realization_mem_iff]
  constructor
  · rintro ⟨s, ⟨_, d, hd, hdis, hsub⟩, hx, hsum, hz⟩
    exact ⟨hx, hsum, d, hd, mt (survivor_connected_iff twisted hn d hd).mpr hdis,
      fun v hv => hz v (fun h => hv (hsub h))⟩
  · rintro ⟨hx, hsum, d, hd, hdis, hz⟩
    refine ⟨d, ⟨Finset.card_pos.mp (by omega), d, hd, ?_, le_rfl⟩, hx, hsum, hz⟩
    exact mt (survivor_connected_iff twisted hn d hd).mp hdis

end LadderTargetBridge
