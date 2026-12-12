import Mathlib

def wishpool_target_prop : Prop :=
  open scoped ContinuousMap in
  by
    classical
    exact
      ∀ (n : ℕ) (twisted : Bool), 5 ≤ n →
        (n + (if twisted = true then 1 else 0)) % 2 = 1 →
        let Vertex := Fin n × Bool
        let rail : Vertex → Vertex → Prop := fun u v =>
          v.1.val = (u.1.val + 1) % n ∧
            v.2 = (if u.1.val + 1 = n ∧ twisted = true then !u.2 else u.2)
        let graph : SimpleGraph Vertex :=
          { Adj := fun u v =>
              u ≠ v ∧ ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ rail u v ∨ rail v u)
            symm := ⟨by
              intro u v h
              refine ⟨Ne.symm h.1, ?_⟩
              rcases h.2 with ⟨hcol, hrow⟩ | hrail | hrail
              · exact Or.inl ⟨hcol.symm, Ne.symm hrow⟩
              · exact Or.inr (Or.inr hrail)
              · exact Or.inr (Or.inl hrail)⟩
            loopless := ⟨by
              intro u h
              exact h.1 rfl⟩ }
        let k := 2 * n - 4
        let connected : Finset Vertex → Prop := fun s =>
          (graph.induce {v | v ∈ s}).Preconnected
        let subsets := (Finset.univ : Finset Vertex).powerset
        let c := (subsets.filter fun s => s.card = k ∧ connected s).card
        let b := (subsets.filter fun s =>
          s.card = k + 1 ∧ 3 ≤ s.card ∧ connected s ∧
            ∀ v ∈ s, connected (s.erase v)).card
        let beta : ℤ := (Nat.choose (2 * n - 1) (k - 1) : ℤ) - (c : ℤ) + (b : ℤ)
        let realization : Type :=
          {x : Vertex → ℝ // (∀ v, 0 ≤ x v) ∧ Finset.sum Finset.univ x = 1 ∧
            ∃ d : Finset Vertex, d.card = 4 ∧ ¬ connected (Finset.univ \ d) ∧
              ∀ v, v ∉ d → x v = 0}
        ∃ copies : ℕ,
          let wedge : Type :=
            {x : Fin copies × Fin 4 → ℝ // x = 0 ∨
              ∃ i : Fin copies,
                Finset.sum Finset.univ (fun j : Fin 4 =>
                  (x (i, j) - (if j = 0 then 1 else 0)) ^ 2) = 1 ∧
                ∀ j : Fin copies, j ≠ i → ∀ a : Fin 4, x (j, a) = 0}
          (copies : ℤ) = beta ∧ Nonempty (realization ≃ₕ wedge)
