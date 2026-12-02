import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1

-- Credit: @realTaki
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Grow a simple path one vertex at a time. On a path of length m < 2k, the last
k+1 vertices cannot be successors of the endpoint, since a back edge there closes
a cycle of length at most k+1. The older prefix has fewer than k vertices. -/
theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ k _ _ deg hk girth
  classical
  have grow (n : ℕ) (hn : n ≤ 2*k) : ∃ f : ℕ → V,
      (∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) ∧
      (∀ i, i < n → G.Adj (f i) (f (i+1))) := by
    induction n with
    | zero =>
      exact ⟨fun _ => Classical.choice ‹Nonempty V›, by omega, by omega⟩
    | succ m ih =>
      obtain ⟨f, inj, step⟩ := ih (by omega)
      let early := (Finset.range (m-k)).image f
      have small : early.card < k := by
        dsimp [early]
        have h := Finset.card_image_le (s:=Finset.range (m-k)) (f:=f)
        rw [Finset.card_range] at h
        omega
      let nbr := Finset.univ.filter (G.Adj (f m))
      have many : k ≤ nbr.card := deg (f m)
      obtain ⟨w, hNbr, hLate⟩ : ∃ w ∈ nbr, w ∉ early := by
        by_contra! h
        have := Finset.card_le_card (show nbr ⊆ early from fun v hv => h v hv)
        omega
      have arc := (Finset.mem_filter.mp hNbr).2
      have fresh (j : ℕ) (hj : j ≤ m) : f j ≠ w := by
        intro same
        by_cases he : j < m-k
        · exact hLate (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr he, same⟩)
        · apply girth
          refine ⟨m-j, by omega, fun i => f (j+i), ?_, ?_, ?_⟩
          · intro a b ha hb eq
            have := inj (j+a) (j+b) (by omega) (by omega) eq
            omega
          · intro i hi
            exact step (j+i) (by omega)
          · simpa [show j+(m-j)=m by omega, same] using arc
      let g := fun i => if i ≤ m then f i else w
      refine ⟨g, ?_, ?_⟩
      · intro i j hi hj eq
        change (if i ≤ m then f i else w) = (if j ≤ m then f j else w) at eq
        split at eq <;> split at eq
        · exact inj _ _ ‹_› ‹_› eq
        · exact False.elim (fresh _ ‹_› eq)
        · exact False.elim (fresh _ ‹_› eq.symm)
        · omega
      · intro i hi
        by_cases e : i < m
        · simpa [g,show i ≤ m by omega,show i+1 ≤ m by omega] using step i e
        · have h : i = m := by omega
          subst i
          simpa [g] using arc
  obtain ⟨f, inj, step⟩ := grow (2*k) le_rfl
  refine ⟨fun i => f i, ?_, ?_⟩
  · intro i j eq
    exact Fin.ext (inj i j (by omega) (by omega) eq)
  · intro i
    exact step i i.isLt
