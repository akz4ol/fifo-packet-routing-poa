import Traffic.Model

/-!
# A lower bound on the makespan of every state

`card_le_of_cut`: a cut over time. If all packets are home by time `T`, and `x 0 + … + x (m-1)`
equals `T + 1`, the number of packets is at most `∑ i, ∑ u < x i, #{edges of layer i with τ ≤ u}`.
-/

namespace Traffic
variable {G : ℕ → Layer} {n m : ℕ}

theorem dep_injOn {E : Type} [DecidableEq E] {t : Fin n → ℕ} {c : Fin n → E} {p q : Fin n}
    (hc : c p = c q) (h : dep t c p = dep t c q) : p = q := by
  rcases ahead_tri (t := t) p q with h1 | h1 | h1
  · exact h1
  · exact absurd (dep_lt_of_ahead hc h1) (by omega)
  · exact absurd (dep_lt_of_ahead hc.symm h1) (by omega)

theorem card_layer_le (S : State G n) (i a x : ℕ) :
    (Finset.univ.filter fun p => a ≤ arr G S i p ∧ arr G S (i + 1) p < a + x).card
      ≤ ∑ u ∈ Finset.range x, (G i).count u := by
  classical
  have h1 : ∑ u ∈ Finset.range x, (G i).count u =
      ((Finset.range x).sigma fun u => Finset.univ.filter fun e => (G i).τ e ≤ u).card := by
    rw [Finset.card_sigma]; rfl
  rw [h1]
  refine Finset.card_le_card_of_injOn
    (fun p => (⟨arr G S (i + 1) p - a, S p i⟩ : (_ : ℕ) × Fin (G i).width)) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have h2 := dep_ge (t := arr G S i) (c := fun q => S q i) p
    have h3 : arr G S (i + 1) p = dep (arr G S i) (fun q => S q i) p + (G i).τ (S p i) := rfl
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    omega
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
    have h2 := dep_ge (t := arr G S i) (c := fun q => S q i) p
    have h2' := dep_ge (t := arr G S i) (c := fun q => S q i) q
    have h3 : arr G S (i + 1) p = dep (arr G S i) (fun q => S q i) p + (G i).τ (S p i) := rfl
    have h4 : arr G S (i + 1) q = dep (arr G S i) (fun q => S q i) q + (G i).τ (S q i) := rfl
    refine dep_injOn (t := arr G S i) (c := fun q => S q i) hpq.2 ?_
    rw [hpq.2] at h3
    omega

theorem card_le_of_cut (S : State G n) {T : ℕ} (hT : ∀ p, arr G S m p ≤ T) (x : ℕ → ℕ)
    (hx : ∑ i ∈ Finset.range m, x i = T + 1) :
    n ≤ ∑ i ∈ Finset.range m, ∑ u ∈ Finset.range (x i), (G i).count u := by
  classical
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ (Finset.range m).biUnion fun i =>
      Finset.univ.filter fun p => ∑ j ∈ Finset.range i, x j ≤ arr G S i p ∧
        arr G S (i + 1) p < ∑ j ∈ Finset.range i, x j + x i := by
    intro p _
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    have : ∀ i ≤ m, ∑ j ∈ Finset.range i, x j ≤ arr G S i p := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        rw [Finset.sum_range_succ]
        exact hcon i (by omega) (ih (by omega))
    have h1 := this m le_rfl
    have h2 := hT p
    omega
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ _ := Finset.card_le_card hcov
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun i _ => card_layer_le S i _ _

/-- A balanced cut: the thresholds can be chosen so that one number `k` separates the edge counts
just below and at the threshold in every layer. -/
theorem exists_balanced (N : ℕ → ℕ → ℕ) (hN : ∀ i, Monotone (N i)) (hm : 0 < m) (t : ℕ) :
    ∃ (x : ℕ → ℕ) (k : ℕ), ∑ i ∈ Finset.range m, x i = t ∧ (∀ i < m, k ≤ N i (x i)) ∧
      ∀ i < m, ∀ u < x i, N i u ≤ k := by
  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.2 hm⟩
  suffices h : ∃ x : ℕ → ℕ, ∑ i ∈ Finset.range m, x i = t ∧
      ∀ i < m, ∀ j < m, ∀ u < x i, N i u ≤ N j (x j) by
    obtain ⟨x, h1, h2⟩ := h
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range m) (fun j => N j (x j)) hne
    exact ⟨x, N j (x j), h1, fun i hi => hmin i (Finset.mem_range.2 hi),
      fun i hi u hu => h2 i hi j (Finset.mem_range.1 hj) u hu⟩
  induction t with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨x, h1, h2⟩ := ih
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range m) (fun j => N j (x j)) hne
    refine ⟨Function.update x j (x j + 1), ?_, ?_⟩
    · rw [Finset.sum_update_of_mem hj, ← h1, ← Finset.sum_sdiff (Finset.singleton_subset_iff.2 hj),
        Finset.sum_singleton]
      omega
    · intro i hi l hl u hu
      have hl' := hmin l (Finset.mem_range.2 hl)
      have hle : N j (x j) ≤ N l (Function.update x j (x j + 1) l) := by
        by_cases hlj : l = j
        · subst hlj; rw [Function.update_self]; exact hN _ (by omega)
        · rw [Function.update_of_ne hlj]; exact hl'
      refine le_trans ?_ hle
      by_cases hij : i = j
      · subst hij; rw [Function.update_self] at hu; exact hN _ (by omega)
      · rw [Function.update_of_ne hij] at hu; exact h2 i hi j (Finset.mem_range.1 hj) u hu

end Traffic
