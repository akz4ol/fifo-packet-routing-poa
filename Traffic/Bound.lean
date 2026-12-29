import Traffic.Greedy
import Traffic.Opt

/-!
# The general upper bound

`ufr_bound` compares an arbitrary equilibrium with an arbitrary state. It is parametrised by weight
functions; `Traffic.Main` plugs in weights for two layers, three layers, and any number.
-/

namespace Traffic
variable {G : ℕ → Layer} {n m : ℕ}

/-- All layers in a row: the slots in which packets reach `v_i` in the slot process. -/
def chain (N : ℕ → ℕ → ℕ) (lo : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0 => fun p => (0, p)
  | i + 1 => slots (N i) (lo i) fun p => (chain N lo i p).1

theorem chain_valid {k : ℕ} {N : ℕ → ℕ → ℕ} {lo : ℕ → ℕ} (h : ∀ i < m, IsCap k (N i) (lo i)) :
    ∀ i ≤ m, Valid k (chain N lo i) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨rfl, fun p => Or.inl rfl⟩
  | succ i ih => exact fun hi => slots_valid (h i (by omega)) (ih (by omega))

theorem Valid.mono {k : ℕ} {x : ℕ → ℕ × ℕ} (h : Valid k x) : Monotone fun p => (x p).1 := by
  refine monotone_nat_of_le_succ fun p => ?_
  rcases h.step p with h | ⟨h, _⟩ <;> simp [h]

theorem Valid.snd_eq {k : ℕ} {x : ℕ → ℕ × ℕ} (h : Valid k x) (p : ℕ) :
    (x p).2 = ((Finset.range p).filter fun q => (x q).1 = (x p).1).card := by
  induction p with
  | zero => simp [h.zero]
  | succ p ih =>
    rcases h.step p with h1 | ⟨h1, _⟩
    · rw [h1, Finset.range_add_one, Finset.filter_insert]
      simp [ih]
    · rw [h1]
      symm
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]
      intro q hq
      have := h.mono (show q ≤ p by omega)
      simp only at this
      omega

/-- The slot process is at least as slow as any equilibrium, on any network with at least as many
short edges. -/
theorem arr_le_chain {S : State G n} (h : IsUFR G m S) {k : ℕ} {N : ℕ → ℕ → ℕ} {lo : ℕ → ℕ}
    (hcap : ∀ i < m, IsCap k (N i) (lo i)) (hN : ∀ i < m, ∀ u, N i u ≤ (G i).count u) :
    ∀ i ≤ m, ∀ p : Fin n, arr G S i p ≤ (chain N lo i p).1 := by
  intro i
  induction i with
  | zero => intro _ p; simp [arr]
  | succ i ih =>
    intro hi p
    have ih' := ih (by omega)
    have hv := chain_valid hcap (i + 1) hi
    induction p using WellFoundedLT.induction with
    | ind p ihp =>
    refine h.arr_le (by omega) p _ (fun q hq => (ihp q hq).trans (hv.mono (le_of_lt hq))) ?_
    have h1 := (slots_bounds (hcap i (by omega)) (chain_valid hcap i (by omega)) p).2
    change (chain N lo (i + 1) p).2 < N i ((chain N lo (i + 1) p).1 - (chain N lo i p).1) at h1
    refine lt_of_le_of_lt ?_ (h1.trans_le ((hN i (by omega) _).trans
      ((G i).count_mono (Nat.sub_le_sub_left (ih' p) _))))
    rw [hv.snd_eq]
    refine Finset.card_le_card_of_injOn (fun q : Fin n => (q : ℕ)) ?_ (by
      intro a _ b _ hab; exact Fin.ext hab)
    intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_range] at hq ⊢
    refine ⟨hq.1, le_antisymm (hv.mono (le_of_lt hq.1)) ?_⟩
    rw [← hq.2]
    exact ihp q hq.1

theorem acc_le {k : ℕ} {x : ℕ → ℕ × ℕ} (h : Valid k x) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ z, 1 ≤ z → z ≤ k → g z ≤ B) (p : ℕ) :
    acc g x p ≤ B * ((x p).1 - (x 0).1) := by
  induction p with
  | zero => simp [acc]
  | succ p ih =>
    rcases h.step p with h1 | ⟨h1, h2⟩
    · simpa [acc, h1] using ih
    · have := hg _ (by omega) h2
      simp only [acc, h1]
      simp only [Nat.add_eq_left, one_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
      linarith

/-- Summing `exists_shift` over the layers. -/
theorem telescope {k : ℕ} {N : ℕ → ℕ → ℕ} {lo : ℕ → ℕ} (hcap : ∀ i < m, IsCap k (N i) (lo i))
    {σ : ℕ → ℕ → ℝ} (hw : ∀ i < m, Weights k (σ i) (σ (i + 1))) (p : ℕ) :
    ∀ i ≤ m, ∃ q : ℕ → ℕ,
      ∑ j ∈ Finset.range i, ((∑ u ∈ Finset.range (q j), N j u : ℕ) : ℝ)
        + k * ((chain N lo i p).1 : ℝ) + (chain N lo i p).2
      ≤ acc (fun y => y * σ i y) (chain N lo i) p + p + ∑ j ∈ Finset.range i, (k : ℝ) * q j := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : ∀ p, acc (fun y => (y : ℝ) * σ 0 y) (fun p => ((0 : ℕ), p)) p = 0 := by
      intro p
      induction p with
      | zero => rfl
      | succ p ih => simp [acc, ih]
    exact ⟨fun _ => 0, by simp [h0, chain]⟩
  | succ i ih =>
    intro hi
    obtain ⟨q, hq⟩ := ih (by omega)
    obtain ⟨q', hq'⟩ := exists_shift (hcap i (by omega)) (hw i (by omega))
      (chain_valid hcap i (by omega)) p
    refine ⟨Function.update q i q', ?_⟩
    have hne : ∀ j ∈ Finset.range i, Function.update q i q' j = q j := fun j hj =>
      Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.1 hj)) _ _
    have e1 : ∑ j ∈ Finset.range i,
          ((∑ u ∈ Finset.range (Function.update q i q' j), N j u : ℕ) : ℝ)
        = ∑ j ∈ Finset.range i, ((∑ u ∈ Finset.range (q j), N j u : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun j hj => by rw [hne j hj]
    have e2 : ∑ j ∈ Finset.range i, (k : ℝ) * (Function.update q i q' j : ℕ)
        = ∑ j ∈ Finset.range i, (k : ℝ) * q j :=
      Finset.sum_congr rfl fun j hj => by rw [hne j hj]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Function.update_self, e1, e2]
    change _ + _ + (k : ℝ) * ((slots (N i) (lo i) (fun p => (chain N lo i p).1) p).1 : ℝ)
      + ((slots (N i) (lo i) (fun p => (chain N lo i p).1) p).2 : ℝ)
      ≤ acc _ (slots (N i) (lo i) (fun p => (chain N lo i p).1)) p + _ + _
    linarith

/-- The balanced threshold is the best one: discrete convexity. -/
theorem threshold_le {k x : ℕ} {N : ℕ → ℕ} (hN : Monotone N) (hk : ∀ u, N u ≤ k) (hx : k ≤ N x)
    (q : ℕ) : ∑ u ∈ Finset.range x, N u + k * q ≤ ∑ u ∈ Finset.range q, N u + k * x := by
  rcases le_total x q with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : ∑ u ∈ Finset.Ico x q, N u = ∑ u ∈ Finset.Ico x q, k :=
      Finset.sum_congr rfl fun u hu =>
        le_antisymm (hk u) (hx.trans (hN (Finset.mem_Ico.1 hu).1))
    rw [this, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]; apply le_of_eq; ring
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : ∑ u ∈ Finset.Ico q x, N u ≤ ∑ u ∈ Finset.Ico q x, k :=
      Finset.sum_le_sum fun u _ => hk u
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at this
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left] at this
    nlinarith

theorem ufr_bound (hm : 0 < m) (hn : 0 < n) {S S' : State G n} (h : IsUFR G m S) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ (σ : ℕ → ℕ → ℝ) (B : ℝ),
      (∀ i < m, Weights k (σ i) (σ (i + 1))) → 0 ≤ B → B ≤ k →
      (∀ z : ℕ, 1 ≤ z → z ≤ k → z * σ m z ≤ B) →
      (k - B) * makespan G m S + B * m + 1 ≤ k * (makespan G m S' + 1) := by
  set T := makespan G m S' with hT
  have hT' : ∀ p, arr G S' m p ≤ T := fun p => Finset.le_sup (f := arr G S' m) (Finset.mem_univ p)
  obtain ⟨x, k, hx, hk1, hk2⟩ := exists_balanced (m := m) (fun i => (G i).count)
    (fun i => (G i).count_mono) hm (T + 1)
  have hcard := card_le_of_cut S' hT' x hx
  -- the truncated counts
  set N : ℕ → ℕ → ℕ := fun i u => min ((G i).count u) k with hNdef
  have hsum : ∑ i ∈ Finset.range m, ∑ u ∈ Finset.range (x i), (G i).count u
      = ∑ i ∈ Finset.range m, ∑ u ∈ Finset.range (x i), N i u := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun u hu => ?_
    exact (min_eq_left (hk2 i (Finset.mem_range.1 hi) u (Finset.mem_range.1 hu))).symm
  have hkpos : 1 ≤ k := by
    by_contra hcon
    have hk0 : k = 0 := by omega
    have : ∑ i ∈ Finset.range m, ∑ u ∈ Finset.range (x i), N i u = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => by simp [hNdef, hk0]
    omega
  refine ⟨k, hkpos, fun σ B hw hB hBk hσ => ?_⟩
  have hNmono : ∀ i, Monotone (N i) := fun i a b hab =>
    min_le_min_right _ ((G i).count_mono hab)
  have hex : ∀ i, ∃ l, i < m → 1 ≤ N i l := fun i => ⟨x i, fun hi => by
    have := hk1 i hi
    exact le_min (by omega) hkpos⟩
  classical
  set lo : ℕ → ℕ := fun i => Nat.find (hex i) with hlo
  have hcap : ∀ i < m, IsCap k (N i) (lo i) := by
    intro i hi
    have hpos : 1 ≤ N i (lo i) := Nat.find_spec (hex i) hi
    refine ⟨hNmono i, fun u => min_le_right _ _, ?_, hpos, fun u hu => ?_⟩
    · by_contra hcon
      have h0 : lo i = 0 := by omega
      rw [h0] at hpos
      simp [hNdef, Layer.count_zero] at hpos
    · have := Nat.find_min (hex i) hu
      push Not at this
      omega
  obtain ⟨q, hq⟩ := telescope hcap hw (n - 1) m le_rfl
  have hacc := acc_le (chain_valid hcap m le_rfl) hσ (n - 1)
  have hstart : ∀ i ≤ m, i ≤ (chain N lo i 0).1 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := (hcap i (by omega)).one_le
      simp only [chain, slots]; omega
  have hstart' : (m : ℝ) ≤ (chain N lo m 0).1 := by exact_mod_cast hstart m le_rfl
  have hC : makespan G m S ≤ (chain N lo m (n - 1)).1 := by
    refine Finset.sup_le fun p _ => ?_
    refine (arr_le_chain h hcap (fun i _ u => min_le_left _ _) m le_rfl p).trans ?_
    exact (chain_valid hcap m le_rfl).mono (by have := p.2; omega)
  have hC' : (makespan G m S : ℝ) ≤ (chain N lo m (n - 1)).1 := by exact_mod_cast hC
  have hthr : ∑ i ∈ Finset.range m, ((∑ u ∈ Finset.range (x i), N i u : ℕ) : ℝ)
        + ∑ i ∈ Finset.range m, (k : ℝ) * q i
      ≤ ∑ i ∈ Finset.range m, ((∑ u ∈ Finset.range (q i), N i u : ℕ) : ℝ) + k * (T + 1) := by
    have h1 : (k : ℝ) * (T + 1) = ∑ i ∈ Finset.range m, (k : ℝ) * x i := by
      rw [← Finset.mul_sum]; congr 1; exact_mod_cast hx.symm
    rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := threshold_le (hNmono i) (fun u => min_le_right _ _)
      (le_min (hk1 i (Finset.mem_range.1 hi)) le_rfl : k ≤ N i (x i)) (q i)
    exact_mod_cast this
  have hcard' : (n : ℝ) ≤ ∑ i ∈ Finset.range m, ((∑ u ∈ Finset.range (x i), N i u : ℕ) : ℝ) := by
    rw [hsum] at hcard; exact_mod_cast hcard
  have hn' : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have hv : (0 : ℝ) ≤ (chain N lo m (n - 1)).2 := Nat.cast_nonneg _
  rw [hn'] at hq
  have h1 : (k - B) * (makespan G m S : ℝ) ≤ (k - B) * (chain N lo m (n - 1)).1 :=
    mul_le_mul_of_nonneg_left hC' (by linarith)
  have h2 : B * (m : ℝ) ≤ B * (chain N lo m 0).1 := mul_le_mul_of_nonneg_left hstart' hB
  linarith

end Traffic
