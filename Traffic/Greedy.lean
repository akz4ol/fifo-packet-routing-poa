import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The slot process and its potential

A layer whose edge-count function is `N` is replaced by a deterministic process. The packets are
numbered by `ℕ`; packet `p` is described by a pair `(L, v)`: it arrives in time slot `L`, and `v`
packets with a smaller number arrive in the same slot. The process keeps filling slot `L` as long
as fewer than `N (L - s)` packets have been put there, where `s` is the time at which the next
packet enters the layer. The main result is `exists_shift`, one inequality per layer; the
inequalities of consecutive layers telescope.
-/

namespace Traffic

/-- Next packet, entering the layer at time `s`. -/
def slotStep (N : ℕ → ℕ) (x : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  if x.2 + 1 < N (x.1 - s) then (x.1, x.2 + 1) else (x.1 + 1, 0)

def slots (N : ℕ → ℕ) (lo : ℕ) (s : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (s 0 + lo, 0)
  | p + 1 => slotStep N (slots N lo s p) (s (p + 1))

/-- Sum of `g (size of the slot)` over the slots completed before packet `p`. -/
noncomputable def acc (g : ℕ → ℝ) (x : ℕ → ℕ × ℕ) : ℕ → ℝ
  | 0 => 0
  | p + 1 => acc g x p + if (x (p + 1)).1 = (x p).1 then 0 else g ((x p).2 + 1)

/-- Consecutive packets share a slot or use consecutive slots; completed slots hold at most `k`. -/
structure Valid (k : ℕ) (x : ℕ → ℕ × ℕ) : Prop where
  zero : (x 0).2 = 0
  step : ∀ p, x (p + 1) = ((x p).1, (x p).2 + 1) ∨
    (x (p + 1) = ((x p).1 + 1, 0) ∧ (x p).2 + 1 ≤ k)

/-- An edge-count function: nondecreasing, at most `k`, and `lo` is the shortest transit time. -/
structure IsCap (k : ℕ) (N : ℕ → ℕ) (lo : ℕ) : Prop where
  mono : Monotone N
  le : ∀ u, N u ≤ k
  one_le : 1 ≤ lo
  pos : 1 ≤ N lo
  zero : ∀ u < lo, N u = 0

/-- The analytic input: weights `g` for the slots entering a layer, `σ` for those leaving it. -/
structure Weights (k : ℕ) (g σ : ℕ → ℝ) : Prop where
  nonneg : ∀ u, 1 ≤ u → u ≤ k → 0 ≤ σ u
  anti : ∀ u v, 1 ≤ u → u ≤ v → v ≤ k → σ v ≤ σ u
  err : ∀ u, 1 ≤ u → u ≤ k → u * σ u ≤ k - u
  step : ∀ y u, 1 ≤ y → y ≤ k → 1 ≤ u → u ≤ k → y + y * g y - u ≤ y * σ u

variable {k : ℕ} {N : ℕ → ℕ} {lo : ℕ} {x : ℕ → ℕ × ℕ} {g σ : ℕ → ℝ}

theorem slots_bounds (hN : IsCap k N lo) (hx : Valid k x) (p : ℕ) :
    (x p).1 + lo ≤ (slots N lo (fun p => (x p).1) p).1 ∧
    (slots N lo (fun p => (x p).1) p).2 < N ((slots N lo (fun p => (x p).1) p).1 - (x p).1) := by
  induction p with
  | zero =>
    have := hN.pos
    simp only [slots]
    refine ⟨le_rfl, ?_⟩
    rw [Nat.add_sub_cancel_left]; omega
  | succ p ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [slots]
    generalize slots N lo (fun p => (x p).1) p = z at *
    have hs : (x (p + 1)).1 ≤ (x p).1 + 1 := by
      rcases hx.step p with h | ⟨h, _⟩ <;> simp [h]
    unfold slotStep
    split_ifs with h
    · simp only
      refine ⟨?_, h⟩
      by_contra hc
      have := hN.zero (z.1 - (x (p + 1)).1) (by have := hN.one_le; omega)
      omega
    · simp only
      refine ⟨by omega, ?_⟩
      have h3 := hN.mono (show lo ≤ z.1 + 1 - (x (p + 1)).1 by omega)
      have := hN.pos
      omega

theorem slots_valid (hN : IsCap k N lo) (hx : Valid k x) :
    Valid k (slots N lo (fun p => (x p).1)) where
  zero := rfl
  step p := by
    have h2 := (slots_bounds hN hx p).2
    have h3 := hN.le ((slots N lo (fun p => (x p).1) p).1 - (x p).1)
    simp only [slots]
    unfold slotStep
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, by omega⟩

/-- Real-number core of the step "the clock advances", slot `L` stays open. -/
theorem close_open (hN : IsCap k N lo) (hw : Weights k g σ) {q0 Q a b r : ℕ} {A B : ℝ}
    (hq : q0 ≤ Q + 1) (ha : a < N q0) (hb : b < N Q) (hr : r + 1 ≤ k)
    (hcons : r + 1 + a + ∑ u ∈ Finset.range q0, N u = ∑ u ∈ Finset.range (Q + 1), N u + b)
    (h1 : A + (∑ u ∈ Finset.range q0, N u : ℕ) + a ≤ B + a * σ (N q0)) :
    A + ((r + 1 : ℕ) : ℝ) * g (r + 1) + (∑ u ∈ Finset.range Q, N u : ℕ) + b
      ≤ B + ∑ u ∈ Finset.Ico q0 (Q + 1), (N u : ℝ) * σ (N u) + b * σ (N Q) := by
  have hNQ : 1 ≤ N Q := by omega
  have hst := hw.step (r + 1) (N Q) (by omega) hr hNQ (hN.le Q)
  have hσ := hw.nonneg (N Q) hNQ (hN.le Q)
  rw [Finset.sum_range_succ] at hcons
  -- the sum over completed slots dominates `(r + 1) * σ (N Q)`
  have key : ((r + 1 : ℕ) : ℝ) * σ (N Q) ≤
      ∑ u ∈ Finset.Ico q0 (Q + 1), (N u : ℝ) * σ (N u) + b * σ (N Q) - a * σ (N q0) := by
    rcases Nat.lt_or_ge Q q0 with hlt | hge
    · have hq' : q0 = Q + 1 := by omega
      subst hq'
      rw [Finset.sum_range_succ] at hcons
      have hba : b = r + 1 + a := by omega
      have h3 := hw.anti (N Q) (N (Q + 1)) hNQ (hN.mono (Nat.le_succ Q)) (hN.le _)
      have h4 : (a : ℝ) * σ (N (Q + 1)) ≤ a * σ (N Q) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg a)
      rw [Finset.Ico_self, Finset.sum_empty, hba]
      push_cast
      linarith
    · have h0 : 1 ≤ N q0 := by omega
      have hsum : ∑ u ∈ Finset.range q0, N u + ∑ u ∈ Finset.Ico q0 (Q + 1), N u
          = ∑ u ∈ Finset.range Q, N u + N Q := by
        rw [Finset.sum_range_add_sum_Ico _ (by omega), Finset.sum_range_succ]
      have hsplit := Finset.sum_eq_sum_Ico_succ_bot (show q0 < Q + 1 by omega)
        (fun u => (N u : ℝ) * σ (N u))
      have hsplit' := Finset.sum_eq_sum_Ico_succ_bot (show q0 < Q + 1 by omega) N
      have hrest : ((∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), N u : ℕ) : ℝ) * σ (N Q) ≤
          ∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), (N u : ℝ) * σ (N u) := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_Ico] at hu
        have hu1 : N q0 ≤ N u := hN.mono (by omega)
        exact mul_le_mul_of_nonneg_left
          (hw.anti _ _ (by omega) (hN.mono (by omega)) (hN.le _)) (Nat.cast_nonneg _)
      have hfst : ((N q0 : ℝ) - a) * σ (N Q) ≤ ((N q0 : ℝ) - a) * σ (N q0) := by
        refine mul_le_mul_of_nonneg_left (hw.anti _ _ h0 (hN.mono hge) (hN.le _)) ?_
        have : (a : ℝ) ≤ N q0 := by exact_mod_cast ha.le
        linarith
      have hr' : ((r + 1 : ℕ) : ℝ) = (N q0 : ℝ) - a
          + ((∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), N u : ℕ) : ℝ) + b := by
        have : r + 1 + a = N q0 + ∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), N u + b := by omega
        have h5 : ((r + 1 : ℕ) : ℝ) + a = N q0
          + ((∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), N u : ℕ) : ℝ) + b := by exact_mod_cast this
        linarith
      rw [hsplit, hr']
      nlinarith [hrest, hfst]
  have hc : ((r + 1 : ℕ) : ℝ) + a + ((∑ u ∈ Finset.range q0, N u : ℕ) : ℝ)
      = ((∑ u ∈ Finset.range Q, N u : ℕ) : ℝ) + N Q + b := by exact_mod_cast hcons
  linarith

/-- Real-number core of the step "the clock advances", slot `L` is completed with `b` packets. -/
theorem close_full (hN : IsCap k N lo) (hw : Weights k g σ) {q0 Q a b r : ℕ} {A B : ℝ}
    (hq : q0 ≤ Q + 1) (ha : a < N q0) (hb : N Q ≤ b) (hb1 : 1 ≤ b) (hb' : b ≤ N (Q + 1))
    (hr : r + 1 ≤ k)
    (hcons : r + 1 + a + ∑ u ∈ Finset.range q0, N u = ∑ u ∈ Finset.range (Q + 1), N u + b)
    (h1 : A + (∑ u ∈ Finset.range q0, N u : ℕ) + a ≤ B + a * σ (N q0)) :
    A + ((r + 1 : ℕ) : ℝ) * g (r + 1) + (∑ u ∈ Finset.range (Q + 1), N u : ℕ)
      ≤ B + ∑ u ∈ Finset.Ico q0 (Q + 1), (N u : ℝ) * σ (N u) + b * σ b := by
  have hbk : b ≤ k := hb'.trans (hN.le _)
  have hst := hw.step (r + 1) b (by omega) hr hb1 hbk
  have h0 : 1 ≤ N q0 := by omega
  have key : ((r + 1 : ℕ) : ℝ) * σ b ≤
      ∑ u ∈ Finset.Ico q0 (Q + 1), (N u : ℝ) * σ (N u) + b * σ b - a * σ (N q0) := by
    rcases Nat.lt_or_ge Q q0 with hlt | hge
    · have hq' : q0 = Q + 1 := by omega
      subst hq'
      have hba : b = r + 1 + a := by omega
      have h4 : (a : ℝ) * σ (N (Q + 1)) ≤ a * σ b :=
        mul_le_mul_of_nonneg_left (hw.anti _ _ hb1 hb' (hN.le _)) (Nat.cast_nonneg a)
      have h5 : (b : ℝ) = ((r + 1 : ℕ) : ℝ) + a := by exact_mod_cast hba
      have h6 : (b : ℝ) * σ b = ((r + 1 : ℕ) : ℝ) * σ b + a * σ b := by
        conv_lhs => rw [h5]
        ring
      rw [Finset.Ico_self, Finset.sum_empty]
      linarith
    · have hsum : ∑ u ∈ Finset.range q0, N u + ∑ u ∈ Finset.Ico q0 (Q + 1), N u
          = ∑ u ∈ Finset.range (Q + 1), N u :=
        Finset.sum_range_add_sum_Ico _ (by omega)
      have hsplit := Finset.sum_eq_sum_Ico_succ_bot (show q0 < Q + 1 by omega)
        (fun u => (N u : ℝ) * σ (N u))
      have hsplit' := Finset.sum_eq_sum_Ico_succ_bot (show q0 < Q + 1 by omega) N
      have hrest : ((∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), N u : ℕ) : ℝ) * σ b ≤
          ∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), (N u : ℝ) * σ (N u) := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_Ico] at hu
        have hu1 : N q0 ≤ N u := hN.mono (by omega)
        exact mul_le_mul_of_nonneg_left
          (hw.anti _ _ (by omega) ((hN.mono (by omega)).trans hb) hbk) (Nat.cast_nonneg _)
      have hfst : ((N q0 : ℝ) - a) * σ b ≤ ((N q0 : ℝ) - a) * σ (N q0) := by
        refine mul_le_mul_of_nonneg_left (hw.anti _ _ h0 ((hN.mono hge).trans hb) hbk) ?_
        have : (a : ℝ) ≤ N q0 := by exact_mod_cast ha.le
        linarith
      have hr' : ((r + 1 : ℕ) : ℝ) = (N q0 : ℝ) - a
          + ((∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), N u : ℕ) : ℝ) + b := by
        have : r + 1 + a = N q0 + ∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), N u + b := by omega
        have h5 : ((r + 1 : ℕ) : ℝ) + a = N q0
          + ((∑ u ∈ Finset.Ico (q0 + 1) (Q + 1), N u : ℕ) : ℝ) + b := by exact_mod_cast this
        linarith
      rw [hsplit, hr']
      nlinarith [hrest, hfst]
  have hc : ((r + 1 : ℕ) : ℝ) + a + ((∑ u ∈ Finset.range q0, N u : ℕ) : ℝ)
      = ((∑ u ∈ Finset.range (Q + 1), N u : ℕ) : ℝ) + b := by exact_mod_cast hcons
  linarith

/-- The invariant. `q0, a, B` describe the layer when the current input slot opened. -/
theorem invariant (hN : IsCap k N lo) (hw : Weights k g σ) (hx : Valid k x) (p : ℕ) :
    ∃ (q0 a : ℕ) (B : ℝ),
      q0 ≤ (slots N lo (fun p => (x p).1) p).1 - (x p).1 ∧ a < N q0 ∧
      (x p).2 + a + ∑ u ∈ Finset.range q0, N u =
        ∑ u ∈ Finset.range ((slots N lo (fun p => (x p).1) p).1 - (x p).1), N u
          + (slots N lo (fun p => (x p).1) p).2 ∧
      acc (fun y => y * g y) x p + (∑ u ∈ Finset.range q0, N u : ℕ) + a ≤ B + a * σ (N q0) ∧
      acc (fun y => y * σ y) (slots N lo (fun p => (x p).1)) p =
        B + ∑ u ∈ Finset.Ico q0 ((slots N lo (fun p => (x p).1) p).1 - (x p).1),
          (N u : ℝ) * σ (N u) := by
  induction p with
  | zero =>
    have := hN.pos
    refine ⟨lo, 0, 0, ?_, by omega, ?_, ?_, ?_⟩
    · simp [slots]
    · simp [slots, hx.zero]
    · have h0 : ∑ u ∈ Finset.range lo, N u = 0 :=
        Finset.sum_eq_zero fun u hu => hN.zero u (Finset.mem_range.1 hu)
      simp [acc, h0]
    · simp [acc, slots]
  | succ p ih =>
    obtain ⟨q0, a, B, h1, h2, h3, h4, h5⟩ := ih
    have hb := slots_bounds hN hx p
    have hacc : acc (fun y => y * σ y) (slots N lo (fun p => (x p).1)) (p + 1) =
        acc (fun y => y * σ y) (slots N lo (fun p => (x p).1)) p +
        if (slots N lo (fun p => (x p).1) (p + 1)).1 = (slots N lo (fun p => (x p).1) p).1
          then 0 else ((slots N lo (fun p => (x p).1) p).2 + 1 : ℕ) *
            σ ((slots N lo (fun p => (x p).1) p).2 + 1) := rfl
    have haccx : acc (fun y => y * g y) x (p + 1) = acc (fun y => y * g y) x p +
        if (x (p + 1)).1 = (x p).1 then 0 else (((x p).2 + 1 : ℕ) : ℝ) * g ((x p).2 + 1) := rfl
    have hz : slots N lo (fun p => (x p).1) (p + 1)
        = slotStep N (slots N lo (fun p => (x p).1) p) (x (p + 1)).1 := rfl
    rw [hacc, haccx, hz, h5]
    generalize slots N lo (fun p => (x p).1) p = z at *
    obtain ⟨L, b⟩ := z
    generalize acc (fun y => (y : ℝ) * g y) x p = A at *
    simp only at *
    rcases hx.step p with h | ⟨h, hk⟩
    · -- same input slot
      rw [h]
      generalize (x p).1 = s at *
      generalize (x p).2 = r at *
      by_cases h6 : b + 1 < N (L - s)
      · have hst : slotStep N (L, b) s = (L, b + 1) := by simp [slotStep, h6]
        rw [hst]
        exact ⟨q0, a, B, h1, h2, by simp only; omega, by simpa using h4, by simp⟩
      · have hst : slotStep N (L, b) s = (L + 1, 0) := by simp [slotStep, h6]
        have hbN : b + 1 = N (L - s) := by omega
        have hQ : L + 1 - s = (L - s) + 1 := by omega
        rw [hst]
        refine ⟨q0, a, B, by simp only; omega, h2, ?_, by simpa using h4, ?_⟩
        · simp only [hQ, Finset.sum_range_succ]; omega
        · simp only [hQ]
          rw [ite_eq_right (by omega), Finset.sum_Ico_succ_top (by omega), hbN]
          ring
    · -- the clock advances
      rw [h]
      generalize (x p).1 = s at *
      generalize (x p).2 = r at *
      obtain ⟨Q, hQ⟩ : ∃ Q, L - s = Q + 1 := ⟨L - s - 1, by have := hN.one_le; omega⟩
      have hQ' : L - (s + 1) = Q := by omega
      have hQ'' : L + 1 - (s + 1) = Q + 1 := by omega
      rw [hQ] at h1 h3 hb
      rw [hQ]
      have hcons : r + 1 + a + ∑ u ∈ Finset.range q0, N u
          = ∑ u ∈ Finset.range (Q + 1), N u + (b + 1) := by omega
      have hs1 : ¬ s + 1 = s := by omega
      by_cases h6 : b + 1 < N Q
      · have hst : slotStep N (L, b) (s + 1) = (L, b + 1) := by simp [slotStep, hQ', h6]
        rw [hst]
        refine ⟨Q, b + 1, B + ∑ u ∈ Finset.Ico q0 (Q + 1), (N u : ℝ) * σ (N u),
          by simp only [hQ']; exact le_rfl, h6, by simp only [hQ']; omega,
          ?_, by simp [hQ']⟩
        have := close_open hN hw h1 h2 h6 hk hcons h4
        simpa [hs1] using this
      · have hst : slotStep N (L, b) (s + 1) = (L + 1, 0) := by simp [slotStep, hQ', h6]
        rw [hst]
        refine ⟨Q + 1, 0, B + ∑ u ∈ Finset.Ico q0 (Q + 1), (N u : ℝ) * σ (N u)
            + (b + 1 : ℕ) * σ (b + 1), by simp only [hQ'']; exact le_rfl, by omega,
          by simp only [hQ'']; omega, ?_, by simp [hQ'']⟩
        have := close_full hN hw h1 h2 (not_lt.1 h6) (by omega) (by omega) hk hcons h4
        simpa [hs1] using this

/-- One inequality per layer. `q'` is the latency of packet `p` in this layer or one more. -/
theorem exists_shift (hN : IsCap k N lo) (hw : Weights k g σ) (hx : Valid k x) (p : ℕ) :
    ∃ q' : ℕ, acc (fun y => y * g y) x p + (∑ u ∈ Finset.range q', N u : ℕ)
        + k * ((slots N lo (fun p => (x p).1) p).1 : ℝ) + (slots N lo (fun p => (x p).1) p).2
      ≤ acc (fun y => y * σ y) (slots N lo (fun p => (x p).1)) p
        + k * ((x p).1 : ℝ) + (x p).2 + k * q' := by
  obtain ⟨q0, a, B, h1, h2, h3, h4, h5⟩ := invariant hN hw hx p
  have hb := slots_bounds hN hx p
  rw [h5]
  generalize slots N lo (fun p => (x p).1) p = z at *
  obtain ⟨L, b⟩ := z
  simp only at *
  have hLs : (L : ℝ) = (x p).1 + (L - (x p).1 : ℕ) := by
    have : L = (x p).1 + (L - (x p).1) := by omega
    exact_mod_cast this
  generalize L - (x p).1 = Q at *
  have h3' : ((x p).2 : ℝ) + a + ((∑ u ∈ Finset.range q0, N u : ℕ) : ℝ)
      = ((∑ u ∈ Finset.range Q, N u : ℕ) : ℝ) + b := by exact_mod_cast h3
  have h0 : 1 ≤ N q0 := by omega
  have haσ : (a : ℝ) * σ (N q0) ≤ N q0 * σ (N q0) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h2.le) (hw.nonneg _ h0 (hN.le _))
  rcases h1.eq_or_lt with rfl | hlt
  · refine ⟨q0 + 1, ?_⟩
    have := hw.err _ h0 (hN.le q0)
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, hLs]
    push_cast at *
    linarith
  · refine ⟨Q, ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hLs]
    have hrest : 0 ≤ ∑ u ∈ Finset.Ico (q0 + 1) Q, (N u : ℝ) * σ (N u) := by
      refine Finset.sum_nonneg fun u hu => ?_
      rw [Finset.mem_Ico] at hu
      have : N q0 ≤ N u := hN.mono (by omega)
      exact mul_nonneg (Nat.cast_nonneg _) (hw.nonneg _ (by omega) (hN.le _))
    linarith

end Traffic
