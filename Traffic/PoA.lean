import Traffic.Family
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The price of anarchy for every number of layers

`Ratio m ρ`: some network with `m` layers has an equilibrium whose makespan is at least `ρ` times
the makespan of another state (with at least one packet).
-/

namespace Traffic

def Ratio (m : ℕ) (ρ : ℝ) : Prop :=
  ∃ (G : ℕ → Layer) (n : ℕ) (S S' : State G n), 0 < n ∧ IsUFR G m S ∧
    ρ * makespan G m S' ≤ makespan G m S

/-- Every value below `1 / (1 - (1 - 1/m)^m)` is reached with `m ≥ 2` layers. -/
theorem ratio_of_lt {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : ρ < 1 / (1 - β m)) : Ratio m ρ := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  have hβ := β_lt_one (show 1 ≤ r + 1 by omega)
  have hρ' : ρ * (1 - β (r + 1)) < 1 := by rwa [lt_div_iff₀ (by linarith)] at hρ
  set M : ℝ := ((r : ℝ) + 1) ^ (r + 1) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hβM : β (r + 1) * M = (r : ℝ) ^ (r + 1) := by
    rw [hM]; unfold β; rw [← mul_pow]; congr 1; push_cast; field_simp; ring
  -- a scale `h` that makes the additive term `r` negligible
  obtain ⟨h0, hh0⟩ := exists_nat_gt (|ρ| * r / (1 - ρ * (1 - β (r + 1))))
  have hd : 0 < 1 - ρ * (1 - β (r + 1)) := by linarith
  rw [div_lt_iff₀ hd] at hh0
  obtain ⟨S, S', h1, h2, h3⟩ := family (h := h0 + 1) hr (by omega)
  refine ⟨_, _, S, S', by unfold nF; positivity, h1, ?_⟩
  have h2' : (makespan (GF r (h0 + 1)) (r + 1) S : ℝ) = M * (h0 + 1) + r := by
    rw [h2, hM]; push_cast; ring
  have h3' : (makespan (GF r (h0 + 1)) (r + 1) S' : ℝ) + β (r + 1) * M * (h0 + 1)
      ≤ M * (h0 + 1) + r := by
    rw [hβM, hM]; exact_mod_cast h3
  rcases le_or_gt ρ 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · rw [abs_of_pos hpos] at hh0
    rw [h2']
    have h4 := mul_le_mul_of_nonneg_left h3' hpos.le
    have h5 : ((h0 : ℝ) + 1) * (1 - ρ * (1 - β (r + 1)))
        ≤ M * (((h0 : ℝ) + 1) * (1 - ρ * (1 - β (r + 1)))) :=
      le_mul_of_one_le_left (by positivity) hM1
    have h6 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith

/-- `(1 - 1/m)^m ≥ exp (-m / (m - 1))`, for `m = n + 2`. -/
theorem exp_le_β (n : ℕ) : Real.exp (-(1 + 1 / ((n : ℝ) + 1))) ≤ β (n + 2) := by
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) < 1 - 1 / ((n + 2 : ℕ) : ℝ) := by
    have : (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) = (n + 1) / (n + 2) := by push_cast; field_simp; ring
    rw [this]; positivity
  unfold β
  rw [← Real.exp_log hx, ← Real.exp_natCast_mul, Real.exp_le_exp]
  have h1 := Real.one_sub_inv_le_log_of_pos hx
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (n + 2))
  refine le_trans (le_of_eq ?_) h2
  have : (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) = (n + 1) / (n + 2) := by push_cast; field_simp; ring
  rw [this]; push_cast; field_simp; ring

/-- Every value below `e / (e - 1)` is reached on some layered network. -/
theorem ratio_of_lt_exp {ρ : ℝ} (hρ : ρ < Real.exp 1 / (Real.exp 1 - 1)) : ∃ m, Ratio m ρ := by
  have he : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have e1 : Real.exp 1 / (Real.exp 1 - 1) = 1 / (1 - Real.exp (-1)) := by
    rw [Real.exp_neg]
    have : Real.exp 1 - 1 ≠ 0 := by linarith
    field_simp
  have hne : 1 - Real.exp (-1) ≠ 0 := by
    have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  rw [e1] at hρ
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / (1 - Real.exp (-(1 + 1 / ((n : ℝ) + 1)))))
      Filter.atTop (nhds (1 / (1 - Real.exp (-(1 + 0))))) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.sub ?_) (by simpa using hne)
    exact (Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).neg)
  rw [add_zero] at h1
  obtain ⟨n, h2⟩ := (h1.eventually (lt_mem_nhds hρ)).exists
  refine ⟨n + 2, ratio_of_lt (by omega) (h2.trans_le ?_)⟩
  have h3 := exp_le_β n
  have h4 := β_lt_one (show 1 ≤ n + 2 by omega)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The bound `e / (e - 1)` is never attained. -/
theorem poa_lt {G : ℕ → Layer} {n m : ℕ} (hm : 0 < m) (hn : 0 < n) {S S' : State G n}
    (h : IsUFR G m S) :
    (makespan G m S : ℝ) < Real.exp 1 / (Real.exp 1 - 1) * makespan G m S' := by
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have he : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hr : (3 : ℝ) / 2 ≤ Real.exp 1 / (Real.exp 1 - 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hT := le_makespan (m := m) hn S'
    have h1 : 2 * makespan G m S < 3 * makespan G m S' := by
      interval_cases m
      · have := one_layer (S' := S') h; omega
      · have := poa_two_layers (S' := S') h; omega
    have h2 : (2 : ℝ) * makespan G m S < 3 * makespan G m S' := by exact_mod_cast h1
    have hT' : (0 : ℝ) ≤ makespan G m S' := Nat.cast_nonneg _
    nlinarith
  · exact many_layers h3 hn h

end Traffic
