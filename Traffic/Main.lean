import Traffic.Bound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases

/-!
# Upper bounds on the price of anarchy

`C` is the makespan of a uniformly fastest route equilibrium, `T` the makespan of any other state.
-/

namespace Traffic
variable {G : ℕ → Layer} {n m : ℕ}

section Weights
variable {k : ℕ}

theorem weights_first : Weights k (fun _ => -1) (fun _ => 0) where
  nonneg _ _ _ := le_rfl
  anti _ _ _ _ _ := le_rfl
  err u _ h := by have : (u : ℝ) ≤ k := by exact_mod_cast h
                  linarith
  step y u _ _ _ _ := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
                         linarith

theorem weights_second (hk : 1 ≤ k) : Weights k (fun _ => 0) (fun u => 1 - (u : ℝ) / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : ∀ u : ℕ, u ≤ k → (u : ℝ) / k ≤ 1 := fun u h => by
    rw [div_le_one hk0]; exact_mod_cast h
  refine ⟨fun u _ h => by have := hd u h; linarith, fun u v _ h _ => ?_, fun u _ h => ?_,
    fun y u _ hy _ hu => ?_⟩
  · have : (u : ℝ) / k ≤ v / k := by gcongr
    linarith
  · have h1 := hd u h
    have h2 : (u : ℝ) = u / k * k := by field_simp
    have h3 : (0 : ℝ) ≤ u / k := by positivity
    have h4 : (u : ℝ) ≤ k := by exact_mod_cast h
    nlinarith
  · have h1 := hd y hy
    have h2 : (y : ℝ) * (1 - u / k) = y - y / k * u := by ring
    have h3 : (y : ℝ) / k * u ≤ 1 * u := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg u)
    rw [h2]; linarith

theorem weights_third (hk : 1 ≤ k) :
    Weights k (fun u => 1 - (u : ℝ) / k) (fun u => 2 - 2 * √((u : ℝ) / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : ∀ u : ℕ, √((u : ℝ) / k) ^ 2 = u / k := fun u => Real.sq_sqrt (by positivity)
  have hs1 : ∀ u : ℕ, u ≤ k → √((u : ℝ) / k) ≤ 1 := fun u h => by
    rw [Real.sqrt_le_one]; rw [div_le_one hk0]; exact_mod_cast h
  refine ⟨fun u _ h => by have := hs1 u h; linarith, fun u v _ h _ => ?_, fun u _ h => ?_,
    fun y u _ hy _ hu => ?_⟩
  · have : √((u : ℝ) / k) ≤ √(v / k) := Real.sqrt_le_sqrt (by gcongr)
    linarith
  · have h1 := hs1 u h
    have h0 := Real.sqrt_nonneg ((u : ℝ) / k)
    have h2 : (u : ℝ) = √((u : ℝ) / k) ^ 2 * k := by rw [hs]; field_simp
    set t := √((u : ℝ) / k)
    rw [h2]
    have : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) * k := by positivity
    nlinarith
  · have h2 : (u : ℝ) = √((u : ℝ) / k) ^ 2 * k := by rw [hs]; field_simp
    set t := √((u : ℝ) / k)
    have h3 : 0 ≤ ((y : ℝ) / k - t) ^ 2 * k := by positivity
    have h4 : ((y : ℝ) / k - t) ^ 2 * k = y * (y / k) - 2 * y * t + t ^ 2 * k := by
      field_simp
      ring
    rw [h2]
    nlinarith

theorem weights_log (hk : 1 ≤ k) :
    Weights k (fun u => Real.log ((k : ℝ) / u)) (fun u => Real.log ((k : ℝ) / u)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : ∀ u : ℕ, 1 ≤ u → (0 : ℝ) < u := fun u h => by exact_mod_cast h
  refine ⟨fun u h1 h => ?_, fun u v h1 h _ => ?_, fun u h1 h => ?_, fun y u hy1 _ hu1 _ => ?_⟩
  · exact Real.log_nonneg (by rw [le_div_iff₀ (hc u h1), one_mul]; exact_mod_cast h)
  · have := hc u h1
    have := hc v (h1.trans h)
    exact Real.log_le_log (by positivity) (by gcongr)
  · have h0 := hc u h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k / u by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 h0.le
    have h4 : (u : ℝ) * (k / u - 1) = k - u := by field_simp
    linarith
  · have h0 := hc u hu1
    have h0' := hc y hy1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < u / y by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 h0'.le
    have h4 : (y : ℝ) * (u / y - 1) = u - y := by field_simp
    rw [Real.log_div h0.ne' h0'.ne'] at h3
    rw [Real.log_div hk0.ne' h0'.ne', Real.log_div hk0.ne' h0.ne']
    linarith

end Weights

theorem makespan_zero (hn : n = 0) (S : State G n) : makespan G m S = 0 := by
  subst hn; simp [makespan]

/-- Two layers: `3 C ≤ 4 T + 1`. -/
theorem two_layers {S S' : State G n} (h : IsUFR G 2 S) :
    3 * makespan G 2 S ≤ 4 * makespan G 2 S' + 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [makespan_zero hn]; omega
  obtain ⟨k, hk, hb⟩ := ufr_bound (S' := S') (by norm_num) hn h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := hb (fun i => match i with
      | 0 => fun _ => -1
      | 1 => fun _ => 0
      | _ => fun u => 1 - (u : ℝ) / k) (k / 4)
    (fun i hi => by
      interval_cases i
      · exact weights_first
      · exact weights_second hk) (by positivity) (by linarith)
    (fun z _ _ => by
      have h1 : 0 ≤ ((z : ℝ) / k - 1 / 2) ^ 2 * k := by positivity
      have h2 : ((z : ℝ) / k - 1 / 2) ^ 2 * k = z * (z / k) - z + k / 4 := by field_simp; ring
      simp only
      nlinarith)
  have h3 : (k : ℝ) * (3 * makespan G 2 S) < k * (4 * makespan G 2 S' + 2) := by
    push_cast at this; nlinarith
  have h4 := lt_of_mul_lt_mul_left h3 hk0.le
  have h5 : 3 * makespan G 2 S < 4 * makespan G 2 S' + 2 := by exact_mod_cast h4
  omega

/-- Three layers: `19 C ≤ 27 T + 2`. -/
theorem three_layers {S S' : State G n} (h : IsUFR G 3 S) :
    19 * makespan G 3 S ≤ 27 * makespan G 3 S' + 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [makespan_zero hn]; omega
  obtain ⟨k, hk, hb⟩ := ufr_bound (S' := S') (by norm_num) hn h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := hb (fun i => match i with
      | 0 => fun _ => -1
      | 1 => fun _ => 0
      | 2 => fun u => 1 - (u : ℝ) / k
      | _ => fun u => 2 - 2 * √((u : ℝ) / k)) (8 * k / 27)
    (fun i hi => by
      interval_cases i
      · exact weights_first
      · exact weights_second hk
      · exact weights_third hk) (by positivity) (by linarith)
    (fun z _ _ => by
      have h2 : (z : ℝ) = √((z : ℝ) / k) ^ 2 * k := by
        rw [Real.sq_sqrt (by positivity)]; field_simp
      have h0 := Real.sqrt_nonneg ((z : ℝ) / k)
      simp only
      set t := √((z : ℝ) / k)
      rw [h2]
      have : 0 ≤ (t - 2 / 3) ^ 2 * (t + 1 / 3) * k := by positivity
      nlinarith)
  have h3 : (k : ℝ) * (19 * makespan G 3 S) < k * (27 * makespan G 3 S' + 3) := by
    push_cast at this; nlinarith
  have h4 := lt_of_mul_lt_mul_left h3 hk0.le
  have h5 : 19 * makespan G 3 S < 27 * makespan G 3 S' + 3 := by exact_mod_cast h4
  omega

theorem le_makespan (hn : 0 < n) (S : State G n) : m ≤ makespan G m S :=
  (le_arr m ⟨0, hn⟩).trans (Finset.le_sup (f := arr G S m) (Finset.mem_univ _))

/-- The price of anarchy of three-layer networks is at most `10 / 7`. -/
theorem poa_three_layers {S S' : State G n} (h : IsUFR G 3 S) :
    7 * makespan G 3 S ≤ 10 * makespan G 3 S' := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [makespan_zero hn]; omega
  have h1 := three_layers (S' := S') h
  have h2 := le_makespan (m := 3) hn S'
  omega

/-- If some state brings all packets home in `m` steps, so does every equilibrium. -/
theorem fast_eq {S S' : State G n} (h : IsUFR G m S) (hS' : makespan G m S' ≤ m) :
    makespan G m S ≤ m := by
  have h1 : ∀ i ≤ m, ∀ p, arr G S' i p = i := by
    intro i hi p
    refine le_antisymm ?_ (le_arr i p)
    have h2 : ∀ d, i + d ≤ m → arr G S' i p + d ≤ arr G S' (i + d) p := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have h3 := ih (by omega)
        have h4 := dep_ge (t := arr G S' (i + d)) (c := fun q => S' q (i + d)) p
        have h5 := (G (i + d)).pos (S' p (i + d))
        have h6 : arr G S' (i + (d + 1)) p
          = dep (arr G S' (i + d)) (fun q => S' q (i + d)) p + (G (i + d)).τ (S' p (i + d)) := rfl
        omega
    have h3 := h2 (m - i) (by omega)
    rw [show i + (m - i) = m by omega] at h3
    have h4 : arr G S' m p ≤ makespan G m S' :=
      Finset.le_sup (f := arr G S' m) (Finset.mem_univ p)
    omega
  have h2 : ∀ i < m, n ≤ (G i).count 1 := by
    intro i hi
    have h3 := card_layer_le S' i i 2
    have h4 : (Finset.univ.filter fun p => i ≤ arr G S' i p ∧ arr G S' (i + 1) p < i + 2)
        = Finset.univ := by
      ext p; simp [h1 i (by omega) p, h1 (i + 1) (by omega) p]
    rw [h4] at h3
    simpa [Finset.sum_range_succ, Layer.count_zero] using h3
  have h3 : ∀ i ≤ m, ∀ p, arr G S i p ≤ i := by
    intro i
    induction i with
    | zero => intro _ p; exact le_rfl
    | succ i ih =>
      intro hi p
      induction p using WellFoundedLT.induction with
      | ind p ihp =>
      refine h.arr_le (by omega) p _ ihp ?_
      have h4 := ih (by omega) p
      have h5 : (Finset.univ.filter fun q => q < p ∧ arr G S (i + 1) q = i + 1).card
          ≤ (Finset.univ.erase p).card := by
        refine Finset.card_le_card fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp [hq.1.ne]
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin] at h5
      have h6 := p.2
      have h7 := (h2 i (by omega)).trans ((G i).count_mono (show 1 ≤ i + 1 - arr G S i p by omega))
      omega
  exact Finset.sup_le fun p _ => h3 m le_rfl p

/-- The price of anarchy of two-layer networks is at most `7 / 5`. -/
theorem poa_two_layers {S S' : State G n} (h : IsUFR G 2 S) :
    5 * makespan G 2 S ≤ 7 * makespan G 2 S' := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [makespan_zero hn]; omega
  have h1 := two_layers (S' := S') h
  have h2 := le_makespan (m := 2) hn S'
  rcases h2.eq_or_lt with h3 | h3
  · have := fast_eq h h3.ge
    omega
  · omega

/-- One layer: every equilibrium is optimal. -/
theorem one_layer {S S' : State G n} (h : IsUFR G 1 S) :
    makespan G 1 S ≤ makespan G 1 S' := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [makespan_zero hn]; omega
  obtain ⟨k, hk, hb⟩ := ufr_bound (S' := S') (by norm_num) hn h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := hb (fun i => match i with
      | 0 => fun _ => -1
      | _ => fun _ => 0) 0
    (fun i hi => by
      interval_cases i
      exact weights_first) le_rfl hk0.le (fun z _ _ => by simp)
  have h3 : (k : ℝ) * makespan G 1 S < k * (makespan G 1 S' + 1) := by linarith
  have h4 := lt_of_mul_lt_mul_left h3 hk0.le
  have h5 : makespan G 1 S < makespan G 1 S' + 1 := by exact_mod_cast h4
  omega

/-- From three layers on, `C < e / (e - 1) * T`. -/
theorem many_layers (hm : 3 ≤ m) (hn : 0 < n) {S S' : State G n} (h : IsUFR G m S) :
    (makespan G m S : ℝ) < Real.exp 1 / (Real.exp 1 - 1) * makespan G m S' := by
  obtain ⟨k, hk, hb⟩ := ufr_bound (S' := S') (by omega) hn h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (1 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : (0 : ℝ) < Real.exp 1 := by positivity
  have := hb (fun _ u => Real.log ((k : ℝ) / u)) (k / Real.exp 1)
    (fun i _ => weights_log hk) (by positivity) (div_le_self hk0.le he.le)
    (fun z hz _ => by
      have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k / z / Real.exp 1 by positivity)
      rw [Real.log_div (by positivity) he0.ne', Real.log_exp] at h2
      have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_iff_right _ |>.1 h2) hz0.le
      have h4 : (z : ℝ) * (k / z / Real.exp 1) = k / Real.exp 1 := by field_simp
      linarith)
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
  set C : ℝ := (makespan G m S : ℝ)
  set T : ℝ := (makespan G m S' : ℝ)
  have h5 : Real.exp 1 * ((k - k / Real.exp 1) * C + k / Real.exp 1 * m + 1)
      ≤ Real.exp 1 * (k * (T + 1)) := mul_le_mul_of_nonneg_left this he0.le
  have h6 : Real.exp 1 * ((k - k / Real.exp 1) * C + k / Real.exp 1 * m + 1)
      = k * ((Real.exp 1 - 1) * C + m) + Real.exp 1 := by field_simp
  have h7 : (k : ℝ) * ((Real.exp 1 - 1) * C + m) < k * (Real.exp 1 * (T + 1)) := by nlinarith
  have h8 := lt_of_mul_lt_mul_left h7 hk0.le
  linarith

/-- On every linear multigraph the price of anarchy is at most `e / (e - 1)`. -/
theorem poa_le (hm : 0 < m) {S S' : State G n} (h : IsUFR G m S) :
    (makespan G m S : ℝ) ≤ Real.exp 1 / (Real.exp 1 - 1) * makespan G m S' := by
  have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have he : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hr : (3 : ℝ) / 2 ≤ Real.exp 1 / (Real.exp 1 - 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hT : (0 : ℝ) ≤ makespan G m S' := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [makespan_zero hn]; simp only [Nat.cast_zero]; positivity
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · have h1 : 2 * makespan G m S ≤ 3 * makespan G m S' := by
      interval_cases m
      · have := one_layer (S' := S') h; omega
      · have := poa_two_layers (S' := S') h; omega
    have h2 : (2 : ℝ) * makespan G m S ≤ 3 * makespan G m S' := by exact_mod_cast h1
    nlinarith
  · exact (many_layers h3 hn h).le

end Traffic
