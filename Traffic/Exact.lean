import Traffic.Main

/-!
# The upper bound for a fixed number of layers

`β m = (1 - 1/m)^m`. For every number `m ≥ 1` of layers, `(1 - β m) C + m β m < T + 1`.
The weights are `σ_c(u) = c (1 - (u/k)^(1/c))`; `c = 1, 2` are the weights used in `Traffic.Main`.
-/

namespace Traffic
variable {G : ℕ → Layer} {n m : ℕ}

/-- `(1 - 1/m)^m`. -/
noncomputable def β (m : ℕ) : ℝ := (1 - 1 / (m : ℝ)) ^ m

/-- Weighted AM-GM for `c` copies of `a` and one copy of `b`. -/
theorem amgm (c : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (c + 1) * a ^ c * b ≤ c * a ^ (c + 1) + b ^ (c + 1) := by
  have h := one_add_mul_le_pow (a := b / a - 1) (by have : 0 ≤ b / a := by positivity
                                                    linarith) (c + 1)
  have h1 : a ^ (c + 1) * (1 + ((c + 1 : ℕ) : ℝ) * (b / a - 1))
      ≤ a ^ (c + 1) * (1 + (b / a - 1)) ^ (c + 1) := mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : a ^ (c + 1) * (1 + (b / a - 1)) ^ (c + 1) = b ^ (c + 1) := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have h3 : a ^ (c + 1) * (1 + ((c + 1 : ℕ) : ℝ) * (b / a - 1))
      = (c + 1) * a ^ c * b - c * a ^ (c + 1) := by
    push_cast; field_simp; ring
  linarith

section Weights
variable {k : ℕ}

/-- The `c`-th root of `u / k`. -/
noncomputable def root (k c u : ℕ) : ℝ := ((u : ℝ) / k) ^ (1 / (c : ℝ))

theorem root_pos (hk : 1 ≤ k) (c : ℕ) {u : ℕ} (hu : 1 ≤ u) : 0 < root k c u := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < u := by exact_mod_cast hu
  unfold root; positivity

theorem root_le_one (hk : 1 ≤ k) (c : ℕ) {u : ℕ} (hu : u ≤ k) : root k c u ≤ 1 := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  refine Real.rpow_le_one (by positivity) ?_ (by positivity)
  rw [div_le_one h1]; exact_mod_cast hu

theorem root_pow (hk : 1 ≤ k) {c : ℕ} (hc : 1 ≤ c) (u : ℕ) : (u : ℝ) = root k c u ^ c * k := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold root
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  field_simp

/-- The weight after `c + 1` layers. -/
noncomputable def wt (k c : ℕ) (u : ℕ) : ℝ := c * (1 - root k c u)

theorem wt_nonneg_etc (hk : 1 ≤ k) {c : ℕ} (hc : 1 ≤ c) :
    (∀ u, 1 ≤ u → u ≤ k → 0 ≤ wt k c u) ∧
    (∀ u v, 1 ≤ u → u ≤ v → v ≤ k → wt k c v ≤ wt k c u) ∧
    (∀ u : ℕ, 1 ≤ u → u ≤ k → u * wt k c u ≤ k - u) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun u _ h => ?_, fun u v _ h _ => ?_, fun u h1 h => ?_⟩
  · have := root_le_one hk c h
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · have : root k c u ≤ root k c v := by
      unfold root
      exact Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · have ha := root_pos hk c h1
    have ha1 := root_le_one hk c h
    have hu := root_pow hk hc u
    unfold wt
    set a := root k c u
    -- `1 - a^c = (1 - a) (1 + a + ... + a^(c-1))`, and every summand is at least `a^c`
    have h2 : (c : ℝ) * a ^ c ≤ ∑ i ∈ Finset.range c, a ^ i := by
      have : ∑ _i ∈ Finset.range c, a ^ c ≤ ∑ i ∈ Finset.range c, a ^ i :=
        Finset.sum_le_sum fun i hi =>
          pow_le_pow_of_le_one ha.le ha1 (Finset.mem_range.1 hi).le
      simpa using this
    have h3 := mul_neg_geom_sum a c
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - a by linarith)
    rw [h3] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 hk0.le
    rw [hu]
    nlinarith

theorem weights_zero_one (hk : 1 ≤ k) : Weights k (fun _ => 0) (wt k 1) := by
  have h : wt k 1 = fun u : ℕ => 1 - (u : ℝ) / k := by funext u; simp [wt, root]
  rw [h]; exact weights_second hk

theorem weights_succ (hk : 1 ≤ k) {c : ℕ} (hc : 1 ≤ c) : Weights k (wt k c) (wt k (c + 1)) := by
  obtain ⟨h1, h2, h3⟩ := wt_nonneg_etc hk (show 1 ≤ c + 1 by omega)
  refine ⟨h1, h2, h3, fun y u hy _ hu _ => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 := amgm c (root_pos hk c hy) (root_pos hk (c + 1) hu).le
  have hy' := root_pow hk hc y
  have hu' := root_pow hk (show 1 ≤ c + 1 by omega) u
  unfold wt
  set a := root k c y
  set b := root k (c + 1) u
  have h5 := mul_le_mul_of_nonneg_right h4 hk0.le
  rw [hy', hu']
  push_cast
  have e : a ^ (c + 1) = a ^ c * a := pow_succ a c
  rw [e] at h5
  nlinarith

theorem wt_max (hk : 1 ≤ k) (c : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (z : ℝ) * wt k c z ≤ β (c + 1) * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hβ : β (c + 1) = ((c : ℝ) / (c + 1)) ^ (c + 1) := by
    unfold β; congr 1; push_cast; field_simp; ring
  rw [hβ]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [wt]
  · have h4 := amgm c (root_pos hk c hz) (show 0 ≤ (c : ℝ) / (c + 1) by positivity)
    have hz' := root_pow hk hc z
    unfold wt
    set a := root k c z
    have e1 : ((c : ℝ) + 1) * a ^ c * (c / (c + 1)) = c * a ^ c := by field_simp
    have e : a ^ (c + 1) = a ^ c * a := pow_succ a c
    rw [e1, e] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 hk0.le
    rw [hz']
    nlinarith

end Weights

theorem β_nonneg (hm : 1 ≤ m) : 0 ≤ β m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h
  exact pow_nonneg (by linarith) _

theorem β_lt_one (hm : 1 ≤ m) : β m < 1 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h
  have h2 : 0 < 1 / (m : ℝ) := by positivity
  exact pow_lt_one₀ (by linarith) (by linarith) (by omega)

/-- The bound for `m` layers: `(1 - β m) C + m β m < T + 1`. -/
theorem layers_bound (hm : 1 ≤ m) (hn : 0 < n) {S S' : State G n} (h : IsUFR G m S) :
    (1 - β m) * makespan G m S + m * β m < makespan G m S' + 1 := by
  obtain ⟨k, hk, hb⟩ := ufr_bound (S' := S') (by omega) hn h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
  have := hb (fun i => match i with
      | 0 => fun _ => -1
      | 1 => fun _ => 0
      | i + 2 => wt k (i + 1)) (β (c + 1) * k)
    (fun i _ => by
      match i with
      | 0 => exact weights_first
      | 1 => exact weights_zero_one hk
      | i + 2 => exact weights_succ hk (by omega))
    (mul_nonneg (β_nonneg hm) hk0.le)
    (by have := β_lt_one hm; nlinarith)
    (fun z hz _ => by
      have h1 := wt_max hk c hz
      match c with
      | 0 => simpa [wt] using h1
      | c + 1 => exact h1)
  have h3 : (k : ℝ) * ((1 - β (c + 1)) * makespan G (c + 1) S + (c + 1 : ℕ) * β (c + 1))
      < k * (makespan G (c + 1) S' + 1) := by nlinarith
  exact lt_of_mul_lt_mul_left h3 hk0.le

theorem β_mono_succ (hm : 2 ≤ m) : β m ≤ β (m + 1) := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  unfold β
  have hx : (0 : ℝ) < 1 - 1 / m := by
    have : 1 / (m : ℝ) < 1 := by rw [div_lt_one hm0]; linarith
    linarith
  have hs : (1 : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = m / (m + 1) := by push_cast; field_simp; ring
  rw [hs]
  have hx' : (1 : ℝ) - 1 / m = (m - 1) / m := by field_simp
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have h1 := one_add_mul_le_pow (a := (m / (m + 1)) / (1 - 1 / (m : ℝ)) - 1)
    (by have : 0 ≤ ((m : ℝ) / (m + 1)) / (1 - 1 / (m : ℝ)) := by positivity
        linarith) (m + 1)
  have h2 : 1 + ((m + 1 : ℕ) : ℝ) * ((m / (m + 1)) / (1 - 1 / (m : ℝ)) - 1)
      = 1 / (1 - 1 / (m : ℝ)) := by
    rw [hx']; push_cast; field_simp; ring
  rw [h2, add_sub_cancel, div_pow, div_le_div_iff₀ hx (by positivity), one_mul, pow_succ] at h1
  exact le_of_mul_le_mul_right h1 hx

theorem one_le_mul_β (hm : 4 ≤ m) : 1 ≤ m * β m := by
  have h : 81 / 256 ≤ β m := by
    induction m, hm using Nat.le_induction with
    | base => unfold β; norm_num
    | succ m hm ih => exact ih.trans (β_mono_succ (by omega))
  have h1 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- From four layers on: `C < T / (1 - β m)`. -/
theorem poa_layers (hm : 4 ≤ m) (hn : 0 < n) {S S' : State G n} (h : IsUFR G m S) :
    (makespan G m S : ℝ) < 1 / (1 - β m) * makespan G m S' := by
  have h1 := layers_bound (S' := S') (by omega) hn h
  have h2 := one_le_mul_β hm
  have h3 := β_lt_one (show 1 ≤ m by omega)
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by linarith)]
  linarith

end Traffic
