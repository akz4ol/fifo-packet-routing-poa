import Traffic.Exact
import Traffic.Instances

/-!
# Networks attaining the constant for every number of layers in the limit

`r + 1` layers with `(r + 1)^r` edges each. In layer `i`, `U r i = (r+1)^(r-i) r^i` edges have
transit time `1`; the others have transit time `1 + D r h i` with `D r h i = r^(r-i) (r+1)^i h`.
-/

namespace Traffic

def U (r i : ℕ) : ℕ := (r + 1) ^ (r - i) * r ^ i
def D (r h i : ℕ) : ℕ := r ^ (r - i) * (r + 1) ^ i * h

/-- The network. -/
def GF (r h : ℕ) (i : ℕ) : Layer where
  width := (r + 1) ^ r
  τ e := if e.val < U r i then 1 else 1 + D r h i
  pos e := by split_ifs <;> omega

/-- The number of packets. -/
def nF (r h : ℕ) : ℕ := (r + 1) ^ (r + 1) * r ^ r * h

theorem U_pos {r : ℕ} (hr : 1 ≤ r) (i : ℕ) : 0 < U r i := by unfold U; positivity

theorem U_le {r i : ℕ} (hi : i ≤ r) : U r i ≤ (r + 1) ^ r := by
  unfold U
  calc _ ≤ (r + 1) ^ (r - i) * (r + 1) ^ i :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem U_mul_D {r h i : ℕ} (hi : i ≤ r) : U r i * D r h i = (r + 1) ^ r * r ^ r * h := by
  unfold U D
  have e1 : (r + 1) ^ r = (r + 1) ^ (r - i) * (r + 1) ^ i := by rw [← pow_add]; congr 1; omega
  have e2 : r ^ r = r ^ (r - i) * r ^ i := by rw [← pow_add]; congr 1; omega
  rw [e1, e2]; ring

/-- The equilibrium: packet `p` takes short edge number `p mod U r i`. -/
def SF (r h : ℕ) : State (GF r h) (nF r h) := fun p i =>
  ⟨p.val % U r i % (r + 1) ^ r, Nat.mod_lt _ (by positivity)⟩

def AF (r h : ℕ) (i : ℕ) (p : Fin (nF r h)) : ℕ :=
  match i with
  | 0 => 0
  | i + 1 => i + 1 + p.val / U r i

theorem SF_val {r h i : ℕ} (hr : 1 ≤ r) (hi : i ≤ r) (p : Fin (nF r h)) :
    (SF r h p i).val = p.val % U r i :=
  Nat.mod_eq_of_lt ((Nat.mod_lt _ (U_pos hr i)).trans_le (U_le hi))

/-- In layer `i + 1` the queues on the short edges never exceed `D`. -/
theorem latency {r h i : ℕ} (hr : 1 ≤ r) (hi : i + 1 ≤ r) {p : ℕ} (hp : p < nF r h) :
    p / U r (i + 1) ≤ p / U r i + D r h (i + 1) := by
  set w := (r + 1) ^ (r - (i + 1)) * r ^ i with hw
  have hw0 : 0 < w := by positivity
  have e1 : U r (i + 1) = w * r := by unfold U; rw [hw, pow_succ]; ring
  have e2 : U r i = w * (r + 1) := by
    unfold U; rw [hw, show r - i = r - (i + 1) + 1 by omega, pow_succ]; ring
  have e3 : nF r h = w * (r * (r + 1) * D r h (i + 1)) := by
    have := U_mul_D (r := r) (h := h) hi
    rw [e1] at this
    unfold nF
    calc _ = (r + 1) * ((r + 1) ^ r * r ^ r * h) := by rw [pow_succ]; ring
      _ = _ := by rw [← this]; ring
  rw [e1, e2, ← Nat.div_div_eq_div_mul p w r, ← Nat.div_div_eq_div_mul p w (r + 1)]
  have hP : p / w < r * (r + 1) * D r h (i + 1) := Nat.div_lt_of_lt_mul (e3 ▸ hp)
  generalize p / w = P at *
  generalize D r h (i + 1) = d at *
  have h1 := Nat.div_add_mod P (r + 1)
  have h2 := Nat.mod_lt P (show 0 < r + 1 by omega)
  generalize P / (r + 1) = b at *
  have hb : b < r * d := by
    by_contra hcon
    have := Nat.mul_le_mul_left (r + 1) (not_lt.1 hcon)
    have e : (r + 1) * (r * d) = r * (r + 1) * d := by ring
    omega
  rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_add]
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem tableF {r h : ℕ} (hr : 1 ≤ r) : IsTable (GF r h) (r + 1) (SF r h) (AF r h) where
  zero _ := rfl
  mono i _ q p hqp := by
    match i with
    | 0 => exact le_rfl
    | i + 1 => exact Nat.add_le_add_left (Nat.div_le_div_right (le_of_lt hqp)) _
  ge i hi p := by
    have h1 : (GF r h i).τ (SF r h p i) = 1 := by
      have := SF_val hr (show i ≤ r by omega) p
      have h2 := Nat.mod_lt p.val (U_pos hr i)
      simp only [GF]; rw [ite_eq_left]; omega
    rw [h1]
    match i with
    | 0 => exact Nat.le_add_right _ _
    | i + 1 =>
      simp only [AF]
      have h2 : U r (i + 1) ≤ U r i := by
        unfold U
        rw [show r - i = r - (i + 1) + 1 by omega, pow_succ, pow_succ, mul_assoc, mul_comm (r ^ i)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have := Nat.div_le_div_left (a := p.val) h2 (U_pos hr _)
      omega
  fifo i hi q p hqp hS := by
    have h1 := congrArg Fin.val hS
    rw [SF_val hr (by omega), SF_val hr (by omega)] at h1
    simp only [AF]
    have h2 := Nat.div_add_mod q.val (U r i)
    have h3 := Nat.div_add_mod p.val (U r i)
    have h4 : q.val / U r i < p.val / U r i := by
      by_contra hcon
      have := Nat.mul_le_mul_left (U r i) (not_lt.1 hcon)
      have : q.val < p.val := hqp
      omega
    omega
  best i hi p j := by
    have hA : i ≤ AF r h i p := by
      match i with
      | 0 => exact le_rfl
      | i + 1 => exact Nat.le_add_right _ _
    have hU := U_pos hr i
    by_cases hj : j.val < U r i
    · rcases Nat.eq_zero_or_pos (p.val / U r i) with h0 | h0
      · left
        have := (GF r h i).pos j
        change i + 1 + p.val / U r i ≤ _
        rw [h0]; omega
      · right
        obtain ⟨d, hd⟩ : ∃ d, p.val / U r i = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
        have h3 := Nat.div_add_mod p.val (U r i)
        rw [hd, Nat.mul_add, Nat.mul_one] at h3
        have hlt : U r i * d + j.val < p.val := by omega
        refine ⟨⟨U r i * d + j.val, hlt.trans p.2⟩, hlt, ?_, ?_⟩
        · apply Fin.ext
          rw [SF_val hr (by omega)]
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        · change i + 1 + p.val / U r i ≤ i + 1 + (U r i * d + j.val) / U r i + 1
          rw [hd, Nat.mul_add_div hU, Nat.div_eq_of_lt hj]
          omega
    · left
      have h1 : (GF r h i).τ j = 1 + D r h i := by simp only [GF]; rw [ite_eq_right hj]
      rw [h1]
      match i with
      | 0 => exact absurd (by have := j.2; simpa [U, GF] using this) hj
      | i + 1 =>
        have := latency (h := h) hr (show i + 1 ≤ r by omega) p.2
        simp only [AF]; omega

/-- Packets that use one edge-disjoint route each only wait in the first layer. -/
theorem disjoint_routes {G : ℕ → Layer} {n : ℕ} (S : State G n) (ρ : Fin n → ℕ)
    (hρ : ∀ p i, (S p i).val = ρ p) (i : ℕ) (p : Fin n) :
    arr G S (i + 1) p + 1 ≤ (Finset.univ.filter fun q => ρ q = ρ p).card
      + ∑ j ∈ Finset.range (i + 1), (G j).τ (S p j) := by
  classical
  have hS : ∀ i (p q : Fin n), S q i = S p i ↔ ρ q = ρ p := fun i p q => by
    rw [← hρ q i, ← hρ p i]; exact Fin.ext_iff
  induction i with
  | zero =>
    have h1 : dep (arr G S 0) (fun q => S q 0) p + 1
        ≤ (Finset.univ.filter fun q => ρ q = ρ p).card := by
      rw [Nat.add_one_le_iff, dep, Finset.sup_lt_iff]
      · intro q _
        simp only [arr, zero_add]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p, by simp, fun hc => ?_⟩
          simp only [between, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact ahead_irrefl _ hc.2
        · intro s hs
          simp only [between, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact (hS 0 p s).1 hs.1
      · exact Finset.card_pos.2 ⟨p, by simp⟩
    simp only [arr, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1 ⊢
    omega
  | succ i ih =>
    have hinj : ∀ q s : Fin n, ρ q = ρ s → arr G S (i + 1) q = arr G S (i + 1) s → q = s := by
      intro q s h1 h2
      have h3 := (hS i s q).2 h1
      refine dep_injOn (t := arr G S i) (c := fun q => S q i) h3 ?_
      simp only [arr] at h2
      rw [h3] at h2
      omega
    have h1 : dep (arr G S (i + 1)) (fun q => S q (i + 1)) p ≤ arr G S (i + 1) p := by
      rw [dep]
      refine Finset.sup_le fun q hq => ?_
      have hle : arr G S (i + 1) q ≤ arr G S (i + 1) p := by
        simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq.2 with rfl | h | h
        · exact le_rfl
        · exact h.le
        · exact h.1.le
      have h2 : (between (arr G S (i + 1)) (fun q => S q (i + 1)) q p).card
          ≤ (Finset.Ico (arr G S (i + 1) q) (arr G S (i + 1) p)).card := by
        refine Finset.card_le_card_of_injOn (arr G S (i + 1)) ?_ ?_
        · intro s hs
          simp only [between, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hs
          simp only [Finset.coe_Ico, Set.mem_Ico]
          have h3 := (hS (i + 1) p s).1 hs.1
          constructor
          · rcases hs.2.1 with rfl | h | h
            · exact le_rfl
            · exact h.le
            · exact h.1.le
          · rcases hs.2.2 with h | h
            · exact h
            · have := hinj s p h3 h.1
              subst this; exact absurd h.2 (lt_irrefl _)
        · intro s hs s' hs' h
          simp only [between, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hs hs'
          exact hinj s s' (((hS (i + 1) p s).1 hs.1).trans ((hS (i + 1) p s').1 hs'.1).symm) h
      rw [Nat.card_Ico] at h2
      omega
    rw [Finset.sum_range_succ]
    have h2 : arr G S (i + 1 + 1) p
      = dep (arr G S (i + 1)) (fun q => S q (i + 1)) p + (G (i + 1)).τ (S p (i + 1)) := rfl
    omega

/-- The number of packets on route `e` in the fast schedule. -/
def capF (r h : ℕ) (e : Fin ((r + 1) ^ r)) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), if e.val < U r i then D r h i else 0

theorem sum_capF (r h : ℕ) : ∑ e, capF r h e = nF r h := by
  unfold capF
  rw [Finset.sum_comm]
  have : ∀ i ∈ Finset.range (r + 1),
      (∑ e : Fin ((r + 1) ^ r), if e.val < U r i then D r h i else 0)
        = (r + 1) ^ r * r ^ r * h := by
    intro i hi
    have hi' : i ≤ r := by have := Finset.mem_range.1 hi; omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      ← U_mul_D hi']
    congr 1
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (U_le hi')
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold nF; rw [pow_succ]; ring

theorem capF_add (r h : ℕ) (e : Fin ((r + 1) ^ r)) :
    capF r h e + ∑ j ∈ Finset.range (r + 1), (GF r h j).τ e
      = ∑ j ∈ Finset.range (r + 1), D r h j + (r + 1) := by
  unfold capF
  rw [← Finset.sum_add_distrib]
  have : ∀ j ∈ Finset.range (r + 1), ((if e.val < U r j then D r h j else 0)
      + (GF r h j).τ e) = D r h j + 1 := by
    intro j _; simp only [GF]; split_ifs <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp

theorem sum_D (r h : ℕ) :
    ∑ i ∈ Finset.range (r + 1), D r h i + r ^ (r + 1) * h = (r + 1) ^ (r + 1) * h := by
  have key : ∀ s, s ≤ r + 1 →
      ∑ i ∈ Finset.range s, D r h i + r ^ (r + 1) * h = r ^ (r + 1 - s) * (r + 1) ^ s * h := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Finset.sum_range_succ, add_right_comm, ih (by omega)]
      unfold D
      rw [show r + 1 - s = r - s + 1 by omega, show r + 1 - (s + 1) = r - s by omega, pow_succ,
        pow_succ]
      ring
  simpa using key (r + 1) le_rfl

/-- For `r + 1 ≥ 2` layers and every `h ≥ 1`: an equilibrium with makespan `(r+1)^(r+1) h + r` and
a state with makespan at most `((r+1)^(r+1) - r^(r+1)) h + r`. -/
theorem family {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) :
    ∃ S S' : State (GF r h) (nF r h), IsUFR (GF r h) (r + 1) S ∧
      makespan (GF r h) (r + 1) S = (r + 1) ^ (r + 1) * h + r ∧
      makespan (GF r h) (r + 1) S' + r ^ (r + 1) * h ≤ (r + 1) ^ (r + 1) * h + r := by
  classical
  have hcard : Fintype.card (Fin (nF r h))
      = Fintype.card ((e : Fin ((r + 1) ^ r)) × Fin (capF r h e)) := by
    rw [Fintype.card_sigma]; simp [sum_capF]
  let φ := Fintype.equivOfCardEq hcard
  refine ⟨SF r h, fun p _ => (φ p).1, (tableF hr).isUFR, ?_, ?_⟩
  · have h1 : arr (GF r h) (SF r h) (r + 1) = AF r h (r + 1) :=
      funext fun p => (tableF hr).arr_eq le_rfl p
    have hU : U r r = r ^ r := by simp [U]
    have hr0 : 0 < r ^ r := by positivity
    have hn : nF r h = r ^ r * ((r + 1) ^ (r + 1) * h) := by unfold nF; ring
    have hH : 0 < (r + 1) ^ (r + 1) * h := by positivity
    rw [makespan, h1]
    apply le_antisymm
    · refine Finset.sup_le fun p _ => ?_
      simp only [AF, hU]
      have : p.val / r ^ r < (r + 1) ^ (r + 1) * h := Nat.div_lt_of_lt_mul (hn ▸ p.2)
      omega
    · have hpos : 0 < nF r h := by rw [hn]; positivity
      refine le_trans ?_ (Finset.le_sup (f := AF r h (r + 1))
        (Finset.mem_univ (⟨nF r h - 1, by omega⟩ : Fin (nF r h))))
      simp only [AF, hU]
      have : (r + 1) ^ (r + 1) * h - 1 ≤ (nF r h - 1) / r ^ r := by
        rw [Nat.le_div_iff_mul_le hr0, Nat.sub_mul, hn, Nat.mul_comm (r ^ r)]
        omega
      omega
  · have hb : ∀ p, arr (GF r h) (fun p _ => (φ p).1) (r + 1) p + r ^ (r + 1) * h
        ≤ (r + 1) ^ (r + 1) * h + r := by
      intro p
      have h1 := disjoint_routes (G := GF r h) (fun p _ => (φ p).1) (fun p => (φ p).1.val)
        (fun _ _ => rfl) r p
      have h2 : (Finset.univ.filter fun q => (φ q).1.val = (φ p).1.val).card
          ≤ capF r h (φ p).1 := by
        rw [← Fintype.card_fin (capF r h (φ p).1), ← Finset.card_univ]
        have hmem : ∀ q ∈ Finset.univ.filter fun q => (φ q).1.val = (φ p).1.val,
            (φ q).1 = (φ p).1 := fun q hq => Fin.ext (Finset.mem_filter.1 hq).2
        refine Finset.card_le_card_of_injOn
          (fun q => if hq : (φ q).1 = (φ p).1 then hq ▸ (φ q).2 else ⟨0, by
            have := (φ p).2.2; omega⟩) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro q hq s hs hqs
        have h3 := hmem q hq
        have h4 := hmem s hs
        simp only [h3, h4, dite_true] at hqs
        apply φ.injective
        refine Sigma.ext (h3.trans h4.symm) ?_
        have h5 : HEq (h3 ▸ (φ q).2 : Fin (capF r h (φ p).1)) (φ q).2 := by simp
        have h6 : HEq (h4 ▸ (φ s).2 : Fin (capF r h (φ p).1)) (φ s).2 := by simp
        exact h5.symm.trans ((heq_of_eq hqs).trans h6)
      have h3 := capF_add r h (φ p).1
      have h4 := sum_D r h
      omega
    have hle : r ^ (r + 1) * h ≤ (r + 1) ^ (r + 1) * h :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    have : makespan (GF r h) (r + 1) (fun p _ => (φ p).1)
        ≤ (r + 1) ^ (r + 1) * h + r - r ^ (r + 1) * h := by
      refine Finset.sup_le fun p _ => ?_
      have := hb p; omega
    omega

end Traffic
