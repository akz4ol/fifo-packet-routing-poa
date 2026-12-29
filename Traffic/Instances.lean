import Traffic.Model
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Two instances attaining the bounds

Three layers, 71 packets: equilibrium 10, optimum at most 7.
Two layers, 11 packets: equilibrium 7, optimum at most 5.
-/

namespace Traffic
variable {G : ℕ → Layer} {n m : ℕ}

/-- `A` is a table of arrival times in which no player gains by using another edge in a layer. -/
structure IsTable (G : ℕ → Layer) (m : ℕ) (S : State G n) (A : ℕ → Fin n → ℕ) : Prop where
  zero : ∀ p, A 0 p = 0
  mono : ∀ i < m, ∀ q p : Fin n, q < p → A i q ≤ A i p
  ge : ∀ i < m, ∀ p, A i p + (G i).τ (S p i) ≤ A (i + 1) p
  fifo : ∀ i < m, ∀ q p : Fin n, q < p → S q i = S p i → A (i + 1) q < A (i + 1) p
  best : ∀ i < m, ∀ (p : Fin n) (j : Fin (G i).width),
    A (i + 1) p ≤ A i p + (G i).τ j ∨
      ∃ q < p, S q i = j ∧ A (i + 1) p ≤ A (i + 1) q + 1

theorem IsTable.aux {S S' : State G n} {A : ℕ → Fin n → ℕ} (h : IsTable G m S A) (P : ℕ)
    (hS : ∀ q : Fin n, q.val < P → S' q = S q) : ∀ i ≤ m,
    (∀ q : Fin n, q.val < P → arr G S' i q = A i q) ∧
    ∀ r q : Fin n, P ≤ r.val → q.val ≤ P → A i q ≤ arr G S' i r := by
  intro i
  induction i with
  | zero => intro _; simp [arr, h.zero]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have harr : ∀ q, arr G S' (i + 1) q
        = dep (arr G S' i) (fun q => S' q i) q + (G i).τ (S' q i) := fun _ => rfl
    constructor
    · intro q
      induction q using WellFoundedLT.induction with
      | ind q ihq =>
      intro hq
      apply le_antisymm
      · rcases dep_le_or (t := arr G S' i) (c := fun q => S' q i) q with h3 | ⟨r, h3, h4, h5⟩
        · have := h.ge i (by omega) q
          rw [harr, hS q hq]
          rw [h1 q hq] at h3
          omega
        · have hrq : r < q := by
            by_contra hcon
            rcases Nat.lt_or_ge r.val P with h6 | h6
            · have hne : r ≠ q := by rintro rfl; exact ahead_irrefl _ h4
              have h7 := h.mono i (by omega) q r (lt_of_le_of_ne (not_lt.1 hcon) hne.symm)
              unfold Ahead at h4; rw [h1 r h6, h1 q hq] at h4; omega
            · have h7 := h2 r q h6 hq.le
              unfold Ahead at h4; rw [h1 q hq] at h4; omega
          have hrP : r.val < P := by omega
          have h6 := ihq r hrq hrP
          have h7 := h.fifo i (by omega) r q hrq (by
            have := h3; simp only [hS r hrP, hS q hq] at this; exact this)
          have h8 := harr r
          rw [h3] at h8
          rw [harr]
          omega
      · rcases h.best i (by omega) q (S q i) with h3 | ⟨r, hrq, h3, h4⟩
        · have := dep_ge (t := arr G S' i) (c := fun q => S' q i) q
          rw [harr, hS q hq]
          rw [h1 q hq] at this
          omega
        · have hrP : r.val < P := by omega
          have h6 := ihq r hrq hrP
          have h7 : Ahead (arr G S' i) r q := by
            have := h.mono i (by omega) r q hrq
            unfold Ahead; rw [h1 r hrP, h1 q hq]; omega
          have h8 : S' r i = S' q i := by rw [hS r hrP, hS q hq, h3]
          have h9 := dep_lt_of_ahead (c := fun q => S' q i) h8 h7
          have h10 := harr r
          rw [h8] at h10
          rw [harr]
          omega
    · intro r q hr hq
      rw [harr]
      rcases h.best i (by omega) q (S' r i) with h3 | ⟨s, hsq, h3, h4⟩
      · have h5 := dep_ge (t := arr G S' i) (c := fun q => S' q i) r
        have h6 := h2 r q hr hq
        omega
      · have hsP : s.val < P := by omega
        have h5 : S' s i = S' r i := by rw [hS s hsP, h3]
        have h6 : Ahead (arr G S' i) s r := by
          have := h2 r s hr hsP.le
          unfold Ahead; rw [h1 s hsP]; omega
        have h7 := dep_lt_of_ahead (c := fun q => S' q i) h5 h6
        -- arrival of `s` in the next node, from the table
        have h8 : A (i + 1) s ≤ dep (arr G S' i) (fun q => S' q i) s + (G i).τ (S' s i) := by
          have key : ∀ s : Fin n, s.val < P →
              A (i + 1) s ≤ dep (arr G S' i) (fun q => S' q i) s + (G i).τ (S' s i) := by
            intro s
            induction s using WellFoundedLT.induction with
            | ind s ihs =>
            intro hsP
            rcases h.best i (by omega) s (S s i) with h3 | ⟨r, hrs, h3, h4⟩
            · have := dep_ge (t := arr G S' i) (c := fun q => S' q i) s
              rw [hS s hsP]
              rw [h1 s hsP] at this
              omega
            · have hrP : r.val < P := by omega
              have h7 : Ahead (arr G S' i) r s := by
                have := h.mono i (by omega) r s hrs
                unfold Ahead; rw [h1 r hrP, h1 s hsP]; omega
              have h8 : S' r i = S' s i := by rw [hS r hrP, hS s hsP, h3]
              have h9 := dep_lt_of_ahead (c := fun q => S' q i) h8 h7
              have h10 := ihs r hrs hrP
              rw [h8] at h10
              omega
          exact key s hsP
        rw [h5] at h8
        omega

theorem IsTable.arr_eq {S : State G n} {A : ℕ → Fin n → ℕ} (h : IsTable G m S A) {i : ℕ}
    (hi : i ≤ m) (p : Fin n) : arr G S i p = A i p :=
  (h.aux n (fun _ _ => rfl) i hi).1 p p.2

theorem IsTable.isUFR {S : State G n} {A : ℕ → Fin n → ℕ} (h : IsTable G m S A) :
    IsUFR G m S := by
  intro p alt i hi
  rw [h.arr_eq hi]
  exact (h.aux p.val (fun q hq => Function.update_of_ne (by rintro rfl; omega) _ _) i hi).2
    p p le_rfl le_rfl

/-- A table bounding the arrival times of an arbitrary state from above and below. -/
theorem arr_eq_of {S : State G n} {A : ℕ → Fin n → ℕ} (zero : ∀ p, A 0 p = 0)
    (ge : ∀ i < m, ∀ p, A i p + (G i).τ (S p i) ≤ A (i + 1) p)
    (fifo : ∀ i < m, ∀ q p, Ahead (A i) q p → S q i = S p i → A (i + 1) q < A (i + 1) p)
    (tight : ∀ i < m, ∀ p, A (i + 1) p ≤ A i p + (G i).τ (S p i) ∨
      ∃ q, Ahead (A i) q p ∧ S q i = S p i ∧ A (i + 1) p ≤ A (i + 1) q + 1) :
    ∀ i ≤ m, arr G S i = A i := by
  intro i
  induction i with
  | zero => intro _; funext p; simp [arr, zero]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have key : ∀ N, ∀ p : Fin n, A i p * n + p.val < N → arr G S (i + 1) p = A (i + 1) p := by
      intro N
      induction N with
      | zero => intro p hp; omega
      | succ N ihN =>
        intro p hp
        have hlt : ∀ q, Ahead (A i) q p → A i q * n + q.val < N := by
          intro q hq
          have h2 := q.2
          rcases hq with hq | ⟨hq, hq'⟩
          · have : (A i q + 1) * n ≤ A i p * n := Nat.mul_le_mul_right _ hq
            rw [Nat.add_mul] at this
            omega
          · rw [hq]; omega
        have harr : ∀ q, arr G S (i + 1) q
          = dep (A i) (fun q => S q i) q + (G i).τ (S q i) := by intro q; rw [← h1]; rfl
        apply le_antisymm
        · rcases dep_le_or (t := A i) (c := fun q => S q i) p with h3 | ⟨r, h3, h4, h5⟩
          · have := ge i (by omega) p
            rw [harr]; omega
          · have h6 := ihN r (hlt r h4)
            have h7 := fifo i (by omega) r p h4 h3
            rw [harr, h3] at h6
            rw [harr]; omega
        · rcases tight i (by omega) p with h3 | ⟨r, h3, h4, h5⟩
          · have := dep_ge (t := A i) (c := fun q => S q i) p
            rw [harr]; omega
          · have h6 := ihN r (hlt r h3)
            have h7 := dep_lt_of_ahead (c := fun q => S q i) h4 h3
            rw [harr, h4] at h6
            rw [harr]; omega
    funext p
    exact key _ p (Nat.lt_succ_self _)

/-! ### Three layers -/

/-- 23 edges per layer. Layer 0: all of length 1. Layer 1: 14 of length 1, 9 of length 3.
Layer 2: 10 of length 1, 13 of length 3. -/
def G3 (i : ℕ) : Layer where
  width := 23
  τ e := if i = 1 then (if e.val < 14 then 1 else 3) else
    if i = 2 then (if e.val < 10 then 1 else 3) else 1
  pos e := by split_ifs <;> omega

/-- The equilibrium only uses the edges of length 1. -/
def S3 : State G3 71 := fun p i =>
  if i = 0 then ⟨p.val % 23, Nat.mod_lt _ (by norm_num)⟩ else
  if i = 1 then ⟨p.val % 14, (Nat.mod_lt _ (by norm_num)).trans (by decide : 14 < 23)⟩ else
  ⟨p.val % 10, (Nat.mod_lt _ (by norm_num)).trans (by decide : 10 < 23)⟩

def A3 (i : ℕ) (p : Fin 71) : ℕ :=
  match i with
  | 0 => 0
  | 1 => 1 + p.val / 23
  | 2 => 2 + p.val / 14
  | _ => 3 + p.val / 10

theorem table3 : IsTable G3 3 S3 A3 where
  zero _ := rfl
  mono := by decide +kernel
  ge := by decide +kernel
  fifo := by decide +kernel
  best := by decide +kernel

/-- The route and the starting wave of a packet in the fast schedule: 10 routes carry 5 packets
each, 4 routes carry 3, and 9 routes carry 1. -/
def route3 (p : Fin 71) : Fin 23 × ℕ :=
  if p.val < 50 then (⟨p.val % 10, by omega⟩, p.val / 10) else
  if p.val < 62 then (⟨10 + (p.val - 50) % 4, by omega⟩, (p.val - 50) / 4) else
  (⟨p.val - 48, by omega⟩, 0)

def O3 : State G3 71 := fun p _ => (route3 p).1

def B3 (i : ℕ) (p : Fin 71) : ℕ :=
  match i with
  | 0 => 0
  | 1 => (route3 p).2 + 1
  | 2 => (route3 p).2 + 1 + (G3 1).τ (route3 p).1
  | _ => (route3 p).2 + 1 + (G3 1).τ (route3 p).1 + (G3 2).τ (route3 p).1

theorem arrO3 : arr G3 O3 3 = B3 3 :=
  arr_eq_of (m := 3) (A := B3) (fun _ => rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 3 le_rfl

/-- A three-layer network with 71 packets, an equilibrium with makespan 10 and a state with
makespan 7. -/
theorem three_layers_attained :
    IsUFR G3 3 S3 ∧ makespan G3 3 S3 = 10 ∧ makespan G3 3 O3 = 7 := by
  refine ⟨table3.isUFR, ?_, ?_⟩
  · have : arr G3 S3 3 = A3 3 := funext fun p => table3.arr_eq le_rfl p
    rw [makespan, this]; decide +kernel
  · rw [makespan, arrO3]; decide +kernel

/-! ### Two layers -/

/-- 5 edges per layer. Layer 0: all of length 1. Layer 1: 2 of length 1, 3 of length 4. -/
def G2 (i : ℕ) : Layer where
  width := 5
  τ e := if i = 1 then (if e.val < 2 then 1 else 4) else 1
  pos e := by split_ifs <;> omega

def S2 : State G2 11 := fun p i =>
  if i = 0 then ⟨p.val % 5, Nat.mod_lt _ (by norm_num)⟩ else
  ⟨p.val % 2, (Nat.mod_lt _ (by norm_num)).trans (by decide : 2 < 5)⟩

def A2 (i : ℕ) (p : Fin 11) : ℕ :=
  match i with
  | 0 => 0
  | 1 => 1 + p.val / 5
  | _ => 2 + p.val / 2

theorem table2 : IsTable G2 2 S2 A2 where
  zero _ := rfl
  mono := by decide +kernel
  ge := by decide +kernel
  fifo := by decide +kernel
  best := by decide +kernel

def route2 (p : Fin 11) : Fin 5 × ℕ :=
  if p.val < 8 then (⟨p.val % 2, by omega⟩, p.val / 2) else (⟨p.val - 6, by omega⟩, 0)

def O2 : State G2 11 := fun p _ => (route2 p).1

def B2 (i : ℕ) (p : Fin 11) : ℕ :=
  match i with
  | 0 => 0
  | 1 => (route2 p).2 + 1
  | _ => (route2 p).2 + 1 + (G2 1).τ (route2 p).1

theorem arrO2 : arr G2 O2 2 = B2 2 :=
  arr_eq_of (m := 2) (A := B2) (fun _ => rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 2 le_rfl

/-- A two-layer network with 11 packets, an equilibrium with makespan 7 and a state with
makespan 5. -/
theorem two_layers_attained :
    IsUFR G2 2 S2 ∧ makespan G2 2 S2 = 7 ∧ makespan G2 2 O2 = 5 := by
  refine ⟨table2.isUFR, ?_, ?_⟩
  · have : arr G2 S2 2 = A2 2 := funext fun p => table2.arr_eq le_rfl p
    rw [makespan, this]; decide +kernel
  · rw [makespan, arrO2]; decide +kernel

end Traffic
