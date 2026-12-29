import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FIFO packet routing on layered networks (linear multigraphs)

The model of Schmand, Schürenberg and Strehler, *On the Price of Anarchy in Packet Routing Games
with FIFO*, arXiv:2502.04811. Nodes `v₀, …, v_m`; layer `i` is a bundle of parallel edges from
`v_i` to `v_{i+1}`. An edge releases one packet per time step from a FIFO queue (ties at the queue
go to the smaller player index), and then takes `τ e ≥ 1` time steps.
All `n` packets start at `v₀` at time `0`.
-/

namespace Traffic

/-- A bundle of parallel unit-capacity edges with positive integer transit times. -/
structure Layer where
  width : ℕ
  τ : Fin width → ℕ
  pos : ∀ e, 1 ≤ τ e

/-- `q` is ahead of `p` at a queue: earlier arrival, ties by player index. -/
def Ahead {n : ℕ} (t : Fin n → ℕ) (q p : Fin n) : Prop :=
  t q < t p ∨ (t q = t p ∧ q < p)

instance {n : ℕ} (t : Fin n → ℕ) (q p : Fin n) : Decidable (Ahead t q p) := by
  unfold Ahead; infer_instance

/-- Players on the same edge as `p` that are `p` itself or ahead of `p`. -/
def upTo {n : ℕ} {E : Type} [DecidableEq E] (t : Fin n → ℕ) (c : Fin n → E) (p : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun q => c q = c p ∧ (q = p ∨ Ahead t q p)

/-- Players on the edge of `p`, not ahead of `q`, but ahead of `p`. -/
def between {n : ℕ} {E : Type} [DecidableEq E] (t : Fin n → ℕ) (c : Fin n → E) (q p : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun r => c r = c p ∧ (r = q ∨ Ahead t q r) ∧ Ahead t r p

/-- The time at which `p` leaves the FIFO queue of its edge, when the players reach the queues at
times `t` and choose the edges `c` (closed form of the Lindley recursion; `dep_ge`,
`dep_lt_of_ahead` and `dep_le_or` below show that it is the FIFO unit-capacity discipline). -/
def dep {n : ℕ} {E : Type} [DecidableEq E] (t : Fin n → ℕ) (c : Fin n → E) (p : Fin n) : ℕ :=
  (upTo t c p).sup fun q => t q + (between t c q p).card

/-- A state: every player picks one edge in every layer. -/
abbrev State (G : ℕ → Layer) (n : ℕ) := Fin n → (i : ℕ) → Fin (G i).width

/-- `arr G S i p`: the arrival time of `p` at node `v_i`. -/
def arr (G : ℕ → Layer) {n : ℕ} (S : State G n) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | i + 1, p => dep (arr G S i) (fun q => S q i) p + (G i).τ (S p i)

/-- Makespan on the first `m` layers. -/
def makespan (G : ℕ → Layer) {n : ℕ} (m : ℕ) (S : State G n) : ℕ :=
  Finset.univ.sup (arr G S m)

/-- Uniformly fastest route equilibrium on the first `m` layers: no player can reach any node
earlier by switching alone to another route. -/
def IsUFR (G : ℕ → Layer) {n : ℕ} (m : ℕ) (S : State G n) : Prop :=
  ∀ (p : Fin n) (alt : (i : ℕ) → Fin (G i).width) (i : ℕ), i ≤ m →
    arr G S i p ≤ arr G (Function.update S p alt) i p

section Queue
variable {n : ℕ} {E : Type} [DecidableEq E] {t : Fin n → ℕ} {c : Fin n → E}

theorem Ahead.trans {a b d : Fin n} (h : Ahead t a b) (h' : Ahead t b d) : Ahead t a d := by
  unfold Ahead at *; omega

theorem ahead_irrefl (a : Fin n) : ¬ Ahead t a a := by unfold Ahead; omega

theorem ahead_tri (a b : Fin n) : a = b ∨ Ahead t a b ∨ Ahead t b a := by
  unfold Ahead; omega

/-- A packet does not leave before it arrives. -/
theorem dep_ge (p : Fin n) : t p ≤ dep t c p := by
  have : p ∈ upTo t c p := by simp [upTo]
  have h := Finset.le_sup (f := fun q => t q + (between t c q p).card) this
  exact le_trans (Nat.le_add_right _ _) h

/-- One packet per time step, in FIFO order. -/
theorem dep_lt_of_ahead {q p : Fin n} (hc : c q = c p) (h : Ahead t q p) :
    dep t c q < dep t c p := by
  have hne : (upTo t c q).Nonempty := ⟨q, by simp [upTo]⟩
  obtain ⟨a, ha, hs⟩ := Finset.exists_mem_eq_sup _ hne (fun a => t a + (between t c a q).card)
  have ha' : a ∈ upTo t c p := by
    simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨ha.1.trans hc, Or.inr ?_⟩
    rcases ha.2 with rfl | h1
    · exact h
    · exact h1.trans h
  have h2 := Finset.le_sup (f := fun a => t a + (between t c a p).card) ha'
  have h3 : (between t c a q).card < (between t c a p).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨q, ?_, ?_⟩
      · simp only [between, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨hc, ha.2.imp Eq.symm id, h⟩
      · simp only [between, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => ahead_irrefl q h.2
    · intro r hr
      simp only [between, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨hr.1.trans hc, hr.2.1, hr.2.2.trans h⟩
  change (upTo t c q).sup _ < (upTo t c p).sup _
  rw [hs]
  omega

/-- The queue never idles: a packet leaves on arrival or right after a packet ahead of it. -/
theorem dep_le_or (p : Fin n) :
    dep t c p ≤ t p ∨ ∃ q, c q = c p ∧ Ahead t q p ∧ dep t c p ≤ dep t c q + 1 := by
  have hne : (upTo t c p).Nonempty := ⟨p, by simp [upTo]⟩
  obtain ⟨a, ha, hs⟩ := Finset.exists_mem_eq_sup _ hne (fun a => t a + (between t c a p).card)
  change dep t c p = _ at hs
  simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases ha.2 with rfl | hap
  · left
    have : between t c a a = ∅ := by
      ext r
      simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨_, h1, h2⟩
      rcases h1 with rfl | h1
      · exact ahead_irrefl _ h2
      · exact ahead_irrefl _ (h1.trans h2)
    rw [hs, this]; simp
  · right
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun r => c r = c p ∧ Ahead t r p) (fun r => toLex (t r, r))
      ⟨a, by simp [ha.1, hap]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hmax
    refine ⟨q, hq.1, hq.2, ?_⟩
    have key : ∀ r, c r = c p → Ahead t r p → r = q ∨ Ahead t r q := by
      intro r h1 h2
      have h3 := hmax r ⟨h1, h2⟩
      rw [Prod.Lex.toLex_le_toLex] at h3
      simp only at h3
      unfold Ahead
      omega
    have ha' : a ∈ upTo t c q := by
      simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha.1.trans hq.1.symm, key a ha.1 hap⟩
    have h2 := Finset.le_sup (f := fun a => t a + (between t c a q).card) ha'
    have h3 : (between t c a p).card ≤ (between t c a q).card + 1 := by
      rw [← Finset.card_singleton q]
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro r hr
      simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton] at hr ⊢
      rcases key r hr.1 hr.2.2 with h | h
      · exact Or.inr h
      · exact Or.inl ⟨hr.1.trans hq.1.symm, hr.2.1, h⟩
    change _ ≤ dep t c q at h2
    rw [hs]
    omega

/-- The departure time only depends on the choices of the player and of those ahead of it. -/
theorem dep_congr {c' : Fin n → E} (p : Fin n) (hp : c' p = c p)
    (h : ∀ q, Ahead t q p → c' q = c q) : dep t c' p = dep t c p := by
  have h1 : upTo t c' p = upTo t c p := by
    ext q
    simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b⟩
      refine ⟨?_, b⟩
      rcases b with rfl | b
      · rfl
      · rw [← h q b, a, hp]
    · rintro ⟨a, b⟩
      refine ⟨?_, b⟩
      rcases b with rfl | b
      · rfl
      · rw [h q b, a, hp]
  have h2 : ∀ q, between t c' q p = between t c q p := by
    intro q
    ext r
    simp only [between, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨by rw [← h r d, a, hp], b, d⟩
    · rintro ⟨a, b, d⟩; exact ⟨by rw [h r d, a, hp], b, d⟩
  unfold dep
  rw [h1]
  simp only [h2]

end Queue

section Equilibrium
variable {G : ℕ → Layer} {n m : ℕ} {S : State G n}

/-- Arrival times at `v_i` only depend on the choices in the layers before `v_i`. -/
theorem arr_congr {S' : State G n} (i : ℕ) (h : ∀ p, ∀ j < i, S' p j = S p j) :
    arr G S' i = arr G S i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih fun p j hj => h p j (by omega)
    have h2 : (fun q => S' q i) = fun q => S q i := funext fun q => h q i (by omega)
    funext p
    simp only [arr, h1, h2, h p i (by omega)]

theorem le_arr (i : ℕ) (p : Fin n) : i ≤ arr G S i p := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 := dep_ge (t := arr G S i) (c := fun q => S q i) p
    have h2 := (G i).pos (S p i)
    simp only [arr]; omega

/-- What an equilibrium says about one layer: switching to edge `j` there does not pay. -/
theorem IsUFR.layer (h : IsUFR G m S) {i : ℕ} (hi : i < m) (p : Fin n) (j : Fin (G i).width) :
    arr G S (i + 1) p ≤
      dep (arr G S i) (Function.update (fun q => S q i) p j) p + (G i).τ j := by
  have h1 := h p (Function.update (S p) i j) (i + 1) (by omega)
  have h2 : arr G (Function.update S p (Function.update (S p) i j)) i = arr G S i := by
    apply arr_congr
    intro q l hl
    by_cases hq : q = p
    · subst hq; simp [Function.update_of_ne (Nat.ne_of_lt hl)]
    · simp [Function.update_of_ne hq]
  have h3 : (fun q => (Function.update S p (Function.update (S p) i j)) q i)
      = Function.update (fun q => S q i) p j := by
    funext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [Function.update_of_ne hq]
  calc arr G S (i + 1) p ≤ _ := h1
    _ = _ := by
      change dep _ _ p + (G i).τ _ = _
      rw [h2, h3]
      simp

/-- In an equilibrium the players reach every node in the order of their indices. -/
theorem IsUFR.mono (h : IsUFR G m S) : ∀ i ≤ m, Monotone (arr G S i) := by
  intro i
  induction i with
  | zero => intro _ a b _; exact le_rfl
  | succ i ih =>
    intro hi p p' hpp
    have hm := ih (by omega)
    rcases hpp.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hah : Ahead (arr G S i) p p' := by
      have := hm hpp; unfold Ahead; omega
    refine (h.layer (by omega) p (S p' i)).trans ?_
    simp only [arr]
    refine Nat.add_le_add_right ?_ _
    apply Finset.sup_le
    intro q hq
    simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at hq
    rcases hq.2 with rfl | hq2
    · have h0 : between (arr G S i) (Function.update (fun q => S q i) q (S p' i)) q q = ∅ := by
        ext r
        simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨_, h1, h2⟩
        rcases h1 with rfl | h1
        · exact ahead_irrefl _ h2
        · exact ahead_irrefl _ (h1.trans h2)
      rw [h0]
      exact (hm hpp).trans (dep_ge p')
    · have hne : q ≠ p := by rintro rfl; exact ahead_irrefl _ hq2
      have hq1 : S q i = S p' i := by simpa [Function.update_of_ne hne] using hq.1
      have hmem : q ∈ upTo (arr G S i) (fun q => S q i) p' := by
        simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq1, Or.inr (hq2.trans hah)⟩
      refine le_trans ?_ (Finset.le_sup
        (f := fun q => arr G S i q + (between (arr G S i) (fun q => S q i) q p').card) hmem)
      refine Nat.add_le_add_left (Finset.card_le_card ?_) _
      intro r hr
      simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        at hr ⊢
      have hrp : r ≠ p := by rintro rfl; exact ahead_irrefl _ hr.2.2
      exact ⟨by simpa [Function.update_of_ne hrp] using hr.1, hr.2.1, hr.2.2.trans hah⟩

/-- The number of edges of a layer with transit time at most `u`. -/
def Layer.count (l : Layer) (u : ℕ) : ℕ := (Finset.univ.filter fun e => l.τ e ≤ u).card

theorem Layer.count_mono (l : Layer) : Monotone l.count := by
  intro a b hab
  apply Finset.card_le_card
  intro e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem Layer.count_zero (l : Layer) : l.count 0 = 0 := by
  simp only [Layer.count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_const]
  intro e; have := l.pos e; omega

/-- If the players before `p` reach `v_{i+1}` by time `L`, fewer of them exactly at time `L` than
there are edges that would bring `p` there in time, then `p` is there by time `L`. -/
theorem IsUFR.arr_le (h : IsUFR G m S) {i : ℕ} (hi : i < m) (p : Fin n) (L : ℕ)
    (hle : ∀ q < p, arr G S (i + 1) q ≤ L)
    (hcount : (Finset.univ.filter fun q => q < p ∧ arr G S (i + 1) q = L).card
      < (G i).count (L - arr G S i p)) :
    arr G S (i + 1) p ≤ L := by
  classical
  have hm := h.mono i (by omega)
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ Finset.univ.filter (fun e => (G i).τ e ≤ L - arr G S i p),
      j ∉ (Finset.univ.filter fun q => q < p ∧ arr G S (i + 1) q = L).image fun q => S q i := by
    by_contra hcon
    push Not at hcon
    exact absurd ((Finset.card_le_card hcon).trans Finset.card_image_le) (not_le.2 hcount)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and] at hj'
  have hpos := (G i).pos j
  refine (h.layer hi p j).trans ?_
  rcases dep_le_or (t := arr G S i) (c := Function.update (fun q => S q i) p j) p with h1 | h1
  · omega
  · obtain ⟨q, hq1, hq2, hq3⟩ := h1
    have hne : q ≠ p := by rintro rfl; exact ahead_irrefl _ hq2
    have hqj : S q i = j := by simpa [Function.update_of_ne hne] using hq1
    have hqp : q < p := by
      by_contra hcon
      have := hm (not_lt.1 hcon)
      unfold Ahead at hq2; omega
    have hd : dep (arr G S i) (Function.update (fun q => S q i) p j) q
        = dep (arr G S i) (fun q => S q i) q := by
      apply dep_congr
      · simp [Function.update_of_ne hne]
      · intro r hr
        have : r ≠ p := by rintro rfl; exact ahead_irrefl _ (hr.trans hq2)
        simp [Function.update_of_ne this]
    have h4 := hle q hqp
    have h5 : arr G S (i + 1) q ≠ L := fun h => hj' q ⟨hqp, h⟩ hqj
    have h6 : arr G S (i + 1) q = dep (arr G S i) (fun q => S q i) q + (G i).τ j := by
      simp only [arr, hqj]
    rw [hd] at hq3
    omega

end Equilibrium
end Traffic
