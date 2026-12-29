import Traffic.Instances
import Traffic.PoA
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integer capacities and zero transit times

Here an edge `e` releases up to `cap e ≥ 1` packets per time step, and transit times may be zero.
Everything is reduced to the unit-capacity model of `Traffic.Model`: every edge is split into
`cap e` copies, which the packets use in turn, and a constant `s` is added to all transit times.
The reduction shifts every arrival time at `v_i` by exactly `s * i` and preserves equilibria.
-/

namespace Traffic

/-- A bundle of parallel edges with capacities; transit times may be zero. -/
structure CLayer where
  width : ℕ
  τ : Fin width → ℕ
  cap : Fin width → ℕ
  cap_pos : ∀ e, 1 ≤ cap e

/-! ### One queue with capacity -/

section Queue
variable {n : ℕ} {E E' : Type} [DecidableEq E] [DecidableEq E'] {t : Fin n → ℕ} {c : Fin n → E}
  {ν : ℕ}

/-- The players ahead of `p` on the edge of `p`. -/
def before (t : Fin n → ℕ) (c : Fin n → E) (p : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun q => c q = c p ∧ Ahead t q p

/-- The position of `p` in the queue order of its edge, counted from `0`. -/
def pos (t : Fin n → ℕ) (c : Fin n → E) (p : Fin n) : ℕ := (before t c p).card

/-- The time at which `p` leaves the FIFO queue of its edge if up to `ν` packets leave per time
step. For `ν = 1` this is `dep`. The lemmas `cdep_ge`, `cdep_mono`, `cdep_card_le` and `cdep_le_or`
show that it is the FIFO discipline with capacity `ν`. -/
def cdep (t : Fin n → ℕ) (c : Fin n → E) (ν : ℕ) (p : Fin n) : ℕ :=
  (upTo t c p).sup fun q => t q + (between t c q p).card / ν

theorem cdep_one (p : Fin n) : cdep t c 1 p = dep t c p := by simp [cdep, dep]

theorem mem_before {q p : Fin n} : q ∈ before t c p ↔ c q = c p ∧ Ahead t q p := by
  simp [before]

theorem mem_upTo {q p : Fin n} : q ∈ upTo t c p ↔ c q = c p ∧ (q = p ∨ Ahead t q p) := by
  simp [upTo]

theorem pos_lt {q p : Fin n} (hc : c q = c p) (h : Ahead t q p) : pos t c q < pos t c p := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨q, mem_before.2 ⟨hc, h⟩, fun h' => ahead_irrefl q (mem_before.1 h').2⟩
  · intro r hr
    rw [mem_before] at hr ⊢
    exact ⟨hr.1.trans hc, hr.2.trans h⟩

theorem ahead_of_pos_lt {q p : Fin n} (hc : c q = c p) (h : pos t c q < pos t c p) :
    Ahead t q p := by
  rcases ahead_tri (t := t) q p with rfl | h1 | h1
  · omega
  · exact h1
  · have := pos_lt hc.symm h1; omega

theorem eq_of_pos_eq {q p : Fin n} (hc : c q = c p) (h : pos t c q = pos t c p) : q = p := by
  rcases ahead_tri (t := t) q p with h1 | h1 | h1
  · exact h1
  · have := pos_lt hc h1; omega
  · have := pos_lt hc.symm h1; omega

/-- Every earlier position is taken by exactly one player. -/
theorem exists_pos {p : Fin n} {x : ℕ} (hx : x < pos t c p) :
    ∃ q, c q = c p ∧ Ahead t q p ∧ pos t c q = x := by
  have h1 : (before t c p).image (pos t c) = Finset.range (pos t c p) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      rw [mem_before] at hq
      exact Finset.mem_range.2 (pos_lt hq.1 hq.2)
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      · rfl
      · intro a ha b hb hab
        have ha' := mem_before.1 ha
        have hb' := mem_before.1 hb
        exact eq_of_pos_eq (ha'.1.trans hb'.1.symm) hab
  obtain ⟨q, hq, h2⟩ := Finset.mem_image.1 (h1 ▸ Finset.mem_range.2 hx)
  rw [mem_before] at hq
  exact ⟨q, hq.1, hq.2, h2⟩

theorem card_between {q p : Fin n} (h : q ∈ upTo t c p) :
    (between t c q p).card = pos t c p - pos t c q := by
  rw [mem_upTo] at h
  have h1 : between t c q p = before t c p \ before t c q := by
    ext r
    simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_before]
    have h2 := ahead_tri (t := t) r q
    constructor
    · rintro ⟨h3, h4, h5⟩
      refine ⟨⟨h3, h5⟩, fun h6 => ?_⟩
      rcases h4 with rfl | h4
      · exact ahead_irrefl _ h6.2
      · exact ahead_irrefl _ (h4.trans h6.2)
    · rintro ⟨⟨h3, h5⟩, h6⟩
      refine ⟨h3, ?_, h5⟩
      rcases h2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact absurd ⟨h3.trans h.1.symm, h2⟩ h6
      · exact Or.inr h2
  rw [h1, Finset.card_sdiff_of_subset]
  · rfl
  · intro r hr
    rw [mem_before] at hr ⊢
    refine ⟨hr.1.trans h.1, ?_⟩
    rcases h.2 with rfl | h2
    · exact hr.2
    · exact hr.2.trans h2

theorem pos_le_of_mem {q p : Fin n} (h : q ∈ upTo t c p) : pos t c q ≤ pos t c p := by
  rw [mem_upTo] at h
  rcases h.2 with rfl | h2
  · exact le_rfl
  · exact (pos_lt h.1 h2).le

theorem le_cdep {q p : Fin n} (h : q ∈ upTo t c p) :
    t q + (pos t c p - pos t c q) / ν ≤ cdep t c ν p := by
  rw [← card_between h]
  exact Finset.le_sup (f := fun q => t q + (between t c q p).card / ν) h

theorem exists_cdep (p : Fin n) :
    ∃ q ∈ upTo t c p, cdep t c ν p = t q + (pos t c p - pos t c q) / ν := by
  have hne : (upTo t c p).Nonempty := ⟨p, by simp [upTo]⟩
  obtain ⟨a, ha, hs⟩ := Finset.exists_mem_eq_sup _ hne
    (fun q => t q + (between t c q p).card / ν)
  exact ⟨a, ha, by rw [← card_between ha]; exact hs⟩

/-- A packet does not leave before it arrives. -/
theorem cdep_ge (p : Fin n) : t p ≤ cdep t c ν p := by
  have := le_cdep (ν := ν) (t := t) (c := c) (mem_upTo.2 ⟨rfl, Or.inl rfl⟩ : p ∈ upTo t c p)
  exact (Nat.le_add_right _ _).trans this

/-- Packets leave in FIFO order. -/
theorem cdep_mono {q p : Fin n} (hc : c q = c p) (h : Ahead t q p) :
    cdep t c ν q ≤ cdep t c ν p := by
  obtain ⟨a, ha, hs⟩ := exists_cdep (ν := ν) (t := t) (c := c) q
  have ha' : a ∈ upTo t c p := by
    rw [mem_upTo] at ha ⊢
    refine ⟨ha.1.trans hc, Or.inr ?_⟩
    rcases ha.2 with rfl | h1
    · exact h
    · exact h1.trans h
  have h1 := le_cdep (ν := ν) ha'
  have h2 := pos_lt hc h
  have h3 : (pos t c q - pos t c a) / ν ≤ (pos t c p - pos t c a) / ν :=
    Nat.div_le_div_right (by omega)
  omega

/-- The queue never idles: a packet leaves on arrival, or at most one step after each of the `ν`
packets directly ahead of it. -/
theorem cdep_le_or (hν : 1 ≤ ν) (p : Fin n) :
    cdep t c ν p ≤ t p ∨ (ν ≤ pos t c p ∧ ∀ q, c q = c p → Ahead t q p →
      pos t c p ≤ pos t c q + ν → cdep t c ν p ≤ cdep t c ν q + 1) := by
  obtain ⟨a, ha, hs⟩ := exists_cdep (ν := ν) (t := t) (c := c) p
  have hap := pos_le_of_mem ha
  have hta : t a ≤ t p := by
    rw [mem_upTo] at ha
    rcases ha.2 with rfl | h
    · exact le_rfl
    · unfold Ahead at h; omega
  rcases Nat.lt_or_ge (pos t c p - pos t c a) ν with h | h
  · left; rw [hs, Nat.div_eq_of_lt h]; omega
  · right
    refine ⟨by omega, fun q hq hqp hpos => ?_⟩
    have haq : a ∈ upTo t c q := by
      rw [mem_upTo] at ha ⊢
      have hc := ha.1.trans hq.symm
      refine ⟨hc, ?_⟩
      rcases (show pos t c a ≤ pos t c q by omega).eq_or_lt with h1 | h1
      · exact Or.inl (eq_of_pos_eq hc h1)
      · exact Or.inr (ahead_of_pos_lt hc h1)
    have h1 := le_cdep (ν := ν) haq
    have h2 : (pos t c p - pos t c a) / ν ≤ (pos t c q - pos t c a) / ν + 1 := by
      rw [← Nat.add_div_right _ (by omega)]
      exact Nat.div_le_div_right (by omega)
    omega

/-- A packet leaves later than the packet `ν` places ahead of it. -/
theorem cdep_lt_of_far (hν : 1 ≤ ν) {q p : Fin n} (hc : c q = c p)
    (h : pos t c q + ν ≤ pos t c p) : cdep t c ν q < cdep t c ν p := by
  obtain ⟨a, ha, hs⟩ := exists_cdep (ν := ν) (t := t) (c := c) q
  have hqp : Ahead t q p := ahead_of_pos_lt hc (by omega)
  have ha' : a ∈ upTo t c p := by
    rw [mem_upTo] at ha ⊢
    refine ⟨ha.1.trans hc, Or.inr ?_⟩
    rcases ha.2 with rfl | h1
    · exact hqp
    · exact h1.trans hqp
  have h1 := le_cdep (ν := ν) ha'
  have h2 := pos_le_of_mem ha
  have h3 : (pos t c q - pos t c a) / ν + 1 ≤ (pos t c p - pos t c a) / ν := by
    rw [← Nat.add_div_right _ (by omega)]
    exact Nat.div_le_div_right (by omega)
  omega

/-- At most `ν` packets leave an edge in one time step. -/
theorem cdep_card_le (hν : 1 ≤ ν) (e : E) (s : ℕ) :
    (Finset.univ.filter fun p => c p = e ∧ cdep t c ν p = s).card ≤ ν := by
  classical
  rcases (Finset.univ.filter fun p => c p = e ∧ cdep t c ν p = s).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (pos t c) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmin
  have h1 : (Finset.univ.filter fun p => c p = e ∧ cdep t c ν p = s).card
      ≤ (Finset.Ico (pos t c a) (pos t c a + ν)).card := by
    apply Finset.card_le_card_of_injOn (pos t c)
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp only [Finset.coe_Ico, Set.mem_Ico]
      refine ⟨hmin p hp, ?_⟩
      by_contra hcon
      have := cdep_lt_of_far hν (ha.1.trans hp.1.symm) (not_lt.1 hcon)
      omega
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      exact eq_of_pos_eq (hp.1.trans hq.1.symm) hpq
  simpa using h1

theorem before_congr {c' : Fin n → E} (p : Fin n) (hp : c' p = c p)
    (h : ∀ q, Ahead t q p → c' q = c q) : before t c' p = before t c p := by
  ext q
  simp only [mem_before]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by rw [← h q b, a, hp], b⟩
  · rintro ⟨a, b⟩; exact ⟨by rw [h q b, a, hp], b⟩

/-- The departure time only depends on the choices of the player and of those ahead of it. -/
theorem cdep_congr {c' : Fin n → E} (p : Fin n) (hp : c' p = c p)
    (h : ∀ q, Ahead t q p → c' q = c q) : cdep t c' ν p = cdep t c ν p := by
  have key : ∀ (c₁ c₂ : Fin n → E), c₁ p = c₂ p → (∀ q, Ahead t q p → c₁ q = c₂ q) →
      cdep t c₁ ν p ≤ cdep t c₂ ν p := by
    intro c₁ c₂ hp h
    obtain ⟨a, ha, hs⟩ := exists_cdep (ν := ν) (t := t) (c := c₁) p
    have h1 : pos t c₁ p = pos t c₂ p := by unfold pos; rw [before_congr p hp h]
    rw [mem_upTo] at ha
    have h2 : pos t c₁ a = pos t c₂ a := by
      rcases ha.2 with rfl | h3
      · exact h1
      · unfold pos; rw [before_congr a (h a h3) fun q hq => h q (hq.trans h3)]
    have h3 : a ∈ upTo t c₂ p := by
      rw [mem_upTo]
      refine ⟨?_, ha.2⟩
      rcases ha.2 with rfl | h3
      · rfl
      · rw [← h a h3, ha.1, hp]
    rw [hs, h1, h2]
    exact le_cdep h3
  exact le_antisymm (key c' c hp h) (key c c' hp.symm fun q hq => (h q hq).symm)

/-- Adding a constant to all arrival times adds it to all departure times. -/
theorem cdep_shift (a : ℕ) (p : Fin n) : cdep (fun q => t q + a) c ν p = cdep t c ν p + a := by
  have hA : ∀ q r, Ahead (fun q => t q + a) q r ↔ Ahead t q r := by
    intro q r; unfold Ahead; dsimp only; omega
  have hb : ∀ r, pos (fun q => t q + a) c r = pos t c r := by
    intro r; unfold pos before; simp only [hA]
  have hu : upTo (fun q => t q + a) c p = upTo t c p := by unfold upTo; simp only [hA]
  apply le_antisymm
  · obtain ⟨q, hq, hs⟩ := exists_cdep (ν := ν) (t := fun q => t q + a) (c := c) p
    rw [hu] at hq
    have := le_cdep (ν := ν) hq
    rw [hs, hb, hb]; omega
  · obtain ⟨q, hq, hs⟩ := exists_cdep (ν := ν) (t := t) (c := c) p
    have := le_cdep (ν := ν) (hu ▸ hq)
    rw [hb, hb] at this
    omega

/-- Splitting an edge of capacity `ν` into copies that are used in turn keeps all departure
times. Here `c'` names the copies: two players share a copy if they share the edge and their queue
positions agree modulo the capacity. -/
theorem dep_split {cap : E → ℕ} (hcap : ∀ e, 1 ≤ cap e) {c' : Fin n → E'}
    (hc' : ∀ q p, c' q = c' p ↔ c q = c p ∧ pos t c q % cap (c p) = pos t c p % cap (c p))
    (p : Fin n) : dep t c' p = cdep t c (cap (c p)) p := by
  set ν := cap (c p) with hν
  have hν1 : 1 ≤ ν := hcap _
  apply le_antisymm
  · -- strong induction along the queue
    have key : ∀ N, ∀ r, c r = c p → pos t c r = N → dep t c' r ≤ cdep t c ν r := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
      intro r hr hN
      rcases dep_le_or (t := t) (c := c') r with h | ⟨q, h1, h2, h3⟩
      · exact h.trans (cdep_ge r)
      · obtain ⟨h4, h5⟩ := (hc' q r).1 h1
        have h6 := pos_lt h4 h2
        have h7 := ih (pos t c q) (by omega) q (h4.trans hr) rfl
        rw [hr, ← hν] at h5
        have h8 : pos t c q + ν ≤ pos t c r := by
          have := (Nat.modEq_iff_dvd' h6.le).1 h5
          have := Nat.le_of_dvd (by omega) this
          omega
        have := cdep_lt_of_far hν1 h4 h8
        omega
    exact key _ p rfl rfl
  · have key : ∀ N, ∀ r, c r = c p → pos t c r = N → cdep t c ν r ≤ dep t c' r := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
      intro r hr hN
      rcases cdep_le_or (t := t) (c := c) hν1 r with h | ⟨h1, h2⟩
      · exact h.trans (dep_ge r)
      · obtain ⟨q, h3, h4, h5⟩ := exists_pos (t := t) (c := c) (p := r) (x := pos t c r - ν)
          (by omega)
        have h6 := h2 q h3 h4 (by omega)
        have h7 := ih (pos t c q) (by omega) q (h3.trans hr) rfl
        have h8 : c' q = c' r := by
          rw [hc']
          refine ⟨h3, ?_⟩
          rw [hr, ← hν, h5]
          exact (Nat.mod_eq_sub_mod h1).symm
        have := dep_lt_of_ahead h8 h4
        omega
    exact key _ p rfl rfl

end Queue

/-! ### The game with capacities -/

/-- A state: every player picks one edge in every layer. -/
abbrev CState (C : ℕ → CLayer) (n : ℕ) := Fin n → (i : ℕ) → Fin (C i).width

/-- The arrival time of `p` at node `v_i`. -/
def carr (C : ℕ → CLayer) {n : ℕ} (S : CState C n) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | i + 1, p =>
    cdep (carr C S i) (fun q => S q i) ((C i).cap (S p i)) p + (C i).τ (S p i)

def cmakespan (C : ℕ → CLayer) {n : ℕ} (m : ℕ) (S : CState C n) : ℕ :=
  Finset.univ.sup (carr C S m)

/-- Uniformly fastest route equilibrium, as `IsUFR`. -/
def CIsUFR (C : ℕ → CLayer) {n : ℕ} (m : ℕ) (S : CState C n) : Prop :=
  ∀ (p : Fin n) (alt : (i : ℕ) → Fin (C i).width) (i : ℕ), i ≤ m →
    carr C S i p ≤ carr C (Function.update S p alt) i p

section Reduction
variable {C : ℕ → CLayer} {n m s : ℕ} {S : CState C n}

theorem carr_congr {S' : CState C n} (i : ℕ) (h : ∀ p, ∀ j < i, S' p j = S p j) :
    carr C S' i = carr C S i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih fun p j hj => h p j (by omega)
    have h2 : (fun q => S' q i) = fun q => S q i := funext fun q => h q i (by omega)
    funext p
    simp only [carr, h1, h2, h p i (by omega)]

theorem CIsUFR.layer (h : CIsUFR C m S) {i : ℕ} (hi : i < m) (p : Fin n)
    (j : Fin (C i).width) :
    carr C S (i + 1) p ≤
      cdep (carr C S i) (Function.update (fun q => S q i) p j) ((C i).cap j) p + (C i).τ j := by
  have h1 := h p (Function.update (S p) i j) (i + 1) (by omega)
  have h2 : carr C (Function.update S p (Function.update (S p) i j)) i = carr C S i := by
    apply carr_congr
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
  refine h1.trans (le_of_eq ?_)
  change cdep _ _ _ p + (C i).τ _ = _
  rw [h2, h3]
  simp

/-- What an equilibrium says about one layer, in terms of the packets with smaller indices. -/
theorem CIsUFR.best (h : CIsUFR C m S) {i : ℕ} (hi : i < m)
    (hm : Monotone (carr C S i)) (p : Fin n) (j : Fin (C i).width) :
    carr C S (i + 1) p ≤ carr C S i p + (C i).τ j ∨
      ∀ x < (C i).cap j, ∃ q < p, S q i = j ∧
        pos (carr C S i) (fun q => S q i) q % (C i).cap j = x ∧
        carr C S (i + 1) p ≤ carr C S (i + 1) q + 1 := by
  set t := carr C S i
  set c := Function.update (fun q => S q i) p j with hc
  set ν := (C i).cap j
  have hν : 1 ≤ ν := (C i).cap_pos j
  have hl := h.layer hi p j
  have hcp : c p = j := by simp [hc]
  have hlt : ∀ q, Ahead t q p → q < p := by
    intro q hq
    by_contra hcon
    have := hm (not_lt.1 hcon)
    unfold Ahead at hq; omega
  have hcq : ∀ q, q ≠ p → c q = S q i := fun q hq => by simp [hc, Function.update_of_ne hq]
  rcases cdep_le_or (t := t) (c := c) hν p with h1 | ⟨h1, h2⟩
  · left; exact hl.trans (Nat.add_le_add_right h1 _)
  · right
    intro x hx
    -- the last position before `p` with residue `x`
    obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y, y < pos t c p ∧ pos t c p ≤ y + ν ∧ y % ν = x := by
      set N := pos t c p
      refine ⟨N - 1 - (N - 1 + ν - x) % ν, by omega, ?_, ?_⟩
      · have := Nat.mod_lt (N - 1 + ν - x) (show 0 < ν by omega); omega
      · have h3 := Nat.div_add_mod (N - 1 + ν - x) ν
        have h4 := Nat.mod_lt (N - 1 + ν - x) (show 0 < ν by omega)
        set d := (N - 1 + ν - x) / ν
        have h5 : 1 ≤ d := (Nat.one_le_div_iff (by omega)).2 (by omega)
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [hd', Nat.mul_add, Nat.mul_one] at h3
        have h6 : N - 1 - (N - 1 + ν - x) % ν = x + ν * d' := by omega
        rw [h6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    obtain ⟨q, h3, h4, h5⟩ := exists_pos (t := t) (c := c) hy1
    have hqp := hlt q h4
    have h6 := h2 q h3 h4 (by omega)
    have h7 : S q i = j := by rw [← hcq q hqp.ne, h3, hcp]
    have hcong : ∀ r, Ahead t r q → c r = S r i := fun r hr => hcq r (hlt r (hr.trans h4)).ne
    have h8 : cdep t c ν q = cdep t (fun q => S q i) ν q := cdep_congr q (hcq q hqp.ne) hcong
    have h9 : pos t c q = pos t (fun q => S q i) q := by
      unfold pos; rw [before_congr q (hcq q hqp.ne) hcong]
    refine ⟨q, hqp, h7, by rw [← h9, h5, hy3], ?_⟩
    have h10 : carr C S (i + 1) q = cdep t (fun q => S q i) ν q + (C i).τ j := by
      simp only [carr, h7]; rfl
    rw [h8] at h6
    rw [h10]
    refine hl.trans ?_
    change cdep t c ν p + _ ≤ _
    omega

/-- In an equilibrium the players reach every node in the order of their indices. -/
theorem CIsUFR.mono (h : CIsUFR C m S) : ∀ i ≤ m, Monotone (carr C S i) := by
  intro i
  induction i with
  | zero => intro _ a b _; exact le_rfl
  | succ i ih =>
    intro hi p p' hpp
    have hm := ih (by omega)
    rcases hpp.eq_or_lt with rfl | hlt
    · exact le_rfl
    set t := carr C S i with ht
    set c := Function.update (fun q => S q i) p (S p' i) with hc
    set ν := (C i).cap (S p' i)
    have hah : Ahead t p p' := by have := hm hpp; unfold Ahead; omega
    refine (h.layer (by omega) p (S p' i)).trans ?_
    simp only [carr]
    refine Nat.add_le_add_right ?_ _
    -- in both states the packets ahead of `p` on the edge of `p'` are the same
    obtain ⟨a, ha, hs⟩ := exists_cdep (ν := ν) (t := t) (c := c) p
    change cdep t c ν p ≤ cdep t (fun q => S q i) ν p'
    have hne : ∀ q, Ahead t q p → c q = S q i := fun q hq => by
      have : q ≠ p := by rintro rfl; exact ahead_irrefl _ hq
      simp [hc, Function.update_of_ne this]
    have hcp : c p = S p' i := by simp [hc]
    have hsub : before t c p ⊆ before t (fun q => S q i) p' := by
      intro q hq
      rw [mem_before] at hq ⊢
      exact ⟨by rw [← hne q hq.2, hq.1, hcp], hq.2.trans hah⟩
    have h1 : pos t c p ≤ pos t (fun q => S q i) p' := Finset.card_le_card hsub
    rw [mem_upTo] at ha
    rcases ha.2 with rfl | h2
    · rw [hs, Nat.sub_self, Nat.zero_div]
      exact (hm hpp).trans (cdep_ge p')
    · have h3 : pos t c a = pos t (fun q => S q i) a := by
        unfold pos; rw [before_congr a (hne a h2) fun q hq => hne q (hq.trans h2)]
      have h4 := le_cdep (ν := ν) (t := t) (c := fun q => S q i) (q := a) (p := p')
        (mem_upTo.2 ⟨by rw [← hne a h2, ha.1, hcp], Or.inr (h2.trans hah)⟩)
      rw [hs, h3]
      have : (pos t c p - pos t (fun q => S q i) a) / ν
          ≤ (pos t (fun q => S q i) p' - pos t (fun q => S q i) a) / ν :=
        Nat.div_le_div_right (by omega)
      omega

/-- Split every edge into `cap e` unit edges and add `s` to every transit time. -/
def CLayer.copies (l : CLayer) (s : ℕ) (h : ∀ e, 1 ≤ l.τ e + s) : Layer where
  width := ∑ e, l.cap e
  τ x := l.τ (finSigmaFinEquiv.symm x).1 + s
  pos _ := h _

/-- The packets on an edge use its copies in turn, in the order of the queue. -/
def split (S : CState C n) (hs : ∀ i e, 1 ≤ (C i).τ e + s) :
    State (fun i => (C i).copies s (hs i)) n := fun p i =>
  finSigmaFinEquiv ⟨S p i, ⟨pos (carr C S i) (fun q => S q i) p % (C i).cap (S p i),
    Nat.mod_lt _ ((C i).cap_pos _)⟩⟩

theorem split_eq_iff (hs : ∀ i e, 1 ≤ (C i).τ e + s) (i : ℕ) (q : Fin n) (x : Fin (C i).width)
    (k : Fin ((C i).cap x)) : split S hs q i = finSigmaFinEquiv ⟨x, k⟩ ↔
      S q i = x ∧ pos (carr C S i) (fun q => S q i) q % (C i).cap x = k := by
  refine (finSigmaFinEquiv.apply_eq_iff_eq (x := ⟨S q i, ⟨_, _⟩⟩) (y := ⟨x, k⟩)).trans ?_
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    subst h1
    exact ⟨rfl, congrArg Fin.val (eq_of_heq h2)⟩
  · rintro ⟨rfl, h2⟩
    congr 1
    exact Fin.ext h2

/-- **The reduction keeps all arrival times**, up to the shift by `s` per layer. -/
theorem arr_split (hs : ∀ i e, 1 ≤ (C i).τ e + s) (i : ℕ) (p : Fin n) :
    arr _ (split S hs) i p = carr C S i p + s * i := by
  induction i generalizing p with
  | zero => simp [arr, carr]
  | succ i ih =>
    have h1 : arr _ (split S hs) i = fun p => carr C S i p + s * i := funext ih
    have h2 : dep (carr C S i) (fun q => split S hs q i) p
        = cdep (carr C S i) (fun q => S q i) ((C i).cap (S p i)) p := by
      apply dep_split (cap := (C i).cap) (C i).cap_pos
      intro q r
      exact split_eq_iff hs i q (S r i) _
    simp only [arr]
    rw [h1, ← cdep_one, cdep_shift, cdep_one, h2]
    simp only [carr, CLayer.copies, split, Equiv.symm_apply_apply]
    ring

theorem makespan_split (hs : ∀ i e, 1 ≤ (C i).τ e + s) (hn : 0 < n) :
    makespan _ m (split S hs) = cmakespan C m S + s * m := by
  have h : arr _ (split S hs) m = fun p => carr C S m p + s * m := funext (arr_split hs m)
  unfold makespan cmakespan
  rw [h]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  apply le_antisymm
  · exact Finset.sup_le fun p hp => Nat.add_le_add_right (Finset.le_sup (f := carr C S m) hp) _
  · obtain ⟨p, hp, h1⟩ := Finset.exists_mem_eq_sup _ hne (carr C S m)
    rw [h1]
    exact Finset.le_sup (f := fun p => carr C S m p + s * m) hp

/-- **The reduction keeps equilibria**: no route in the network of copies, however it combines the
copies, lets a packet reach any node earlier. -/
theorem CIsUFR.split (h : CIsUFR C m S) (hs : ∀ i e, 1 ≤ (C i).τ e + s) :
    IsUFR _ m (split S hs) := by
  have hA : ∀ i p, arr _ (Traffic.split S hs) i p = carr C S i p + s * i := arr_split hs
  apply IsTable.isUFR (A := fun i p => carr C S i p + s * i)
  have hah : ∀ i ≤ m, ∀ q p : Fin n, q < p → Ahead (arr _ (Traffic.split S hs) i) q p := by
    intro i hi q p hqp
    have := h.mono i hi hqp.le
    unfold Ahead; rw [hA, hA]; omega
  refine ⟨fun p => by simp [carr], fun i hi q p hqp => ?_, fun i hi p => ?_,
    fun i hi q p hqp hc => ?_, fun i hi p j => ?_⟩
  · have := h.mono i hi.le hqp.le
    omega
  · have h1 := dep_ge (t := arr _ (Traffic.split S hs) i) (c := fun q => Traffic.split S hs q i) p
    rw [← hA, ← hA]
    exact Nat.add_le_add_right h1 _
  · have h1 := dep_lt_of_ahead (c := fun q => Traffic.split S hs q i) hc (hah i hi.le q p hqp)
    rw [← hA, ← hA]
    simp only [arr]
    rw [hc]
    omega
  · obtain ⟨⟨e, k⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    have hτ : ((C i).copies s (hs i)).τ (finSigmaFinEquiv ⟨e, k⟩) = (C i).τ e + s := by
      simp [CLayer.copies]
    rw [hτ, Nat.mul_add, Nat.mul_one]
    rcases h.best hi (h.mono i hi.le) p e with h1 | h1
    · left; omega
    · right
      obtain ⟨q, h2, h3, h4, h5⟩ := h1 k k.2
      exact ⟨q, h2, (split_eq_iff hs i q e k).2 ⟨h3, h4⟩, by omega⟩

end Reduction

/-! ### The bounds -/

section Bounds
variable {C : ℕ → CLayer} {n m : ℕ} {S S' : CState C n}

/-- Integer capacities, transit times at least 1: the bound of `layers_bound`. -/
theorem cap_layers_bound (hτ : ∀ i e, 1 ≤ (C i).τ e) (hm : 1 ≤ m) (hn : 0 < n)
    (h : CIsUFR C m S) :
    (1 - β m) * cmakespan C m S + m * β m < cmakespan C m S' + 1 := by
  have h1 := layers_bound hm hn (S' := split S' (s := 0) hτ) (h.split (s := 0) hτ)
  simpa [makespan_split _ hn] using h1

theorem cap_one_layer (hτ : ∀ i e, 1 ≤ (C i).τ e) (hn : 0 < n) (h : CIsUFR C 1 S) :
    cmakespan C 1 S ≤ cmakespan C 1 S' := by
  have h1 := one_layer (S' := split S' (s := 0) hτ) (h.split (s := 0) hτ)
  simpa [makespan_split _ hn] using h1

theorem cap_two_layers (hτ : ∀ i e, 1 ≤ (C i).τ e) (hn : 0 < n) (h : CIsUFR C 2 S) :
    5 * cmakespan C 2 S ≤ 7 * cmakespan C 2 S' := by
  have h1 := poa_two_layers (S' := split S' (s := 0) hτ) (h.split (s := 0) hτ)
  simpa [makespan_split _ hn] using h1

theorem cap_three_layers (hτ : ∀ i e, 1 ≤ (C i).τ e) (hn : 0 < n) (h : CIsUFR C 3 S) :
    7 * cmakespan C 3 S ≤ 10 * cmakespan C 3 S' := by
  have h1 := poa_three_layers (S' := split S' (s := 0) hτ) (h.split (s := 0) hτ)
  simpa [makespan_split _ hn] using h1

theorem cap_poa_layers (hτ : ∀ i e, 1 ≤ (C i).τ e) (hm : 4 ≤ m) (hn : 0 < n)
    (h : CIsUFR C m S) : (cmakespan C m S : ℝ) < 1 / (1 - β m) * cmakespan C m S' := by
  have h1 := poa_layers hm hn (S' := split S' (s := 0) hτ) (h.split (s := 0) hτ)
  simpa [makespan_split _ hn] using h1

theorem cap_poa_lt (hτ : ∀ i e, 1 ≤ (C i).τ e) (hm : 1 ≤ m) (hn : 0 < n)
    (h : CIsUFR C m S) :
    (cmakespan C m S : ℝ) < Real.exp 1 / (Real.exp 1 - 1) * cmakespan C m S' := by
  have h1 := poa_lt hm hn (S' := split S' (s := 0) hτ) (h.split (s := 0) hτ)
  simpa [makespan_split _ hn] using h1

/-- Zero transit times allowed, also with capacities: `(1 - β m) C < T + 1`. -/
theorem zero_layers_bound (hm : 1 ≤ m) (hn : 0 < n) (h : CIsUFR C m S) :
    (1 - β m) * cmakespan C m S < cmakespan C m S' + 1 := by
  have hs : ∀ i e, 1 ≤ (C i).τ e + 1 := fun i e => by omega
  have h1 := layers_bound hm hn (S' := split S' hs) (h.split hs)
  rw [makespan_split _ hn, makespan_split _ hn] at h1
  push_cast at h1
  linarith

/-- The same as a bound on the ratio, for `T > 0`. -/
theorem zero_ratio (hm : 1 ≤ m) (hn : 0 < n) (h : CIsUFR C m S) (hT : 0 < cmakespan C m S') :
    (cmakespan C m S : ℝ) / cmakespan C m S'
      < 1 / (1 - β m) * (1 + 1 / cmakespan C m S') := by
  have h1 := zero_layers_bound (S' := S') hm hn h
  have h2 : 0 < 1 - β m := by have := β_lt_one hm; linarith
  have h3 : (0 : ℝ) < cmakespan C m S' := by exact_mod_cast hT
  have h4 : 1 / (1 - β m) * (1 + 1 / (cmakespan C m S' : ℝ))
      = (cmakespan C m S' + 1) / ((1 - β m) * cmakespan C m S') := by field_simp
  rw [h4, div_lt_div_iff₀ h3 (by positivity)]
  nlinarith

end Bounds

/-! ### Three packets with ratio 2 -/

/-- Unit capacities. Layer 0: two edges of length 0. Layer 1: lengths 0 and 1. Later layers: three
edges of length 0. -/
def Z (i : ℕ) : CLayer where
  width := if i < 2 then 2 else 3
  τ e := if i = 1 then e.val else 0
  cap _ := 1
  cap_pos _ := le_rfl

theorem Z_width (i : ℕ) : 2 ≤ (Z i).width := by unfold Z; dsimp only; split_ifs <;> omega

/-- Packets 0, 1, 2 use edges 0, 1, 0, then all use edge 0, then one edge each. -/
def SZ : CState Z 3 := fun p i =>
  ⟨if i = 0 then p.val % 2 else if i = 1 then 0 else p.val, by
    have := Z_width i; unfold Z; dsimp only; split_ifs <;> omega⟩

/-- As `SZ`, but packet 1 uses the edge of length 1. -/
def OZ : CState Z 3 := fun p i =>
  ⟨if i = 0 then p.val % 2 else if i = 1 then p.val % 2 else p.val, by
    have := Z_width i; unfold Z; dsimp only; split_ifs <;> omega⟩

theorem cdep_of_injective {n : ℕ} {E : Type} [DecidableEq E] {t : Fin n → ℕ} {c : Fin n → E}
    {ν : ℕ} (hν : 1 ≤ ν) (hc : Function.Injective c) (p : Fin n) : cdep t c ν p = t p := by
  apply le_antisymm _ (cdep_ge p)
  rcases cdep_le_or (t := t) (c := c) hν p with h | ⟨h, _⟩
  · exact h
  · obtain ⟨q, h1, h2, _⟩ := exists_pos (t := t) (c := c) (p := p) (x := 0) (by omega)
    rw [hc h1] at h2
    exact absurd h2 (ahead_irrefl p)

theorem carr_late {S : CState Z 3} (hS : ∀ i ≥ 2, ∀ p, (S p i).val = p.val) (i : ℕ) :
    carr Z S (i + 2) = carr Z S 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext p
    have h : Function.Injective fun q => S q (i + 2) := fun q r h => by
      have := congrArg Fin.val h
      simp only [hS (i + 2) (by omega)] at this
      exact Fin.ext this
    change cdep (carr Z S (i + 2)) (fun q => S q (i + 2)) _ p + (Z (i + 2)).τ _ = _
    rw [cdep_of_injective ((Z (i + 2)).cap_pos _) h, ih]
    simp [Z]

theorem carr_succ_ge {C : ℕ → CLayer} {n : ℕ} (S : CState C n) (i : ℕ) (p : Fin n) :
    carr C S i p ≤ carr C S (i + 1) p :=
  (cdep_ge p).trans (Nat.le_add_right _ _)

/-- The routes of the first two layers, with edge 0 afterwards. -/
def altZ (a b : Fin 2) : (i : ℕ) → Fin (Z i).width := fun i =>
  ⟨if i = 0 then a.val else if i = 1 then b.val else 0, by
    have := Z_width i; split_ifs <;> omega⟩

theorem SZ_ufr (m : ℕ) : CIsUFR Z m SZ := by
  have fin : ∀ (p : Fin 3) (a b : Fin 2), ∀ i < 3,
      carr Z SZ i p ≤ carr Z (Function.update SZ p (altZ a b)) i p := by decide +kernel
  have low : ∀ (p : Fin 3) (alt : (i : ℕ) → Fin (Z i).width), ∀ i < 3,
      carr Z SZ i p ≤ carr Z (Function.update SZ p alt) i p := by
    intro p alt i hi
    have h : carr Z (Function.update SZ p alt) i
        = carr Z (Function.update SZ p (altZ (alt 0) (alt 1))) i := by
      apply carr_congr
      intro q j hj
      by_cases hq : q = p
      · subst hq
        simp only [Function.update_self]
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rfl
        · rfl
      · simp [Function.update_of_ne hq]
    rw [h]
    exact fin p _ _ i hi
  intro p alt i him
  rcases Nat.lt_or_ge i 3 with hi | hi
  · exact low p alt i hi
  · obtain ⟨d, rfl⟩ : ∃ d, i = d + 2 := ⟨i - 2, by omega⟩
    rw [carr_late (fun j hj q => by simp [SZ, show j ≠ 0 by omega, show j ≠ 1 by omega])]
    refine (low p alt 2 (by omega)).trans ?_
    clear hi him
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (carr_succ_ge _ _ p)

/-- With zero transit times and `m ≥ 2` layers, three packets have an equilibrium with makespan 2,
while the optimal makespan is 1. -/
theorem zero_ratio_two {m : ℕ} (hm : 2 ≤ m) :
    CIsUFR Z m SZ ∧ cmakespan Z m SZ = 2 ∧ cmakespan Z m OZ = 1 ∧
      ∀ S : CState Z 3, 1 ≤ cmakespan Z m S := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  have h2 : cmakespan Z (d + 2) SZ = 2 := by
    unfold cmakespan
    rw [carr_late (fun j hj q => by simp [SZ, show j ≠ 0 by omega, show j ≠ 1 by omega])]
    decide +kernel
  refine ⟨SZ_ufr _, h2, ?_, fun S => ?_⟩
  · unfold cmakespan
    rw [carr_late (fun j hj q => by simp [OZ, show j ≠ 0 by omega, show j ≠ 1 by omega])]
    decide +kernel
  · have h3 := zero_layers_bound (S' := S) (by omega) (by norm_num) (SZ_ufr (d + 2))
    rw [h2] at h3
    have h4 : β (d + 2) ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by push_cast; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h5 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have h6 : (0 : ℝ) < cmakespan Z (d + 2) S := by push_cast at h3; linarith
    exact_mod_cast h6

end Traffic
