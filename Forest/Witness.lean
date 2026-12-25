import Forest.Profiles

/-! The three alternatives in Lemma 5.1. All graph-specific premises of the
    reduction are explicit in Rows, TwoLayer, OneLayer and Marks. -/

namespace Forest.Rows

/-- At an early two-edge layer, l original components undergo two mergers.
    large of the resulting components are large. A small result keeps one
    representative. The three survivors are the final three in the order.
    If no large component results, the first outsider (when present)
    is kept. Counts are split into claimed and outside representatives. -/
def TwoLayer (l pay : Nat) : Prop :=
  ∃ large kept outside unmarked,
    3 ≤ l ∧ kept + large + 2 = l ∧ pay + outside + kept = l ∧
    3 + outside + unmarked = l ∧
    (large = 0 → 3 < l → 0 < unmarked)

/-- Positions in this predicate are zero-based in the increasing order
    of the l representatives of the components meeting the tree. The last
    two survive to b. When j=0 at least one endpoint is a survivor. The
    later endpoint is marked. It is credited if it belongs to the last
    two, or if all representatives are owned and it is in the last three. -/
def OneLayer (l m j pay : Nat) : Prop :=
  ∃ first second, first < second ∧ second < l ∧
    (j = 0 → l ≤ first + 2 ∨ l ≤ second + 2) ∧
    (l ≤ second + 2 → 1 ≤ pay) ∧
    (m = l → l ≤ second + 3 → 1 ≤ pay)

theorem two_point {l m j pay : Nat} (hm : m ≤ l) (hl : l ≤ 3+j) (hj : 1 ≤ j)
    (h : TwoLayer l pay) : m - pay ≤ 2*j := by
  obtain ⟨g, kept, outside, u, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hp : 3 ≤ pay + j := by
    by_cases hg : g = 0
    · by_cases ho : 3 < l
      · have := h₅ hg ho
        omega
      · omega
    · omega
  omega

theorem one_point {l m j pay : Nat} (hm : m ≤ l) (hl : l ≤ 3+j)
    (hz : j = 0 → m ≤ 2) (h : OneLayer l m j pay) :
    m - pay ≤ 1+2*j := by
  obtain ⟨first, second, hav, hs, hsuv, hp, hp'⟩ := h
  by_cases hj : j = 0
  · have := hsuv hj
    have := hp (by omega)
    omega
  by_cases hj' : j = 1
  · by_cases h4 : m = 4
    · have := hp' (by omega) (by omega)
      omega
    · omega
  · omega

structure Marks (T : Rows) where
  two : Nat → Nat
  one : Nat → Nat
  two_early : T.own T.d = 3 → ∀ t, t < T.d → TwoLayer (T.meet t) (two t)
  two_late : T.own T.d = 3 → ∀ t, T.d ≤ t → T.own t ≤ two t
  one_early : T.own T.d ≤ 2 → T.own T.b = 2 → ∀ t, t < T.b →
    OneLayer (T.meet t) (T.own t) (T.j t) (one t)
  one_late : T.own T.d ≤ 2 → T.own T.b = 2 → ∀ t, T.b ≤ t → T.own t ≤ one t

def unpaid (T : Rows) (marks : Nat → Nat) :=
  area (fun t => T.own t - marks t) T.a

theorem two_case (T : Rows) (s : T.Marks) (hd : T.own T.d = 3) :
    T.d < T.b ∧ T.unpaid s.two ≤ 2*T.r := by
  have hd' := T.toProfile.d_le_b
  have hb := T.own_q T.b
  have hb' := T.toProfile.at_b
  have hdb : T.d < T.b := by
    apply Nat.lt_of_le_of_ne hd'
    intro he
    rw [he] at hd
    omega
  have hab := T.ba
  have hu : T.unpaid s.two ≤ area (fun t => 2 * T.j t) T.a := by
    apply area_mono
    intro t _
    by_cases ht : t < T.d
    · have hl := T.meet_bound t
      rw [T.toProfile.early (show t < T.b by omega)] at hl
      have hj := T.toProfile.j_zero t
      exact two_point (T.own_bound t) hl (by omega) (s.two_early hd t ht)
    · have := s.two_late hd t (by omega)
      omega
  rw [area_double, T.toProfile.j_area (by omega)] at hu
  exact ⟨hdb,hu⟩

theorem one_case (T : Rows) (s : T.Marks)
    (hd : T.own T.d ≤ 2) (hb : T.own T.b = 2) :
    T.b < T.a ∧ T.unpaid s.one ≤ T.b + 2*T.r := by
  have hba : T.b < T.a := by
    apply Nat.lt_of_le_of_ne T.ba
    intro he
    rw [he] at hb
    have := T.own_bound T.a
    have := T.at_a
    omega
  let f := fun t => T.own t - s.one t
  have hz := tail_zero (f:=f) T.ba fun t ht _ =>
    Nat.sub_eq_zero_of_le (s.one_late hd hb t ht)
  have hu : area f T.b ≤ area (fun t => 1 + 2*T.j t) T.b := by
    apply area_mono
    intro t ht
    have hl := T.meet_bound t
    rw [T.toProfile.early ht] at hl
    have h0 : T.j t = 0 → T.own t ≤ 2 := by
      intro h
      exact Nat.le_trans (T.own_falls _ _ ((T.toProfile.j_zero t).mp h)) hd
    exact one_point (T.own_bound t) hl h0 (s.one_early hd hb t ht)
  rw [area_add, area_const, Nat.mul_one, area_double,
    T.toProfile.j_area T.toProfile.d_le_b] at hu
  exact ⟨hba, Nat.le_trans (Nat.le_of_eq hz) hu⟩

theorem no_case (T : Rows) (hd : T.own T.d ≤ 2) (hb : T.own T.b ≤ 1) :
    T.base ≤ T.cost + T.d := by
  have hd' := T.toProfile.d_le_b
  have hab := T.ba
  have hfirst := area_mono (n:=T.d) (f:=T.own) (g:=T.q) fun t _ => T.own_q t
  rw [T.toProfile.profile_area (Nat.le_refl _)] at hfirst
  have hsecond := tail_bound (f:=T.own) (c:=2) hd' fun t ht _ =>
    Nat.le_trans (T.own_falls _ _ ht) hd
  have hthird := tail_bound (f:=T.own) (c:=1) hab fun t ht _ =>
    Nat.le_trans (T.own_falls _ _ ht) hb
  unfold base Profile.cost
  omega

def charge (T : Rows) (s : T.Marks) : Nat :=
  if T.own T.d = 3 then T.a + T.b + T.unpaid s.two
  else if T.own T.b = 2 then T.a + T.unpaid s.one
  else T.base

theorem tree_witness (T : Rows) (s : T.Marks) : T.charge s ≤ T.cost + T.r := by
  have h₁ := T.own_q T.d
  have h₂ := T.toProfile.at_d
  have h₃ := T.own_q T.b
  have h₄ := T.toProfile.at_b
  unfold charge
  split
  next hd =>
    have hu := (T.two_case s hd).2
    unfold Profile.cost
    omega
  next hd =>
    split
    next hb =>
      have hu := (T.one_case s (by omega) hb).2
      unfold Profile.cost
      omega
    next hb =>
      have := T.no_case (by omega) (by omega)
      have := T.toProfile.d_le_r
      omega

/-- Truncated subtraction implements omission of nonpositive profits. -/
def gain (T : Rows) (s : T.Marks) : Nat := T.base - T.charge s

theorem witness_profit (T : Rows) (s : T.Marks) :
    T.base ≤ T.cost + T.r + T.gain s := by
  have := T.tree_witness s
  unfold gain
  omega

end Forest.Rows
