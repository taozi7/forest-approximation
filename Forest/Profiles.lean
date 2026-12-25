import Forest.Layers

namespace Forest

/-- Unit-length layers for an integer edge cost. -/
def live (w t : Nat) : Nat := if t < w then 1 else 0

theorem live_area (w n : Nat) : area (live w) n = min w n := by
  induction n with
  | zero => simp [area]
  | succ n ih => rw [area, ih]; unfold live; split <;> omega

def height : List Nat → Nat
  | [] => 0
  | c::cs => max c (height cs)

def above : List Nat → Nat → Nat
  | [], _ => 0
  | c::cs, t => live c t + above cs t

theorem height_le_sum (cs : List Nat) : height cs ≤ cs.sum := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih => simp only [height, List.sum_cons]; omega

theorem above_zero (cs : List Nat) (t : Nat) : above cs t = 0 ↔ height cs ≤ t := by
  induction cs with
  | nil => simp [above, height]
  | cons c cs ih =>
    simp only [above, height, live]
    split <;> omega

theorem above_area (cs : List Nat) (n : Nat) (h : height cs ≤ n) :
    area (above cs) n = cs.sum := by
  induction cs with
  | nil =>
    change area (fun _ => 0) n = 0
    simp [area_const]
  | cons c cs ih =>
    rw [height] at h
    change area (fun t => live c t + above cs t) n = _
    rw [area_add, live_area, ih (by omega), List.sum_cons]
    omega

/-- The first two edge prices are padded by zero. The suffix need not be sorted. -/
structure Profile where
  a : Nat
  b : Nat
  rest : List Nat
  ba : b ≤ a
  db : height rest ≤ b

namespace Profile

def d (T : Profile) := height T.rest
def r (T : Profile) := T.rest.sum
def cost (T : Profile) := T.a + T.b + T.r
def j (T : Profile) := above T.rest
def q (T : Profile) (t : Nat) := 2*live T.a t + live T.b t + T.j t

theorem d_le_r (T : Profile) : T.d ≤ T.r := height_le_sum T.rest
theorem d_le_b (T : Profile) : T.d ≤ T.b := T.db
theorem j_zero (T : Profile) (t : Nat) : T.j t = 0 ↔ T.d ≤ t := above_zero T.rest t
theorem j_area (T : Profile) {n : Nat} (hn : T.d ≤ n) : area T.j n = T.r :=
  above_area T.rest n hn

theorem early (T : Profile) {t : Nat} (ht : t < T.b) : T.q t = 3 + T.j t := by
  have := T.ba
  simp [q, live, ht, show t < T.a by omega]

theorem middle (T : Profile) {t : Nat} (hb : T.b ≤ t) (ha : t < T.a) :
    T.q t = 2 := by
  have := T.d_le_b
  simp [q, live, ha, show ¬t < T.b by omega, (T.j_zero t).mpr (by omega)]

theorem late (T : Profile) {t : Nat} (h : T.a ≤ t) : T.q t = 0 := by
  have := T.d_le_b
  have := T.ba
  simp [q, live, show ¬t < T.a by omega, show ¬t < T.b by omega,
    (T.j_zero t).mpr (by omega)]

theorem at_d (T : Profile) : T.q T.d ≤ 3 := by
  rw [q, (T.j_zero _).mpr (Nat.le_refl _)]
  unfold live
  split <;> split <;> omega

theorem at_b (T : Profile) : T.q T.b ≤ 2 := by
  rw [q, (T.j_zero _).mpr T.d_le_b]
  unfold live
  split <;> split <;> omega

theorem profile_area (T : Profile) {n : Nat} (hn : T.d ≤ n) :
    area T.q n = 2 * min T.a n + min T.b n + T.r := by
  unfold q
  rw [area_add, area_add, area_double, live_area, live_area, T.j_area hn]

theorem full (T : Profile) : area T.q T.a = T.cost + T.a := by
  have := T.ba
  have := T.d_le_b
  rw [T.profile_area (by omega), cost]
  omega

theorem truncated (T : Profile) : area T.q T.b + T.a = T.cost + 2*T.b := by
  have := T.ba
  rw [T.profile_area T.d_le_b, cost]
  omega

end Profile

/-- Numerical layer data for a comparison tree. 'meet' counts all small
    components meeting it. 'own' counts only those it represents. -/
structure Rows extends Profile where
  meet : Nat → Nat
  own : Nat → Nat
  meet_bound : ∀ t, meet t ≤ toProfile.q t
  own_bound : ∀ t, own t ≤ meet t
  meet_falls : ∀ s t, s ≤ t → meet t ≤ meet s
  own_falls : ∀ s t, s ≤ t → own t ≤ own s

namespace Rows

def base (T : Rows) := area T.own T.a

theorem own_q (T : Rows) (t : Nat) : T.own t ≤ T.q t :=
  Nat.le_trans (T.own_bound t) (T.meet_bound t)

theorem base_bound (T : Rows) : T.base ≤ T.cost + T.a := by
  rw [← T.toProfile.full]
  exact area_mono fun t _ => T.own_q t

theorem at_a (T : Rows) : T.meet T.a = 0 := by
  have := T.meet_bound T.a
  rw [T.toProfile.late (Nat.le_refl _)] at this
  omega

/-- When the tree has two distinct small components at b, the right chain
    is active before b and both chains cover all remaining visits after b.
    These are inputs from the graph argument of Proposition 3.3. -/
structure Chains (T : Rows) where
  marked : Nat → Nat
  before : T.meet T.b = 2 → ∀ t, t < T.b → 1 ≤ marked t
  afterB : T.meet T.b = 2 → ∀ t, T.b ≤ t → T.meet t ≤ marked t

def bill (T : Rows) (s : T.Chains) : Nat :=
  if T.meet T.b = 2 then T.a + area (fun t => T.meet t - s.marked t) T.a
  else area T.meet T.a

theorem match_bound (T : Rows) (s : T.Chains) : T.bill s ≤ T.cost + T.b := by
  have hab := T.ba
  have hprof := T.toProfile.truncated
  unfold bill
  split
  next he =>
    let f := fun t => T.meet t - s.marked t
    have e : area (fun t => f t + 1) T.b ≤ area T.q T.b := by
      apply area_mono
      intro t ht
      have h₁ := s.before he t ht
      have h₂ := T.meet_bound t
      have h₃ := T.toProfile.early ht
      unfold f
      omega
    rw [area_add, area_const, Nat.mul_one] at e
    have tail := tail_zero (f:=f) hab fun t hb _ => Nat.sub_eq_zero_of_le (s.afterB he t hb)
    change T.a + area f T.a ≤ _
    omega
  next he =>
    have hb := T.meet_bound T.b
    have hq := T.toProfile.at_b
    have first := area_mono (n:=T.b) (f:=T.meet) (g:=T.q) fun t _ => T.meet_bound t
    have tail := tail_bound (f:=T.meet) (c:=1) hab fun t ht _ => by
      have := T.meet_falls T.b t ht
      omega
    omega

end Rows
end Forest
