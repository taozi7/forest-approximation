import Forest.Eight

namespace Forest.Eight
open Edge

def price (L : Nat) : Edge → Nat
  | i1 => 1 | i2 => 2 | i3 => 3
  | s0 => L | s1 => L+1 | s2 => L+2 | s3 => L+3
  | p => L+10 | q => L+11 | r => L+12

def threshold (L t : Nat) : SetE := fun e => if price L e ≤ t then 1 else 0

def left : Edge → Side → Fin 2
  | i1 | s0 | s1 | s2 | s3 => Side.u0
  | i2 => Side.u1 | i3 => Side.u2
  | p => Side.v0 | q => Side.v1 | r => Side.v2

def right : Edge → Side → Fin 2
  | i1 => Side.u1 | i2 => Side.u2 | i3 => Side.u3
  | s0 => Side.v0 | s1 | p => Side.v1
  | s2 | q => Side.v2 | s3 | r => Side.v3

theorem inner_present {L t : Nat} (ht : 3 ≤ t) : Inner (threshold L t) := by
  simp [Inner, threshold, price, ht, show 1 ≤ t by omega, show 2 ≤ t by omega]

/-- If a small closed cut contains an outer vertex, its spoke is absent. -/
theorem spokes_off {L t : Nat} (hl : 40 ≤ L) {x : Side}
    (hc : boundary (threshold L t) x = 0) (hs : size x ≤ 3) :
    (x.v0 = 1 → t < L) ∧ (x.v1 = 1 → t < L+1) ∧
    (x.v2 = 1 → t < L+2) ∧ (x.v3 = 1 → t < L+3) := by
  by_cases ht : t < L
  · omega
  have hi := inner_empty (inner_present (L:=L) (by omega : 3 ≤ t)) hc hs
  unfold boundary at hc
  have f₀ := hit_zero (b:=threshold L t s0) (x:=x.u0) (y:=x.v0) (by omega)
  have f₁ := hit_zero (b:=threshold L t s1) (x:=x.u0) (y:=x.v1) (by omega)
  have f₂ := hit_zero (b:=threshold L t s2) (x:=x.u0) (y:=x.v2) (by omega)
  have f₃ := hit_zero (b:=threshold L t s3) (x:=x.u0) (y:=x.v3) (by omega)
  simp [threshold, price] at f₀ f₁ f₂ f₃
  omega

def Component (g : SetE) (v : Side → Fin 2) (x : Side) : Prop :=
  v x = 1 ∧ boundary g x = 0 ∧
    ∀ y, v y = 1 → boundary g y = 0 → Sub x y

/-- We only need a necessary condition for eligibility. It is harmless to
    allow identical components and to count their sizes twice. -/
def CanJoin (L : Nat) (e : Edge) : Prop :=
  ∃ t x y, Component (threshold L t) (left e) x ∧
    Component (threshold L t) (right e) y ∧
    size x ≤ 3 ∧ size y ≤ 3 ∧ 4 ≤ size x + size y

def Outer (e : Edge) : Prop := e = p ∨ e = q ∨ e = r

theorem outer_absent {L t : Nat} (ht : t < L+3) : NoOuter (threshold L t) := by
  simp [NoOuter, threshold, price, show ¬L+10 ≤ t by omega,
    show ¬L+11 ≤ t by omega, show ¬L+12 ≤ t by omega]

private theorem small_single {L t : Nat} (hl : 40 ≤ L) {v : Side → Fin 2}
    (hv : v = Side.v0 ∨ v = Side.v1 ∨ v = Side.v2 ∨ v = Side.v3)
    {x : Side} (h : Component (threshold L t) v x) (hs : size x ≤ 3) :
    size x ≤ 1 := by
  have ho := spokes_off hl h.2.1 hs
  obtain ⟨hx, _, hsub⟩ := h
  rcases hv with rfl | rfl | rfl | rfl
  · have he : threshold L t s0 = 0 := if_neg (by simp [price]; omega)
    have ⟨hp,hq,hr⟩ := outer_absent (L:=L) (t:=t) (by omega)
    exact size_mono (hsub {v0:=1} rfl (by simp [boundary, hit, he, hp]))
  · have he : threshold L t s1 = 0 := if_neg (by simp [price]; omega)
    have ⟨hp,hq,hr⟩ := outer_absent (L:=L) (t:=t) (by omega)
    exact size_mono (hsub {v1:=1} rfl (by simp [boundary, hit, he, hp, hq]))
  · have he : threshold L t s2 = 0 := if_neg (by simp [price]; omega)
    have ⟨hp,hq,hr⟩ := outer_absent (L:=L) (t:=t) (by omega)
    exact size_mono (hsub {v2:=1} rfl (by simp [boundary, hit, he, hq, hr]))
  · have he : threshold L t s3 = 0 := if_neg (by simp [price]; omega)
    have ⟨hp,hq,hr⟩ := outer_absent (L:=L) (t:=t) (by omega)
    exact size_mono (hsub {v3:=1} rfl (by simp [boundary, hit, he, hr]))

theorem not_eligible {L : Nat} (hl : 40 ≤ L) {e : Edge} (he : Outer e) :
    ¬ CanJoin L e := by
  rintro ⟨_, _, _, hx, hy, sx, sy, hh⟩
  have a := small_single hl (v:=left e)
    (by rcases he with rfl | rfl | rfl <;> simp [left]) hx sx
  have b := small_single hl (v:=right e)
    (by rcases he with rfl | rfl | rfl <;> simp [right]) hy sy
  omega

def MatchingPurchase (L : Nat) (g : SetE) : Prop :=
  ∀ e, g e = 1 → CanJoin L e

theorem matching_no_outer {L : Nat} (hl : 40 ≤ L) {g : SetE}
    (h : MatchingPurchase L g) : NoOuter g := by
  have hp : g p ≠ 1 := fun hh => not_eligible hl (Or.inl rfl) (h p hh)
  have hq : g q ≠ 1 := fun hh => not_eligible hl (Or.inr (Or.inl rfl)) (h q hh)
  have hr : g r ≠ 1 := fun hh => not_eligible hl (Or.inr (Or.inr rfl)) (h r hh)
  unfold NoOuter
  omega

end Forest.Eight
