import Forest.Layers

/-! Section 7. The ten edges are indexed explicitly. A solution is any
    subset of those edges. Feasibility uses the original k = 4 cuts. -/

namespace Forest.Eight

inductive Edge where
  | i1 | i2 | i3 | s0 | s1 | s2 | s3 | p | q | r
  deriving DecidableEq, Repr
open Edge

abbrev SetE := Edge → Fin 2

structure Side where
  u0 : Fin 2 := 0
  u1 : Fin 2 := 0
  u2 : Fin 2 := 0
  u3 : Fin 2 := 0
  v0 : Fin 2 := 0
  v1 : Fin 2 := 0
  v2 : Fin 2 := 0
  v3 : Fin 2 := 0

def size (x : Side) : Nat :=
  x.u0.val + x.u1.val + x.u2.val + x.u3.val +
  x.v0.val + x.v1.val + x.v2.val + x.v3.val

def Sub (x y : Side) : Prop :=
  x.u0 ≤ y.u0 ∧ x.u1 ≤ y.u1 ∧ x.u2 ≤ y.u2 ∧ x.u3 ≤ y.u3 ∧
  x.v0 ≤ y.v0 ∧ x.v1 ≤ y.v1 ∧ x.v2 ≤ y.v2 ∧ x.v3 ≤ y.v3

theorem size_mono {x y : Side} (h : Sub x y) : size x ≤ size y := by
  unfold Sub at h
  unfold size
  omega

def hit (b x y : (Fin 2)) : Nat := if x = y then 0 else b.val

def boundary (g : SetE) (x : Side) : Nat :=
  hit (g i1) x.u0 x.u1 + hit (g i2) x.u1 x.u2 + hit (g i3) x.u2 x.u3 +
  hit (g s0) x.u0 x.v0 + hit (g s1) x.u0 x.v1 +
  hit (g s2) x.u0 x.v2 + hit (g s3) x.u0 x.v3 +
  hit (g p) x.v0 x.v1 + hit (g q) x.v1 x.v2 + hit (g r) x.v2 x.v3

def Feasible (g : SetE) : Prop :=
  ∀ x : Side, 0 < size x → size x ≤ 3 → 0 < boundary g x

theorem hit_zero {b x y : (Fin 2)} (h : hit b x y = 0) (hb : b = 1) : x = y := by
  subst b
  apply Classical.byContradiction; intro hne
  simp [hit, hne] at h

def Inner (g : SetE) : Prop := g i1 = 1 ∧ g i2 = 1 ∧ g i3 = 1
def NoOuter (g : SetE) : Prop := g p = 0 ∧ g q = 0 ∧ g r = 0

def paths : SetE
  | s0 | s1 | s2 | s3 => 0
  | _ => 1

def star : SetE
  | p | q | r => 0
  | _ => 1

def high (g : SetE) : Nat :=
  (g s0).val + (g s1).val + (g s2).val + (g s3).val +
  (g p).val + (g q).val + (g r).val

def offset (g : SetE) : Nat :=
  (g i1).val + 2 * (g i2).val + 3 * (g i3).val +
  (g s1).val + 2 * (g s2).val + 3 * (g s3).val +
  10 * (g p).val + 11 * (g q).val + 12 * (g r).val

def cost (L : Nat) (g : SetE) : Nat := high g * L + offset g

theorem cost_paths (L : Nat) : cost L paths = 3*L+39 := rfl
theorem cost_star (L : Nat) : cost L star = 4*L+12 := rfl

theorem inner_empty {g : SetE} {x : Side} (hi : Inner g)
    (hc : boundary g x = 0) (hs : size x ≤ 3) :
    x.u0 = 0 ∧ x.u1 = 0 ∧ x.u2 = 0 ∧ x.u3 = 0 := by
  unfold boundary at hc
  have e₁ := hit_zero (b:=g i1) (x:=x.u0) (y:=x.u1) (by omega) hi.1
  have e₂ := hit_zero (b:=g i2) (x:=x.u1) (y:=x.u2) (by omega) hi.2.1
  have e₃ := hit_zero (b:=g i3) (x:=x.u2) (y:=x.u3) (by omega) hi.2.2
  unfold size at hs
  omega

theorem feasible_paths : Feasible paths := by
  intro x hn hs
  apply Classical.byContradiction; intro h
  have hc : boundary paths x = 0 := by omega
  have hi := inner_empty (g:=paths) (by unfold Inner; decide) hc hs
  unfold boundary at hc
  have e₁ := hit_zero (b:=paths p) (x:=x.v0) (y:=x.v1) (by omega) rfl
  have e₂ := hit_zero (b:=paths q) (x:=x.v1) (y:=x.v2) (by omega) rfl
  have e₃ := hit_zero (b:=paths r) (x:=x.v2) (y:=x.v3) (by omega) rfl
  unfold size at hn hs
  omega

theorem feasible_star : Feasible star := by
  intro x hn hs
  apply Classical.byContradiction; intro h
  have hc : boundary star x = 0 := by omega
  have hi := inner_empty (g:=star) (by unfold Inner; decide) hc hs
  unfold boundary at hc
  have e₀ := hit_zero (b:=star s0) (x:=x.u0) (y:=x.v0) (by omega) rfl
  have e₁ := hit_zero (b:=star s1) (x:=x.u0) (y:=x.v1) (by omega) rfl
  have e₂ := hit_zero (b:=star s2) (x:=x.u0) (y:=x.v2) (by omega) rfl
  have e₃ := hit_zero (b:=star s3) (x:=x.u0) (y:=x.v3) (by omega) rfl
  unfold size at hn hs
  omega

theorem forced_inner {g : SetE} (h : Feasible g) : Inner g := by
  have a := h {u1:=1,u2:=1,u3:=1} (by decide) (by decide)
  have b := h {u2:=1,u3:=1} (by decide) (by decide)
  have c := h {u3:=1} (by decide) (by decide)
  simp [boundary, hit] at a b c
  unfold Inner
  omega

/-- The nine nonempty proper intervals of the outer path suffice. -/
theorem outer_alternative {g : SetE} (h : Feasible g) :
    g = paths ∨ 4 ≤ high g := by
  have hi := forced_inner h
  have a := h {v0:=1} (by decide) (by decide)
  have b := h {v1:=1} (by decide) (by decide)
  have c := h {v2:=1} (by decide) (by decide)
  have d := h {v3:=1} (by decide) (by decide)
  have e := h {v0:=1,v1:=1} (by decide) (by decide)
  have f := h {v1:=1,v2:=1} (by decide) (by decide)
  have k := h {v2:=1,v3:=1} (by decide) (by decide)
  have m := h {v0:=1,v1:=1,v2:=1} (by decide) (by decide)
  have n := h {v1:=1,v2:=1,v3:=1} (by decide) (by decide)
  simp [boundary, hit] at a b c d e f k m n
  unfold Inner at hi
  by_cases hh : 4 ≤ high g
  · exact Or.inr hh
  left
  unfold high at hh
  have hh' : g s0 = 0 ∧ g s1 = 0 ∧ g s2 = 0 ∧ g s3 = 0 ∧
      g p = 1 ∧ g q = 1 ∧ g r = 1 := by
    by_cases hp : g p = 1 <;> by_cases hq : g q = 1 <;> by_cases hr : g r = 1 <;> omega
  funext z
  cases z <;> simp [paths] <;> omega

theorem unique_optimum {L : Nat} (hl : 40 ≤ L) :
    Feasible paths ∧ ∀ g, Feasible g → g ≠ paths → cost L paths < cost L g := by
  refine ⟨feasible_paths, ?_⟩
  intro g hg hn
  have h := Nat.mul_le_mul_right L ((outer_alternative hg).resolve_left hn)
  rw [cost_paths, cost]
  omega

end Forest.Eight
