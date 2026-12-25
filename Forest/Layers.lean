import Std

/-! Discrete layers for nonnegative costs in common integer units.
    The upper endpoint of every interval is excluded. -/

namespace Forest

def area (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => area f n + f n

theorem area_mono {f g : Nat → Nat} {n : Nat}
    (h : ∀ t, t < n → f t ≤ g t) : area f n ≤ area g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun t ht => h t (by omega)) (h n (by omega))

theorem area_add (f g : Nat → Nat) (n : Nat) :
    area (fun t => f t + g t) n = area f n + area g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [area, ih]; omega

theorem area_const (c n : Nat) : area (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [area]
  | succ n ih => simp [area, ih, Nat.succ_mul]

theorem area_double (f : Nat → Nat) (n : Nat) :
    area (fun t => 2*f t) n = 2*area f n := by
  simpa only [Nat.two_mul] using area_add f f n

theorem tail_bound {f : Nat → Nat} {k n c : Nat} (hle : k ≤ n)
    (h : ∀ t, k ≤ t → t < n → f t ≤ c) :
    area f n ≤ area f k + (n-k)*c := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    by_cases hn : k ≤ n
    · have h₁ := ih hn fun t hk ht => h t hk (by omega)
      have h₂ := h n hn (by omega)
      rw [area, show n+1-k = n-k+1 by omega, Nat.succ_mul]
      omega
    · rw [show k = n+1 by omega]; simp

theorem tail_zero {f : Nat → Nat} {k n : Nat} (hle : k ≤ n)
    (h : ∀ t, k ≤ t → t < n → f t = 0) : area f n = area f k := by
  have hu := tail_bound (f:=f) (c:=0) hle fun t hk hn => Nat.le_of_eq (h t hk hn)
  induction n with
  | zero => rw [show k = 0 by omega]
  | succ n ih =>
    by_cases hn : k ≤ n
    · rw [area, h n hn (by omega), Nat.add_zero]
      apply ih hn (fun t hk ht => h t hk (by omega))
      exact tail_bound hn (fun t hk ht => Nat.le_of_eq (h t hk (by omega)))
    · rw [show k = n+1 by omega]

end Forest
