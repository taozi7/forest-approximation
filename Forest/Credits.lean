import Forest.Threshold

namespace Forest.Eight
open Edge

def SmallAt (g : SetE) (v : Side → Fin 2) : Prop :=
  ∃ x : Side, v x = 1 ∧ boundary g x = 0 ∧ size x ≤ 3

def OnlyOuter (m : Side) : Prop :=
  m.u0 = 0 ∧ m.u1 = 0 ∧ m.u2 = 0 ∧ m.u3 = 0

/-- A nonempty minimal side closed under both graphs is a component of
    their union. We express minimality by the number of vertices. -/
def AugmentedComponent (g h : SetE) (x : Side) : Prop :=
  0 < size x ∧ boundary g x = 0 ∧ boundary h x = 0 ∧
  ∀ y, Sub y x → 0 < size y → boundary g y = 0 → boundary h y = 0 → size x ≤ size y

theorem sub_trans {x y z : Side} (h₁ : Sub x y) (h₂ : Sub y z) : Sub x z := by
  unfold Sub at *
  omega

/-- Necessary conditions on the representatives credited to one candidate.
    Every marked vertex belongs to a small original component. A nonempty
    small cut closed before and after the purchase cannot consist entirely
    of marked representatives. We allow the three claims to vary over time. -/
structure Admissible (g h : SetE) (m : Side) : Prop where
  cap : size m ≤ 3
  inside :
    (m.u0 = 1 → SmallAt g Side.u0) ∧ (m.u1 = 1 → SmallAt g Side.u1) ∧
    (m.u2 = 1 → SmallAt g Side.u2) ∧ (m.u3 = 1 → SmallAt g Side.u3) ∧
    (m.v0 = 1 → SmallAt g Side.v0) ∧ (m.v1 = 1 → SmallAt g Side.v1) ∧
    (m.v2 = 1 → SmallAt g Side.v2) ∧ (m.v3 = 1 → SmallAt g Side.v3)
  kept : ∀ x, AugmentedComponent g h x → size x ≤ 3 → ¬Sub x m

/-- Keeping an unmarked vertex in each small augmented component suffices
    for all small closed cuts. No enumeration or classical choice of a
    representative is needed. -/
theorem Admissible.leavesOne {g h : SetE} {m : Side} (hm : Admissible g h m)
    (x : Side) (hx : Sub x m) (hn : 0 < size x) (hs : size x ≤ 3)
    (hg : boundary g x = 0) : 0 < boundary h x := by
  suffices ∀ n, ∀ y, size y = n → Sub y m → 0 < size y → size y ≤ 3 →
      boundary g y = 0 → 0 < boundary h y by
    exact this _ x rfl hx hn hs hg
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro y rfl hy hne hsmall hc
    apply Classical.byContradiction
    intro hbad
    apply hm.kept y _ hsmall hy
    refine ⟨hne,hc,by omega,?_⟩
    intro z hz hpos hcg hch
    apply Nat.le_of_not_lt
    intro hlt
    have := ih _ hlt z rfl (sub_trans hz hy) hpos (by omega) hcg
    omega

/-- Once the inner path is connected, no inner vertex is a representative. -/
theorem only_outer {L t : Nat} {h : SetE} {m : Side}
    (ht : 3 ≤ t) (hm : Admissible (threshold L t) h m) : OnlyOuter m := by
  obtain ⟨a,b,c,d,_⟩ := hm.inside
  have hi := inner_present (L:=L) ht
  unfold OnlyOuter
  refine ⟨?_,?_,?_,?_⟩
  · by_cases he : m.u0 = 1
    · obtain ⟨x,hx,hc,hs⟩ := a he
      have := inner_empty hi hc hs
      omega
    · omega
  · by_cases he : m.u1 = 1
    · obtain ⟨x,hx,hc,hs⟩ := b he
      have := inner_empty hi hc hs
      omega
    · omega
  · by_cases he : m.u2 = 1
    · obtain ⟨x,hx,hc,hs⟩ := c he
      have := inner_empty hi hc hs
      omega
    · omega
  · by_cases he : m.u3 = 1
    · obtain ⟨x,hx,hc,hs⟩ := d he
      have := inner_empty hi hc hs
      omega
    · omega

theorem mark_times {L t : Nat} (hl : 40 ≤ L) {h : SetE} {m : Side}
    (hm : Admissible (threshold L t) h m) :
    (m.v0 = 1 → t < L) ∧ (m.v1 = 1 → t < L+1) ∧
    (m.v2 = 1 → t < L+2) ∧ (m.v3 = 1 → t < L+3) := by
  obtain ⟨_,_,_,_,hv0,hv1,hv2,hv3⟩ := hm.inside
  have f0 : m.v0 = 1 → t < L := by
    intro h
    obtain ⟨x, hv, hc, hs⟩ := hv0 h
    exact (spokes_off hl hc hs).1 hv
  have f1 : m.v1 = 1 → t < L+1 := by
    intro h
    obtain ⟨x, hv, hc, hs⟩ := hv1 h
    exact (spokes_off hl hc hs).2.1 hv
  have f2 : m.v2 = 1 → t < L+2 := by
    intro h
    obtain ⟨x, hv, hc, hs⟩ := hv2 h
    exact (spokes_off hl hc hs).2.2.1 hv
  have f3 : m.v3 = 1 → t < L+3 := by
    intro h
    obtain ⟨x, hv, hc, hs⟩ := hv3 h
    exact (spokes_off hl hc hs).2.2.2 hv
  exact ⟨f0,f1,f2,f3⟩

theorem marked_cut {L t : Nat} (hl : 40 ≤ L) (ht : t < L+3)
    {h : SetE} {m : Side} (hm : Admissible (threshold L t) h m)
    (z : Side) (hi : OnlyOuter z) (hs : Sub z m)
    (hn : 0 < size z) (h₃ : size z ≤ 3) : 0 < boundary h z := by
  apply hm.leavesOne z hs hn h₃
  have ⟨f0,f1,f2,f3⟩ := mark_times hl hm
  have ⟨hp,hq,hr⟩ := outer_absent (L:=L) ht
  unfold Sub at hs
  unfold OnlyOuter at hi
  have k0 : hit (threshold L t s0) z.u0 z.v0 = 0 := by
    by_cases hz : z.v0 = 1
    · have he : threshold L t s0 = 0 := if_neg (by simp [price]; omega)
      simp [hit, he]
    · have : z.v0 = 0 := by omega
      simp [hit, this, hi.1]
  have k1 : hit (threshold L t s1) z.u0 z.v1 = 0 := by
    by_cases hz : z.v1 = 1
    · have he : threshold L t s1 = 0 := if_neg (by simp [price]; omega)
      simp [hit, he]
    · have : z.v1 = 0 := by omega
      simp [hit, this, hi.1]
  have k2 : hit (threshold L t s2) z.u0 z.v2 = 0 := by
    by_cases hz : z.v2 = 1
    · have he : threshold L t s2 = 0 := if_neg (by simp [price]; omega)
      simp [hit, he]
    · have : z.v2 = 0 := by omega
      simp [hit, this, hi.1]
  have k3 : hit (threshold L t s3) z.u0 z.v3 = 0 := by
    by_cases hz : z.v3 = 1
    · have he : threshold L t s3 = 0 := if_neg (by simp [price]; omega)
      simp [hit, he]
    · have : z.v3 = 0 := by omega
      simp [hit, this, hi.1]
  simp [boundary, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2] at k0 k1 k2 k3 ⊢
  rw [k0, k1, k2, k3, hp, hq, hr]
  simp [hit]

set_option maxHeartbeats 1000000 in
/-- Cut-counting on the four outer vertices. Fixing the status of the
    three path edges partitions the path into contiguous blocks.
    Every fully claimed proper block needs a spoke. -/
theorem cut_count {h : SetE} {m : Side} (hi : OnlyOuter m) (hcap : size m ≤ 3)
    (cuts : ∀ z, OnlyOuter z → Sub z m → 0 < size z → size z ≤ 3 → 0 < boundary h z) :
    size m ≤ high h := by
  have b01 : m.v0.val ≤ 0 + boundary h {v0:=1} := by
    by_cases hh : m.v0.val = 1
    · have hh' := cuts {v0:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  have b11 : m.v1.val ≤ 0 + boundary h {v1:=1} := by
    by_cases hh : m.v1.val = 1
    · have hh' := cuts {v1:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  have b21 : m.v2.val ≤ 0 + boundary h {v2:=1} := by
    by_cases hh : m.v2.val = 1
    · have hh' := cuts {v2:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  have b31 : m.v3.val ≤ 0 + boundary h {v3:=1} := by
    by_cases hh : m.v3.val = 1
    · have hh' := cuts {v3:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  have b02 : m.v0.val + m.v1.val ≤ 1 + boundary h {v0:=1,v1:=1} := by
    by_cases hh : m.v0.val + m.v1.val = 2
    · have hh' := cuts {v0:=1,v1:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  have b12 : m.v1.val + m.v2.val ≤ 1 + boundary h {v1:=1,v2:=1} := by
    by_cases hh : m.v1.val + m.v2.val = 2
    · have hh' := cuts {v1:=1,v2:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  have b22 : m.v2.val + m.v3.val ≤ 1 + boundary h {v2:=1,v3:=1} := by
    by_cases hh : m.v2.val + m.v3.val = 2
    · have hh' := cuts {v2:=1,v3:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  have b03 : m.v0.val + m.v1.val + m.v2.val ≤ 2 + boundary h {v0:=1,v1:=1,v2:=1} := by
    by_cases hh : m.v0.val + m.v1.val + m.v2.val = 3
    · have hh' := cuts {v0:=1,v1:=1,v2:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  have b13 : m.v1.val + m.v2.val + m.v3.val ≤ 2 + boundary h {v1:=1,v2:=1,v3:=1} := by
    by_cases hh : m.v1.val + m.v2.val + m.v3.val = 3
    · have hh' := cuts {v1:=1,v2:=1,v3:=1} (by unfold OnlyOuter; decide) (by unfold Sub; simp; omega) (by decide) (by decide)
      omega
    · omega
  simp [boundary, hit] at b01 b11 b21 b31 b02 b12 b22 b03 b13
  unfold OnlyOuter at hi
  unfold high
  unfold size at hcap ⊢
  by_cases hp : h p = 1 <;> by_cases hq : h q = 1 <;> by_cases hr : h r = 1 <;> omega

theorem late {L t : Nat} (hl : 40 ≤ L) (ht : 3 ≤ t) (hlt : t < L+3)
    {h : SetE} {m : Side} (hm : Admissible (threshold L t) h m) :
    size m ≤ high h :=
  cut_count (only_outer ht hm) hm.cap (marked_cut hl hlt hm)

theorem expired {L t : Nat} (hl : 40 ≤ L) (ht : L+3 ≤ t)
    {h : SetE} {m : Side} (hm : Admissible (threshold L t) h m) :
    size m = 0 := by
  have hi := only_outer (by omega) hm
  have ho := mark_times hl hm
  unfold OnlyOuter at hi
  unfold size
  omega

def credit (L : Nat) (claims : Nat → Side) : Nat :=
  area (fun t => size (claims t)) (L+12)

theorem credit_bound {L : Nat} (hl : 40 ≤ L) {h : SetE} {claims : Nat → Side}
    (hm : ∀ t, Admissible (threshold L t) h (claims t)) :
    credit L claims ≤ high h * L + 9 := by
  let f := fun t => size (claims t)
  have a := area_mono (f:=f) (g:=fun _ => 3) (n:=3) fun t _ => (hm t).cap
  rw [area_const] at a
  have b := tail_bound (f:=f) (c:=high h) (k:=3) (n:=L+3)
    (by omega) fun t ht hlt => late hl ht hlt (hm t)
  rw [Nat.add_sub_cancel, Nat.mul_comm L] at b
  have c := tail_zero (f:=f) (k:=L+3) (n:=L+12)
    (by omega) fun t ht _ => expired hl ht (hm t)
  change area f (L+12) ≤ _
  omega

def Profitable (L : Nat) (h : SetE) : Prop :=
  ∃ claims, (∀ t, Admissible (threshold L t) h (claims t)) ∧ cost L h < credit L claims

/-- No bound on the number of purchased edges is needed here. -/
theorem profit_no_outer {L : Nat} (hl : 40 ≤ L) {h : SetE}
    (hp : Profitable L h) : NoOuter h := by
  obtain ⟨claims, hm, hc⟩ := hp
  have hu := credit_bound hl hm
  unfold cost offset at hc
  unfold NoOuter
  omega

/-- A union of positive purchases, even without disjoint supports. -/
def PackingPurchase (L : Nat) (g : SetE) : Prop :=
  ∀ e, g e = 1 → ∃ h, Profitable L h ∧ h e = 1

theorem packing_no_outer {L : Nat} (hl : 40 ≤ L) {g : SetE}
    (hp : PackingPurchase L g) : NoOuter g := by
  have aux : ∀ e, Outer e → g e ≠ 1 := by
    intro e he he'
    obtain ⟨h, hprof, hh⟩ := hp e he'
    have hn := profit_no_outer hl hprof
    unfold NoOuter at hn
    rcases he with rfl | rfl | rfl <;> omega
  have := aux p (Or.inl rfl)
  have := aux q (Or.inr (Or.inl rfl))
  have := aux r (Or.inr (Or.inr rfl))
  unfold NoOuter
  omega

end Forest.Eight
