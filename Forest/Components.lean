import Std

/-! The graph and scan arguments use the characterization of a connected
    component as the intersection of all closed sides through a vertex. -/

namespace Forest.Graph

variable {V : Type}

structure Link (V : Type) where
  u : V
  v : V
  cost : Nat

abbrev Graph (V : Type) := List (Link V)
abbrev Side (V : Type) := V → Prop

def Upward (big : Side V → Prop) : Prop :=
  ∀ a b, (∃ x, a x) → (∀ x, a x → b x) → big a → big b

def Closed (G : Graph V) (s : Side V) : Prop :=
  ∀ e ∈ G, s e.u ↔ s e.v

def Comp (G : Graph V) (x : V) : Side V :=
  fun y => ∀ s, Closed G s → s x → s y

def Feasible (big : Side V → Prop) (G : Graph V) : Prop :=
  ∀ s, Closed G s → (∃ x, s x) → big s

theorem self (G : Graph V) (x : V) : Comp G x x :=
  fun _ _ h => h

theorem comp_closed (G : Graph V) (x : V) : Closed G (Comp G x) := by
  intro e he
  constructor
  · intro hu s hc hs
    exact (hc e he).mp (hu s hc hs)
  · intro hv s hc hs
    exact (hc e he).mpr (hv s hc hs)

theorem comp_grows {G H : Graph V} (h : ∀ e ∈ G, e ∈ H) (x y : V)
    (hc : Comp G x y) : Comp H x y := by
  intro s hs
  exact hc s fun e he => hs e (h e he)

theorem cuts_iff {big : Side V → Prop} (hu : Upward big) (G : Graph V) :
    Feasible big G ↔ ∀ x, big (Comp G x) := by
  constructor
  · intro h x
    exact h _ (comp_closed G x) ⟨x,self G x⟩
  · rintro h s hc ⟨x,hx⟩
    exact hu _ s ⟨x,self G x⟩ (fun y hxy => hxy s hc hx) (h x)

def Needed (big : Side V → Prop) (G : Graph V) (e : Link V) : Prop :=
  ∃ s : Side V, Closed G s ∧ ¬big s ∧ ¬(s e.u ↔ s e.v)

theorem needed_iff {big : Side V → Prop} (hu : Upward big)
    (G : Graph V) (e : Link V) :
    Needed big G e ↔ ¬ Comp G e.u e.v ∧
      (¬ big (Comp G e.u) ∨ ¬ big (Comp G e.v)) := by
  constructor
  · rintro ⟨s, hc, hs, cut⟩
    have diff : ¬ Comp G e.u e.v := by
      intro h
      have co : Closed G (fun z => ¬ s z) := fun k hk => not_congr (hc k hk)
      apply cut
      exact ⟨h s hc, fun hv => Classical.byContradiction
        fun hn => h _ co hn hv⟩
    refine ⟨diff, ?_⟩
    by_cases hx : s e.u
    · exact Or.inl fun hb => hs (hu _ _ ⟨_,self G e.u⟩
        (fun y hy => hy s hc hx) hb)
    · have hv : s e.v := Classical.byContradiction fun hn =>
        cut ⟨fun h => (hx h).elim, fun h => (hn h).elim⟩
      exact Or.inr fun hb => hs (hu _ _ ⟨_,self G e.v⟩
        (fun y hy => hy s hc hv) hb)
  · rintro ⟨diff, h | h⟩
    · exact ⟨_, comp_closed G e.u,h,fun eq => diff (eq.mp (self G _))⟩
    · refine ⟨_, comp_closed G e.v,h,?_⟩
      intro eq
      have rev := eq.mpr (self G e.v)
      apply diff
      intro s hs hx
      have co : Closed G (fun z => ¬ s z) := fun k hk => not_congr (hs k hk)
      exact Classical.byContradiction fun hn => rev _ co hn hx

open Classical in
noncomputable def step (big : Side V → Prop) (G : Graph V) (e : Link V) : Graph V :=
  if Needed big G e then e::G else G

noncomputable def scan (big : Side V → Prop) (J E : Graph V) :=
  E.foldl (step big) J

/-- Take any fixed edge order. A final small side is closed precisely when
    it is closed in the pre-purchase and all edges seen so far. -/
theorem closed_scan {big : Side V → Prop} (J E : Graph V) {s : Side V}
    (hs : ¬big s) : Closed (scan big J E) s ↔ Closed (J ++ E) s := by
  induction E generalizing J with
  | nil => simp [scan]
  | cons e E ih =>
    change Closed (scan big (step big J e) E) s ↔ _
    rw [ih]
    by_cases hn : Needed big J e
    · rw [show step big J e = e::J from if_pos hn]
      simp only [Closed,List.mem_append,List.mem_cons]
      constructor
      · intro h k hk
        exact h k (by rcases hk with a | b | c <;> simp [*])
      · intro h k hk
        exact h k (by rcases hk with (a | b) | c <;> simp [*])
    · rw [show step big J e = J from if_neg hn]
      constructor
      · intro h k hk
        rcases List.mem_append.mp hk with a | a
        · exact h k (List.mem_append.mpr (Or.inl a))
        rcases List.mem_cons.mp a with rfl | b
        · exact Classical.byContradiction fun diff =>
            hn ⟨s, fun u hu => h u (List.mem_append.mpr (Or.inl hu)), hs, diff⟩
        · exact h k (List.mem_append.mpr (Or.inr b))
      · intro h k hk
        exact h k (by simp only [List.mem_append,List.mem_cons] at *; exact hk.imp id Or.inr)

theorem scan_feasible {big : Side V → Prop} {E : Graph V} (h : Feasible big E)
    (J : Graph V) : Feasible big (scan big J E) := by
  intro s hs hne
  apply Classical.byContradiction
  intro hsmall
  have hclosed := (closed_scan J E hsmall).mp hs
  exact hsmall (h s (fun e he => hclosed e (List.mem_append.mpr (Or.inr he))) hne)

/-- The first member of a small augmented component cannot be marked.
    A vertex here designates its original threshold component. -/
def Consistent (big : Side V → Prop) (aug : Graph V) (rank : V → Nat)
    (marked : V → Prop) : Prop :=
  ∀ v, marked v → big (Comp aug v) ∨ ∃ w, Comp aug v w ∧ rank w < rank v

theorem unmarked {big : Side V → Prop} (hu : Upward big)
    {aug : Graph V} {rank : V → Nat} {marked : V → Prop}
    (h : Consistent big aug rank marked) {s : Side V}
    (hc : Closed aug s) (hs : ¬ big s) (hne : ∃ x, s x) :
    ∃ x, s x ∧ ¬marked x := by
  obtain ⟨x, hx⟩ := hne
  suffices ∀ n, ∀ v, rank v = n → s v → ∃ w, s w ∧ ¬marked w from
    this _ x rfl hx
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro v rfl hv
    by_cases hm : marked v
    · rcases h v hm with hb | ⟨w,hw,lt⟩
      · exact (hs (hu _ _ ⟨_,self aug v⟩ (fun y hy => hy s hc hv) hb)).elim
      · exact ih _ lt w rfl (hw s hc hv)
    · exact ⟨v,hv,hm⟩

theorem combine_marks {big : Side V → Prop} (hu : Upward big)
    {A B G : Graph V} (ha : ∀ e ∈ A, e ∈ G) (hb : ∀ e ∈ B, e ∈ G)
    {rank : V → Nat} {ma mb keep : V → Prop}
    (ca : Consistent big A rank ma) (cb : Consistent big B rank mb)
    (hk : ∀ v, keep v → ma v ∨ mb v) : Consistent big G rank keep := by
  intro v hv
  rcases hk v hv with a | b
  · rcases ca v a with h | ⟨w,hw,hr⟩
    · exact Or.inl (hu _ _ ⟨_,self A v⟩ (comp_grows ha v) h)
    · exact Or.inr ⟨w,comp_grows ha _ _ hw,hr⟩
  · rcases cb v b with h | ⟨w,hw,hr⟩
    · exact Or.inl (hu _ _ ⟨_,self B v⟩ (comp_grows hb v) h)
    · exact Or.inr ⟨w,comp_grows hb _ _ hw,hr⟩

def layer (E : Graph V) (t : Nat) := E.filter (fun e => decide (e.cost ≤ t))

def Represents (big : Side V → Prop) (label : V → Nat) (G : Graph V) (x : V) :=
  ¬big (Comp G x) ∧ ∀ y, Comp G x y → label x ≤ label y

theorem earlier {big : Side V → Prop} (hu : Upward big) (E : Graph V)
    (label : V → Nat) (x : V) {s t : Nat} (hst : s ≤ t)
    (h : Represents big label (layer E t) x) : Represents big label (layer E s) x := by
  have sub : ∀ e ∈ layer E s, e ∈ layer E t := by
    intro e he
    simp [layer] at he ⊢
    exact ⟨he.1, Nat.le_trans he.2 hst⟩
  exact ⟨fun hb => h.1 (hu _ _ ⟨_,self _ x⟩ (comp_grows sub x) hb),
    fun y hy => h.2 y (comp_grows sub _ _ hy)⟩

theorem lifetime {big : Side V → Prop} (hu : Upward big) (E : Graph V)
    (label : V → Nat) (x : V) (n : Nat) (hend : Feasible big (layer E n)) :
    ∃ time ≤ n, ∀ t, Represents big label (layer E t) x ↔ t < time := by
  let P := fun t => Represents big label (layer E t) x
  have hexit : ¬P n := fun h => h.1 ((cuts_iff hu _).mp hend x)
  clear hend
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ t, t < n → P t
    · exact ⟨n, Nat.le_refl _, fun t => ⟨fun h' => Nat.lt_of_not_le
        fun hn => hexit (earlier hu E label x hn h'), h t⟩⟩
    · apply Classical.byContradiction
      intro hn
      apply h
      intro t ht
      apply Classical.byContradiction
      intro hbad
      obtain ⟨time,hle,hiff⟩ := ih t ht hbad
      exact hn ⟨time,by omega,hiff⟩

end Forest.Graph
