import Forest.Witness

/-! The global argument is a theorem about an explicit comparison
    certificate. In particular the theorem does not assume either of
    the two numerical branch bounds or the final approximation ratio. -/

namespace Forest

def total {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum

@[simp] theorem total_nil {α : Type} (f : α → Nat) : total f [] = 0 := rfl

@[simp] theorem total_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    total f (x::xs) = f x + total f xs := by simp [total]

def Apart (a b : List Nat) : Prop := ∀ v, v ∈ a → v ∈ b → False

structure Bid where
  reps : List Nat
  profit : Nat

def Packing (allowed : Bid → Prop) (bs : List Bid) : Prop :=
  (∀ b ∈ bs, allowed b ∧ 1 ≤ b.reps.length ∧ b.reps.length ≤ 3) ∧
  bs.Pairwise (fun a b => Apart a.reps b.reps)

def HalfProfit (allowed : Bid → Prop) (W : Nat) : Prop :=
  ∀ bs, Packing allowed bs → total Bid.profit bs ≤ 2*W

structure Tree where
  rows : Rows
  chains : rows.Chains
  marks : rows.Marks
  vertices : List Nat

namespace Tree

def cost (T : Tree) := T.rows.cost
def second (T : Tree) := T.rows.b
def base (T : Tree) := T.rows.base
def rest (T : Tree) := T.rows.r
def bill (T : Tree) := T.rows.bill T.chains
def gain (T : Tree) := T.rows.gain T.marks

/-- A positive witness has a candidate on at most three vertices of its
    own tree, possibly replaced by a more profitable one on that support. -/
def Offered (allowed : Bid → Prop) (T : Tree) : Prop :=
  0 < T.gain → ∃ b, allowed b ∧ 1 ≤ b.reps.length ∧ b.reps.length ≤ 3 ∧
    T.gain ≤ b.profit ∧ ∀ v ∈ b.reps, v ∈ T.vertices

theorem inequalities (T : Tree) :
    T.bill ≤ T.cost + T.second ∧
    T.base ≤ T.cost + T.rest + T.gain ∧
    T.base + T.rest + T.second ≤ 2*T.cost ∧
    2*T.second ≤ T.cost := by
  refine ⟨T.rows.match_bound T.chains, T.rows.witness_profit T.marks, ?_, ?_⟩
  · have h := T.rows.base_bound
    unfold base rest second cost
    unfold Profile.cost at h ⊢
    omega
  · have h := T.rows.ba
    unfold cost second Profile.cost
    omega

end Tree

open Tree

def Separated (ts : List Tree) : Prop :=
  ts.Pairwise (fun a b => Apart a.vertices b.vertices)

/-- Construct a simultaneous packing from local offers, dropping the zero
    gains. The disjointness argument is independent of the credit order. -/
theorem pack_offers {allowed : Bid → Prop} {ts : List Tree} (hd : Separated ts)
    (ho : ∀ T ∈ ts, Offered allowed T) :
    ∃ bs, Packing allowed bs ∧ total gain ts ≤ total Bid.profit bs ∧
      ∀ b ∈ bs, ∀ v ∈ b.reps, ∃ T ∈ ts, v ∈ T.vertices := by
  induction ts with
  | nil => exact ⟨[], by simp [Packing], Nat.le_refl _, by simp⟩
  | cons T ts ih =>
    obtain ⟨hsep, ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨bs, hbs, hg, hown⟩ :=
      ih ht fun t h => ho t (List.mem_cons_of_mem _ h)
    have lift : ∀ b ∈ bs, ∀ v ∈ b.reps, ∃ t ∈ T::ts, v ∈ t.vertices := by
      intro b hb v hv
      obtain ⟨t, hm, ht'⟩ := hown b hb v hv
      exact ⟨t, List.mem_cons_of_mem _ hm, ht'⟩
    by_cases hp : 0 < T.gain
    · obtain ⟨b, ha, hlo, hhi, hw, hsub⟩ := ho T (by simp) hp
      refine ⟨b::bs, ⟨?_, List.pairwise_cons.mpr ⟨?_, hbs.2⟩⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨ha,hlo,hhi⟩
        · exact hbs.1 x hm
      · intro other hm v hv hw'
        obtain ⟨t, hm', hvt⟩ := hown other hm v hw'
        exact hsep t hm' v (hsub v hv) hvt
      · simp only [total_cons]
        exact Nat.add_le_add hw hg
      · intro x hx v hv
        rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨T, by simp, hsub v hv⟩
        · exact lift x hm v hv
    · refine ⟨bs, hbs, ?_, lift⟩
      rw [total_cons]
      omega

theorem sum_bounds (ts : List Tree) :
    total bill ts ≤ total cost ts + total second ts ∧
    total base ts ≤ total cost ts + total rest ts + total gain ts ∧
    total base ts + total rest ts + total second ts ≤ 2 * total cost ts ∧
    2 * total second ts ≤ total cost ts := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    have := T.inequalities
    simp only [total_cons]
    omega

/-- Graph-to-certificate interface. The numerical conclusions are derived,
    but these combinatorial and algorithmic inputs must be supplied. -/
structure Certificate (ts : List Tree) (allowed : Bid → Prop)
    (M P UM UP W : Nat) : Prop where
  separated : Separated ts
  offered : ∀ T ∈ ts, Offered allowed T
  matchComparison : UM ≤ total bill ts
  matchCompletion : M ≤ UM
  half : HalfProfit allowed W
  accounting : UP + W = total base ts
  packCompletion : P ≤ UP

theorem branch_bounds {ts : List Tree} {allowed : Bid → Prop} {M P UM UP W : Nat}
    (h : Certificate ts allowed M P UM UP W) :
    UM ≤ total cost ts + total second ts ∧
    2*UP ≤ total base ts + total cost ts + total rest ts ∧
    2*UP + total second ts ≤ 3*total cost ts := by
  obtain ⟨bs, hbs, hg, _⟩ := pack_offers h.separated h.offered
  have := h.half bs hbs
  have := h.accounting
  have := h.matchComparison
  have := sum_bounds ts
  omega

/-- Theorem 1.1 and Corollary 6.1 at the certificate interface.
    Choosing an optimal comparison gives C = OPT, including C = 0. -/
theorem four_thirds {ts : List Tree} {allowed : Bid → Prop} {M P UM UP W : Nat}
    (h : Certificate ts allowed M P UM UP W) :
    M ≤ total cost ts + total second ts ∧
    2*P + total second ts ≤ 3*total cost ts ∧
    3*min M P ≤ UM + 2*UP ∧ UM + 2*UP ≤ 4*total cost ts := by
  have := branch_bounds h
  have := h.matchCompletion
  have := h.packCompletion
  omega

theorem special_cases {ts : List Tree} {allowed : Bid → Prop} {M P UM UP W : Nat}
    (h : Certificate ts allowed M P UM UP W) :
    (total cost ts = 0 → M = 0 ∧ P = 0) ∧
    (total second ts = 0 → M ≤ total cost ts) ∧
    (2*total second ts = total cost ts → 4*P ≤ 5*total cost ts) := by
  have := four_thirds h
  have := sum_bounds ts
  omega

end Forest
