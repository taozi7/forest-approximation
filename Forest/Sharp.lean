import Forest.Credits

/-! The completion scan and the limiting lower bound on its approximation
    ratio. The arithmetic uses exact cross multiplication. -/

namespace Forest.Eight
open Edge

def order : List Edge := [i1,i2,i3,s0,s1,s2,s3,p,q,r]

theorem sorted_prices {L : Nat} (hl : 40 ≤ L) :
    order.Pairwise (fun a b => price L a < price L b) := by
  simp [order, List.pairwise_cons, price] <;> omega

theorem all_edges (e : Edge) : e ∈ order := by cases e <;> decide

theorem cost_eq_sum (L : Nat) (g : SetE) :
    cost L g = (order.map (fun e => (g e).val * price L e)).sum := by
  simp only [cost, high, offset, order, List.map, List.sum_cons, List.sum_nil,
    price, Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- There is a small closed side separating the endpoints precisely when
    the endpoints are in distinct components with at least one small.
    Such a side contains the entire component of the endpoint in it. -/
def Needed (g : SetE) (e : Edge) : Prop :=
  ∃ x : Side, 0 < size x ∧ size x ≤ 3 ∧ boundary g x = 0 ∧ left e x ≠ right e x

def insertE (g : SetE) (e : Edge) : SetE :=
  fun f => if f = e then 1 else g f

open Classical in
noncomputable def step (g : SetE) (e : Edge) : SetE :=
  if Needed g e then insertE g e else g

noncomputable def finish (g : SetE) : SetE := order.foldl step g

theorem tree_needed {g : SetE} {e : Edge} (hg : NoOuter g)
    (he : ¬Outer e) (h0 : g e = 0) : Needed g e := by
  obtain ⟨hp,hq,hr⟩ := hg
  cases e <;> simp [Outer] at he
  · exact ⟨{u1:=1,u2:=1,u3:=1}, by decide, by decide, by simp [boundary, hit, h0], by decide⟩
  · exact ⟨{u2:=1,u3:=1}, by decide, by decide, by simp [boundary, hit, h0], by decide⟩
  · exact ⟨{u3:=1}, by decide, by decide, by simp [boundary, hit, h0], by decide⟩
  · exact ⟨{v0:=1}, by decide, by decide, by simp [boundary, hit, h0, hp, hq, hr], by decide⟩
  · exact ⟨{v1:=1}, by decide, by decide, by simp [boundary, hit, h0, hp, hq, hr], by decide⟩
  · exact ⟨{v2:=1}, by decide, by decide, by simp [boundary, hit, h0, hp, hq, hr], by decide⟩
  · exact ⟨{v3:=1}, by decide, by decide, by simp [boundary, hit, h0, hp, hq, hr], by decide⟩

theorem force_tree {g : SetE} {e : Edge} (hg : NoOuter g)
    (he : ¬Outer e) : step g e = insertE g e ∧ NoOuter (insertE g e) := by
  constructor
  · by_cases hz : g e = 0
    · exact if_pos (tree_needed hg he hz)
    · have hone : g e = 1 := by omega
      have hi : insertE g e = g := by
        funext f
        by_cases hf : f = e
        · simp [insertE,hf,hone]
        · simp [insertE,hf]
      simp [step,hi]
  · obtain ⟨hp,hq,hr⟩ := hg
    cases e <;> simp [Outer] at he <;> simp [NoOuter, insertE, hp,hq,hr]

theorem done {g : SetE} (hg : Feasible g) (e : Edge) : step g e = g := by
  have h : ¬ Needed g e := by
    rintro ⟨x, hn, hs, hz, _⟩
    have := hg x hn hs
    omega
  exact if_neg h

theorem forced_completion {g : SetE} (hg : NoOuter g) : finish g = star := by
  have h1 := force_tree (e:=i1) hg (by unfold Outer; decide)
  have h2 := force_tree (e:=i2) h1.2 (by unfold Outer; decide)
  have h3 := force_tree (e:=i3) h2.2 (by unfold Outer; decide)
  have h4 := force_tree (e:=s0) h3.2 (by unfold Outer; decide)
  have h5 := force_tree (e:=s1) h4.2 (by unfold Outer; decide)
  have h6 := force_tree (e:=s2) h5.2 (by unfold Outer; decide)
  have h7 := force_tree (e:=s3) h6.2 (by unfold Outer; decide)
  have hstar : (insertE (insertE (insertE (insertE (insertE (insertE (insertE g i1) i2) i3) s0) s1) s2) s3) = star := by
    obtain ⟨hp,hq,hr⟩ := hg
    funext e
    cases e <;> simp [insertE,star,hp,hq,hr]
  simp only [finish, order, List.foldl, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, hstar,
    done feasible_star]

/-- The purchase sets can use arbitrary tie rules. In fact we only need
    the necessary conditions in MatchingPurchase and PackingPurchase. -/
theorem eight_vertex {L : Nat} (hl : 40 ≤ L) {m pck : SetE}
    (hm : MatchingPurchase L m) (hp : PackingPurchase L pck) :
    Feasible paths ∧ (∀ g, Feasible g → g ≠ paths → cost L paths < cost L g) ∧
    cost L paths = 3*L+39 ∧ finish m = star ∧ finish pck = star ∧
    Feasible star ∧ cost L (finish m) = 4*L+12 ∧ cost L (finish pck) = 4*L+12 := by
  have a := forced_completion (matching_no_outer hl hm)
  have b := forced_completion (packing_no_outer hl hp)
  exact ⟨(unique_optimum hl).1, (unique_optimum hl).2, cost_paths L, a, b,
    feasible_star, by rw [a, cost_star], by rw [b, cost_star]⟩

theorem gap_identity (L : Nat) :
    3 * cost L star + 120 = 4 * cost L paths := by
  rw [cost_star, cost_paths]
  omega

/-- For every strictly smaller nonnegative rational a/b, every sufficiently
    large L gives a ratio above a/b, with strict inequality below 4/3. -/
theorem eventually_sharp (a b : Nat) (h : 3*a < 4*b) :
    ∃ N, 40 ≤ N ∧ ∀ L, N ≤ L →
      a * cost L paths < b * cost L star ∧ 3 * cost L star < 4 * cost L paths := by
  refine ⟨40+120*b, by omega, ?_⟩
  intro L hl
  have gap := gap_identity L
  have mul := Nat.mul_le_mul_right (cost L paths) (show 3*a+1 ≤ 4*b by omega)
  have big : 120*b < cost L paths := by rw [cost_paths]; omega
  have scaled := congrArg (fun t => b * t) gap
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at mul
  simp only [Nat.mul_add, Nat.mul_left_comm b 3, Nat.mul_left_comm b 4,
    Nat.mul_comm b 120] at scaled
  omega

/-- The two predicates are inhabited independently of any implementation. -/
theorem empty_allowed (L : Nat) :
    MatchingPurchase L (fun _ => 0) ∧ PackingPurchase L (fun _ => 0) := by
  simp [MatchingPurchase, PackingPurchase]

/-- A sharp ratio for every pair of permitted purchases, with a common
    threshold for all choices. This quantifies over positive denominators
    implicitly, since 3*a < 4*b forces b > 0. -/
theorem sharp_for_all_choices (a b : Nat) (h : 3*a < 4*b) :
    ∃ N, 40 ≤ N ∧ ∀ L, N ≤ L → ∀ m pck,
      MatchingPurchase L m → PackingPurchase L pck →
      let result := min (cost L (finish m)) (cost L (finish pck))
      a * cost L paths < b * result ∧ 3 * result < 4 * cost L paths := by
  obtain ⟨N, hn, hN⟩ := eventually_sharp a b h
  refine ⟨N, hn, ?_⟩
  intro L hL m pck hm hp
  have hl : 40 ≤ L := Nat.le_trans hn hL
  have em := forced_completion (matching_no_outer hl hm)
  have ep := forced_completion (packing_no_outer hl hp)
  simp only [em, ep, Nat.min_self]
  exact hN L hL

end Forest.Eight
