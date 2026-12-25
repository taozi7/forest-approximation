import Forest.Comparison

/-! Example 4.3. The two unit edges can both be rescaled by any positive k.
    This constructs actual inputs to the conditional theorem. -/

namespace Forest.Example

def profile (k : Nat) : Profile :=
  {a:=k, b:=k, rest:=[], ba:=Nat.le_refl _, db:=Nat.zero_le _}

theorem q_value (k t : Nat) : (profile k).q t = 3 * live k t := by
  simp [profile, Profile.q, Profile.j, above]
  omega

theorem falling (k s t : Nat) (ht : s ≤ t) :
    (profile k).q t ≤ (profile k).q s := by
  rw [q_value, q_value]
  unfold live
  split <;> split <;> omega

def rows (k : Nat) : Rows where
  toProfile := profile k
  meet := (profile k).q
  own := (profile k).q
  meet_bound := fun _ => Nat.le_refl _
  own_bound := fun _ => Nat.le_refl _
  meet_falls := falling k
  own_falls := falling k

def tree (k : Nat) : Tree where
  rows := rows k
  chains := {
    marked := fun _ => 0
    before := by simp [rows, q_value, profile, Profile.q, Profile.j, live, above]
    afterB := by simp [rows, q_value, profile, Profile.q, Profile.j, live, above] }
  marks := {
    two := (profile k).q
    one := fun _ => 0
    two_early := by simp [rows, Profile.d, profile, height]
    two_late := fun _ _ _ => Nat.le_refl _
    one_early := by simp [rows, profile, Profile.q, Profile.j, live, above]
    one_late := by simp [rows, profile, Profile.q, Profile.j, live, above] }
  vertices := [0,1,2]

def bid (k : Nat) : Bid := ⟨[0,1,2],k⟩

theorem values {k : Nat} (hk : 0 < k) :
    (tree k).cost = 2*k ∧ (tree k).base = 3*k ∧
    (tree k).bill = 3*k ∧ (tree k).gain = k := by
  have areaEq : area (profile k).q k = 3*k := by
    have h := (profile k).full
    simp only [Profile.cost, Profile.r, profile, List.sum_nil] at h
    change area (profile k).q k = k+k+0+k at h
    omega
  have h₁ : (profile k).q 0 = 3 := by simp [q_value, live, hk]
  have h₂ : (profile k).q k = 0 := by simp [q_value, live]
  have h₃ : (profile k).d = 0 := rfl
  have h₄ : (profile k).r = 0 := rfl
  have h₅ : (profile k).a = k := rfl
  have h₆ : (profile k).b = k := rfl
  simp only [Tree.cost, Tree.base, Tree.bill, Tree.gain, Rows.gain, Rows.charge, Rows.unpaid,
    Rows.bill, Rows.base, Profile.cost, tree, rows, h₅, h₆, h₁, h₂, h₃, h₄, areaEq,
    Nat.sub_self, area_const]
  simp
  omega

theorem cert {k : Nat} (hk : 0 < k) :
    Certificate [tree k] (fun b => b = bid k) (2*k) (2*k) (3*k) (2*k) k := by
  obtain ⟨hc,hb,hm,hg⟩ := values hk
  constructor
  · simp [Separated]
  · intro T ht _
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨bid k,rfl,by simp [bid],by simp [bid],by rw [hg]; exact Nat.le_refl _, fun _ hv => hv⟩
  · simp [hm]
  · omega
  · intro bs hbs
    obtain ⟨ha,hd⟩ := hbs
    cases bs with
    | nil => simp
    | cons b bs =>
      have he := (ha b (by simp)).1
      change b = bid k at he
      subst b
      cases bs with
      | nil => simp [bid]; omega
      | cons c cs =>
        have he' := (ha c (by simp)).1
        change c = bid k at he'
        subst c
        exact ((List.pairwise_cons.mp hd).1 (bid k) (by simp) 0 (by simp [bid]) (by simp [bid])).elim
  · simp [hb]; omega
  · exact Nat.le_refl _

end Forest.Example
