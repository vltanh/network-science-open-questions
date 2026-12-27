module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

@[expose] public section

open Finset

namespace SnowballReplay

/-- Arbitrary finite populations can be labelled by natural numbers. -/
abbrev People := Finset ℕ
abbrev Rows := ℕ → People
abbrev Groups := Finset People

/-- No nomination from the given population leaves it. -/
def Closed (g : Rows) (V : People) : Prop := ∀ x ∈ V, g x ⊆ V

/-- An interview supplies a set of distinct names, excluding its respondent. -/
def Lists (g : Rows) (V : People) (k : ℕ) : Prop :=
  Closed g V ∧ ∀ x ∈ V, (g x).card = k ∧ x ∉ g x

/-- Rows interviewed up through the indicated stage, starting at stage zero. -/
def reach (g : Rows) : ℕ → People → People
  | 0, S => S
  | n+1, S => reach g n S ∪ (reach g n S).biUnion g

/-- Targets of size m determined by s steps of nominations. -/
def targets (g : Rows) (s m : ℕ) (V : People) : Groups :=
  V.powerset.filter fun C => C.card = m ∧ ∀ x ∈ C, reach g s {x} = C

def members (T : Groups) : People := T.biUnion id

def outside (T : Groups) (S : People) : People := S \ members T

def hits (T : Groups) (S : People) : Groups :=
  T.filter fun C => ¬ Disjoint C S

def inside (T : Groups) (A : People) : Groups :=
  T.filter fun C => C ⊆ A

/-- Fully seen targets identified from the outgoing lists through stage h. -/
def found (g : Rows) (s m h : ℕ) (S : People) : Groups :=
  targets g s m (reach g h S)

/-- Remove every identified target seed before replaying the recorded nominations. -/
def covered (g : Rows) (s m h : ℕ) (S : People) : Groups :=
  let D := found g s m h S
  inside D (reach g h (outside D S))

/-- Every group has the prescribed size and distinct groups are disjoint. -/
def UniformBlocks (T : Groups) (m : ℕ) : Prop :=
  (∀ C ∈ T, C.card = m) ∧ ∀ C ∈ T, ∀ E ∈ T, C ≠ E → Disjoint C E

variable {g g' : Rows} {S S' V V' C E A : People} {s m h n k x : ℕ} {T R : Groups}

@[simp] theorem mem_targets :
    C ∈ targets g s m V ↔ C ⊆ V ∧ C.card = m ∧ ∀ x ∈ C, reach g s {x} = C := by
  simp [targets]

@[simp] theorem mem_members : x ∈ members T ↔ ∃ C ∈ T, x ∈ C := by
  simp [members]

@[simp] theorem mem_hits : C ∈ hits T S ↔ C ∈ T ∧ ¬ Disjoint C S := by
  simp [hits]

@[simp] theorem mem_inside : C ∈ inside T A ↔ C ∈ T ∧ C ⊆ A := by
  simp [inside]

theorem members_mono (h : R ⊆ T) : members R ⊆ members T := by
  intro x hx
  obtain ⟨C, hC, h'⟩ := mem_members.mp hx
  exact mem_members.mpr ⟨C, h hC, h'⟩

theorem members_sub (hC : C ∈ T) : C ⊆ members T :=
  fun _ hx => mem_members.mpr ⟨C, hC, hx⟩

theorem targets_sub (g : Rows) (s m : ℕ) (V : People) : members (targets g s m V) ⊆ V := by
  intro x hx
  obtain ⟨C, hC, h'⟩ := mem_members.mp hx
  exact (mem_targets.mp hC).1 h'

theorem targets_uniform (g : Rows) (s m : ℕ) (V : People) :
    UniformBlocks (targets g s m V) m := by
  refine ⟨fun _ hC => (mem_targets.mp hC).2.1, ?_⟩
  intro C hC E hE hne
  exact disjoint_left.mpr fun x hx hy =>
    hne (((mem_targets.mp hC).2.2 x hx).symm.trans ((mem_targets.mp hE).2.2 x hy))

theorem UniformBlocks.subfamily (hT : UniformBlocks T m) (hR : R ⊆ T) :
    UniformBlocks R m :=
  ⟨fun C hC => hT.1 C (hR hC), fun C hC E hE => hT.2 C (hR hC) E (hR hE)⟩

theorem UniformBlocks.disjoint (hT : UniformBlocks T m) (hR : R ⊆ T) :
    Disjoint (members R) (members (T \ R)) := by
  rw [members, members, disjoint_biUnion_left]
  intro C hC
  rw [disjoint_biUnion_right]
  intro E hE
  exact hT.2 C (hR hC) E (mem_sdiff.mp hE).1 (by
    intro h
    exact (mem_sdiff.mp hE).2 (h ▸ hC))

theorem reach_step (g : Rows) (S : People) (n : ℕ) :
    reach g n S ⊆ reach g (n+1) S := by
  rw [reach]
  exact subset_union_left

theorem reach_time (ht : s ≤ h) : reach g s S ⊆ reach g h S := by
  induction ht with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (reach_step _ _ _)

theorem seed_sub (g : Rows) (n : ℕ) (S : People) : S ⊆ reach g n S :=
  reach_time (g:=g) (S:=S) (Nat.zero_le n)

theorem reach_mono (hS : S ⊆ S') : reach g n S ⊆ reach g n S' := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [reach, reach]
    exact union_subset_union ih (biUnion_subset.mpr fun x hx => subset_biUnion_of_mem g (ih hx))

theorem reach_sub (hV : Closed g V) (hS : S ⊆ V) : reach g n S ⊆ V := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [reach]
    exact union_subset ih (biUnion_subset.mpr fun x hx => hV x (ih hx))

theorem reach_union (g : Rows) (n : ℕ) (S S' : People) :
    reach g n (S ∪ S') = reach g n S ∪ reach g n S' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [reach, ih, union_biUnion]
    ac_rfl

theorem mem_reach_iff : x ∈ reach g n S ↔ ∃ y ∈ S, x ∈ reach g n {y} := by
  induction S using Finset.induction_on with
  | empty =>
    have : reach g n ∅ = ∅ := by
      induction n <;> simp_all [reach]
    simp [this]
  | @insert y S hy ih =>
    rw [← singleton_union, reach_union]
    simp [ih, or_and_right, exists_or]

theorem target_closed (hs : 0 < s) (hC : C ∈ targets g s m V) : Closed g C := by
  intro x hx y hy
  rw [← (mem_targets.mp hC).2.2 x hx]
  apply reach_time (s:=1) hs
  simp [reach, hy]

theorem target_reach (hs : 0 < s) (ht : s ≤ h)
    (hC : C ∈ targets g s m V) (hx : x ∈ C) : reach g h {x} = C := by
  refine Subset.antisymm (reach_sub (target_closed hs hC) (singleton_subset_iff.mpr hx)) ?_
  have hh : reach g s {x} ⊆ reach g h {x} := reach_time ht
  rwa [(mem_targets.mp hC).2.2 x hx] at hh

/-- Replaying a wave on a smaller seed set needs no unrecorded row. -/
theorem reach_congr (hrows : ∀ x ∈ reach g h S, g x = g' x)
    (hS : S' ⊆ S) : reach g h S' = reach g' h S' := by
  induction h with
  | zero => rfl
  | succ n ih =>
    have eq := ih (fun x hx => hrows x (reach_step _ _ _ hx))
    rw [reach, reach, ← eq]
    exact congrArg _ (biUnion_congr rfl (fun x hx =>
      hrows x (reach_step _ _ _ (reach_mono hS hx))))

theorem targets_congr (hrows : ∀ x ∈ V, g x = g' x) :
    targets g s m V = targets g' s m V := by
  suffices aux : ∀ g₁ g₂ : Rows, (∀ x ∈ V, g₁ x = g₂ x) →
      targets g₁ s m V ⊆ targets g₂ s m V from
    Subset.antisymm (aux g g' hrows) (aux g' g fun x hx => (hrows x hx).symm)
  intro g₁ g₂ he C hc
  obtain ⟨hV, hm, hh⟩ := mem_targets.mp hc
  refine mem_targets.mpr ⟨hV, hm, fun x hx => ?_⟩
  exact (reach_congr (g':=g₂) (S:={x}) (g:=g₁) (h:=s) (fun y hy =>
    he y (hV (hh x hx ▸ hy))) Subset.rfl).symm.trans (hh x hx)

/-- Changing all unobserved nominations preserves the estimates' input sets. -/
theorem observable (hrows : ∀ x ∈ reach g h S, g x = g' x) (s m : ℕ) :
    found g s m h S = found g' s m h S ∧
    covered g s m h S = covered g' s m h S := by
  have he : found g s m h S = found g' s m h S := by
    rw [found, found, ← reach_congr hrows Subset.rfl, targets_congr hrows]
  refine ⟨he, ?_⟩
  simp only [covered, ← he]
  rw [reach_congr (S':=outside (found g s m h S) S) hrows sdiff_subset]


theorem found_iff (hV : Closed g V) (hS : S ⊆ V) :
    C ∈ found g s m h S ↔ C ∈ targets g s m V ∧ C ⊆ reach g h S := by
  simp only [found, mem_targets]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨⟨Subset.trans h₁ (reach_sub hV hS),h₂⟩,h₁⟩,
    fun ⟨⟨_,h₂⟩,h₁⟩ => ⟨h₁,h₂⟩⟩

theorem hit_found (ht : s ≤ h) (hC : C ∈ targets g s m V) (hh : ¬ Disjoint C S) :
    C ⊆ reach g h S := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hh
  have he : reach g s {x} ⊆ reach g h S :=
    Subset.trans (reach_mono (singleton_subset_iff.mpr hx')) (reach_time ht)
  rwa [(mem_targets.mp hC).2.2 x hx] at he

/-- A seed in a target is recognized because that whole group is seen. -/
theorem outside_found (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) :
    outside (found g s m h S) S = outside (targets g s m V) S := by
  ext x
  simp only [outside, mem_sdiff]
  refine ⟨fun ⟨hx,hx'⟩ => ⟨hx, fun hmem => hx' ?_⟩,
    fun ⟨hx,hx'⟩ => ⟨hx, fun hmem => hx' (members_mono ?_ hmem)⟩⟩
  · obtain ⟨C,hC,h'⟩ := mem_members.mp hmem
    exact mem_members.mpr ⟨C,(found_iff hV hS).mpr
      ⟨hC, hit_found ht hC (not_disjoint_iff.mpr ⟨x,h',hx⟩)⟩,h'⟩
  · exact fun _ hC => ((found_iff hV hS).mp hC).1

/-- A path to C that starts outside C cannot have started in another target. -/
theorem external_iff (hs : 0 < s) (hC : C ∈ targets g s m V) :
    C ⊆ reach g h (S \ C) ↔ C ⊆ reach g h (outside (targets g s m V) S) := by
  constructor
  · intro h₁ x hx
    obtain ⟨y,hy,hyx⟩ := mem_reach_iff.mp (h₁ hx)
    refine mem_reach_iff.mpr ⟨y,mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,?_⟩,hyx⟩
    intro hmem
    obtain ⟨E,hE,hyE⟩ := mem_members.mp hmem
    have hxE : x ∈ E :=
      reach_sub (target_closed hs hE) (singleton_subset_iff.mpr hyE) hyx
    have hEq : C = E :=
      ((mem_targets.mp hC).2.2 x hx).symm.trans ((mem_targets.mp hE).2.2 x hxE)
    exact (mem_sdiff.mp hy).2 (hEq.symm ▸ hyE)
  · intro h₁
    exact Subset.trans h₁ (reach_mono (sdiff_subset_sdiff Subset.rfl (members_sub hC)))

theorem covered_eq (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) :
    covered g s m h S =
    inside (targets g s m V) (reach g h (outside (targets g s m V) S)) := by
  unfold covered
  dsimp only
  rw [outside_found ht hV hS]
  ext C
  simp only [mem_inside, found_iff hV hS]
  exact ⟨fun ⟨⟨hC,_⟩,hh⟩ => ⟨hC,hh⟩,
    fun ⟨hC,hh⟩ => ⟨⟨hC,Subset.trans hh (reach_mono sdiff_subset)⟩,hh⟩⟩

/-- Covered groups are exactly those still observed after removing their own seeds.
This yields the same groups as removing seeds of all observed targets at once. -/
theorem erasure (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) :
    C ∈ covered g s m h S ↔
      C ∈ targets g s m V ∧ C ⊆ reach g h (S \ C) := by
  rw [covered_eq ht hV hS, mem_inside]
  exact and_congr_right fun hC => (external_iff hs hC).symm

/-- Full observations consist precisely of outside coverage and inside hits. -/
theorem detection (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) :
    found g s m h S = covered g s m h S ∪ hits (targets g s m V) S := by
  ext C
  rw [found_iff hV hS, mem_union, erasure hs ht hV hS, mem_hits]
  constructor
  · rintro ⟨hC,hh⟩
    by_cases h' : Disjoint C S
    · left
      rwa [sdiff_eq_self_of_disjoint h'.symm, and_iff_right hC]
    · exact Or.inr ⟨hC,h'⟩
  · rintro (⟨hC,hh⟩|⟨hC,hh⟩)
    · exact ⟨hC,Subset.trans hh (reach_mono sdiff_subset)⟩
    · exact ⟨hC,hit_found ht hC hh⟩

/-- Across the whole population, the outside seed pattern is unchanged by
arbitrary sampling within the targets. -/
theorem outside_union (hB : S ⊆ outside T V) (hI : S' ⊆ members T) :
    outside T (S ∪ S') = S := by
  ext x
  simp only [outside, mem_sdiff, mem_union]
  exact ⟨fun ⟨h₁,h₂⟩ => h₁.resolve_right (fun hin => h₂ (hI hin)),
    fun hx => ⟨Or.inl hx,(mem_sdiff.mp (hB hx)).2⟩⟩

theorem member_hits (hI : Disjoint S (members T)) :
    hits T (S ∪ S') = hits T S' := by
  ext C
  simp only [mem_hits, not_disjoint_iff]
  refine and_congr_right fun hC => ⟨?_,?_⟩
  · rintro ⟨x,hx,hx'⟩
    exact ⟨x,hx,(mem_union.mp hx').resolve_left fun hh =>
      disjoint_left.mp hI hh (members_sub hC hx)⟩
  · rintro ⟨x,hx,hx'⟩
    exact ⟨x,hx,mem_union.mpr (Or.inr hx')⟩

end SnowballReplay
