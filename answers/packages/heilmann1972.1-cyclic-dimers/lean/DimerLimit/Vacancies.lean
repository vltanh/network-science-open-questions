module

public import DimerLimit.Thermo

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable [DecidableEq V] {v u : V} {a : ℕ} {B μ : ℝ}

def snip (G : Edges V) (v : V) : Edges V := G.filter fun e => v ∉ e

def links [Fintype V] (G : Edges V) (v : V) : Finset V :=
  univ.filter fun u => ({u,v} : Finset V) ∈ G

theorem snip_sub : snip G v ⊆ G := filter_subset _ _

theorem Degree.snip (d : Degree G a) (v : V) : Degree (DimerLimit.snip G v) a := by
  intro u
  refine le_trans ?_ (d u)
  apply add_le_add_left
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨c,s⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨snip_sub c,s⟩

theorem snip_event (G : Edges V) (v : V) :
    ensemble (snip G v) = event G (fun M => free M v) := by
  ext M
  simp only [mem_ensemble,mem_event]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨⟨s.trans snip_sub,h⟩,fun _ e => (mem_filter.mp (s e)).2⟩
  · rintro ⟨⟨s,h⟩,f⟩
    exact ⟨fun e he => mem_filter.mpr ⟨s he,f _ he⟩,h⟩

theorem snip_joint (G : Edges V) (u v : V) (b : Finset V → ℝ)
    (hb : ∀ e ∈ G, 0 ≤ b e) :
    joint G b u v = vacancy G b v * vacancy (snip G v) b u := by
  have eq : event (snip G v) (fun M => free M u) =
      event G (fun M => free M u ∧ free M v) := by
    ext M
    simp only [event,mem_filter,snip_event,mem_ensemble]
    tauto
  have h : 0 < part (snip G v) b := part_pos (fun e he => hb e (snip_sub he))
  have vz : vacancy G b v = part (snip G v) b / part G b := by
    rw [part,snip_event]
    rfl
  rw [vz,vacancy,prob,eq,joint,prob]
  have hy := part_pos hb
  field_simp

variable [Fintype V]

@[simp] theorem mem_links : u ∈ links G v ↔ ({u,v} : Finset V) ∈ G := by
  simp [links]

theorem incident_eq (g : Pairs G) (v : V) :
    incident G v = (links G v).image (fun u => ({u,v} : Finset V)) := by
  ext e
  rw [incident,mem_filter,mem_image]
  constructor
  · rintro ⟨he,hv⟩
    obtain ⟨x,z,_,rfl⟩ := card_eq_two.mp (g _ he)
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨z,mem_links.mpr (by rwa [pair_comm]),pair_comm _ _⟩
    exact ⟨x,mem_links.mpr he,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨mem_links.mp h,by simp⟩

theorem neighbor_inj (g : Pairs G) (v : V) :
    Set.InjOn (fun u => ({u,v} : Finset V)) (links G v) := by
  intro x hx z _ eq
  have ne : x ≠ v := by
    rintro rfl
    have c := g _ (mem_links.mp hx)
    simp at c
  exact (insert_inj (s := ({v} : Finset V)) (by simpa using ne)).mp eq

theorem link_count (g : Pairs G) (d : Degree G a) (v : V) :
    (#(links G v) : ℝ) ≤ (2:ℝ)^a := by
  have h := d v
  rw [incident_eq g,card_image_of_injOn (neighbor_inj g v)] at h
  linarith

noncomputable def loadAt (G : Edges V) (b : Finset V → ℝ) (v : V) :=
  ∑ u ∈ links G v, exp (b {u,v}) * vacancy (snip G v) (activity b) u

theorem deletion (g : Pairs G) (b : Finset V → ℝ) (v : V) :
    vacancy G (activity b) v * (1 + loadAt G b v) = 1 := by
  let p := vacancy G (activity b) v
  have s : p = 1 - ∑ e ∈ incident G v, marginal G (activity b) e := by
    unfold p
    rw [vacancy_eq,slack,profile_eq]
  rw [incident_eq g, sum_image (neighbor_inj g v)] at s
  have c : (∑ u ∈ links G v, marginal G (activity b) {u,v}) = p * loadAt G b v := by
    rw [loadAt,mul_sum]
    apply sum_congr rfl
    intro u hu
    rw [marginal_eq (mem_links.mp hu),snip_joint _ _ _ _ (activity_nonneg G b)]
    unfold p activity
    ring
  rw [c] at s
  change p * _ = _
  linarith

end DimerLimit
