module

public import SparseColours.Quadratic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {x : Graph V} {u v w : V}

/-- The vertices cannot be separated by a cut without crossing edges. -/
def linked (x : Graph V) (u v : V) : Prop :=
  ∀ S : V → Prop, S u → (∀ e ∈ x, S e.val.1 ↔ S e.val.2) → S v

lemma self_link (x : Graph V) (u : V) : linked x u u := fun _ hu _ => hu

lemma transport_link (e : Pair V) (he : e ∈ x) (u : V) :
    linked x u e.val.1 ↔ linked x u e.val.2 := by
  constructor
  · exact fun h S hu hs => (hs e he).mp (h S hu hs)
  · exact fun h S hu hs => (hs e he).mpr (h S hu hs)

lemma open_link (h : linked x u w) (hw : u ≠ w) :
    ∃ e ∈ x, incident u e = true ∧ linked (x.erase e) (other u e) w := by
  let S := fun v => u = v ∨ ∃ e ∈ x, incident u e = true ∧ linked (x.erase e) (other u e) v
  have hl (e : Pair V) (he : e ∈ x) : S e.val.1 ↔ S e.val.2 := by
    by_cases hi : incident u e = true
    · rcases (incident_iff _ _).mp hi with hu|hu
      · have ht : other u e = e.val.2 := by simp [other,hu]
        exact iff_of_true (.inl hu) (.inr ⟨e,he,hi,ht ▸ self_link _ _⟩)
      · have ht : other u e = e.val.1 := by simp [other,hu,(ends e).symm]
        exact iff_of_true (.inr ⟨e,he,hi,ht ▸ self_link _ _⟩) (.inl hu)
    have hh (d : Pair V) (hd : incident u d = true) :
        linked (x.erase d) (other u d) e.val.1 ↔ linked (x.erase d) (other u d) e.val.2 := by
      have hne : e ≠ d := by rintro rfl; contradiction
      exact transport_link e ((Multiset.mem_erase_of_ne hne).mpr he) _
    have h₁ : u ≠ e.val.1 := fun hk => hi ((incident_iff _ _).mpr (.inl hk))
    have h₂ : u ≠ e.val.2 := fun hk => hi ((incident_iff _ _).mpr (.inr hk))
    constructor
    · rintro (h' | ⟨d,hx,hd,h'⟩)
      · exact (h₁ h').elim
      exact .inr ⟨d,hx,hd,(hh d hd).mp h'⟩
    · rintro (h' | ⟨d,hx,hd,h'⟩)
      · exact (h₂ h').elim
      exact .inr ⟨d,hx,hd,(hh d hd).mpr h'⟩
  exact (h S (.inl rfl) hl).resolve_left hw


def connectedAt (u v : V) (x : Graph V) := if linked x u v then (1:ℝ) else 0

def cluster (u : V) (x : Graph V) := ∑ v, connectedAt u v x

lemma connected_nn (u v : V) (x : Graph V) : 0 ≤ connectedAt u v x := by
  unfold connectedAt
  split <;> simp

lemma mark_lower {E : Type} {T : Multiset E → E → ℝ} (h : ∀ y e, 0 ≤ T y e)
    {x : Multiset E} {e : E} (he : e ∈ x) : T (x.erase e) e ≤ mark T x := by
  conv_rhs => rw [← Multiset.cons_erase he,mark_cons]
  exact le_add_of_nonneg_right (mark_nonneg (fun _ _ => h _ _) _)

lemma first_link (x : Graph V) (u v : V) :
    connectedAt u v x ≤ (if u = v then (1:ℝ) else 0) +
      mark (fun y e => flag (incident u) e * connectedAt (other u e) v y) x := by
  have nn (y : Graph V) (e : Pair V) :
      0 ≤ flag (incident u) e * connectedAt (other u e) v y :=
    mul_nonneg (by unfold flag; split <;> simp) (connected_nn _ _ _)
  by_cases he : u = v
  · subst v
    rw [ite_eq_left rfl,connectedAt,ite_eq_left (self_link x u)]
    exact le_add_of_nonneg_right (mark_nonneg nn _)
  rw [ite_eq_right he,zero_add]
  by_cases h : linked x u v
  · obtain ⟨d,hd,hi,hl⟩ := open_link h he
    refine le_trans ?_ (mark_lower nn hd)
    have hx : @Multiset.erase (Pair V) (fun a b => Classical.propDecidable (a=b)) x d =
        x.erase d := by congr 1; exact Subsingleton.elim _ _
    rw [hx]
    simp [connectedAt,h,flag,hi,hl]
  rw [connectedAt,ite_eq_right h]
  exact mark_nonneg nn _

lemma mark_sum {E : Type} (T : V → Multiset E → E → ℝ) (x : Multiset E) :
    ∑ v, mark (T v) x = mark (fun y e => ∑ v, T v y e) x := by
  induction x using Multiset.induction_on generalizing T with
  | empty => simp
  | cons e x ih =>
    simp only [mark_cons,sum_add_distrib]
    rw [ih]

lemma reach_size (u : V) (x : Graph V) :
    cluster u x ≤ 1 + mark (fun y e => flag (incident u) e * cluster (other u e) y) x := by
  refine (sum_le_sum fun v _ => first_link x u v).trans_eq ?_
  simp only [sum_add_distrib,mark_sum,← mul_sum]
  simp [cluster]

end SparseColours.Occ
