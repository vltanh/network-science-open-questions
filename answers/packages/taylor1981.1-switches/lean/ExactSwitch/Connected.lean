module

public import ExactSwitch.Frame
public import ExactSwitch.Labels
public import ExactSwitch.Obstructions
public import ExactSwitch.Simple

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

private lemma mixed {a b c d : V} (g : Thin k G) (s : Simple G) (f : Four a b c d)
    (eq : degree G = degree (frame a b c d)) : False := by
  obtain ⟨i,j,ij,z⟩ := g.missing
  have u := g.simple_degree s i
  have v := (holes_pos_iff G i).mpr ⟨j,ij,z⟩
  rw [eq] at u
  have w := f.degree i
  have h := g.card
  omega

omit [Fintype V] [DecidableEq V] in
private lemma allow_loops (g : Valid false G) : Valid true G := by
  refine ⟨g.symm, ?_⟩
  intro i
  exact ⟨0, g.diag i⟩

theorem Walk.allow_loops (w : Walk false k G H) : Walk true k G H := by
  induction w with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ s ih =>
    obtain ⟨g,x,h,y,a,b,c,d,_,e⟩ := s
    apply Relation.ReflTransGen.tail ih
    exact ⟨ExactSwitch.allow_loops g,x,ExactSwitch.allow_loops h,y,a,b,c,d,Or.inl rfl,e⟩

/-- At order k + 2 and maximum degree at most k + 1, independent switches
    suffice at exact connectivity k, even for pseudographs. `thm:connected` -/
theorem tightConnected (hn : Fintype.card V = k + 2)
    (g : Valid l G) (h : Valid l H) (eg : Exact G k) (eh : Exact H k)
    (hd : degree G = degree H) (hu : ∀ i, degree G i ≤ k + 1) :
    Walk false k G H := by
  obtain ⟨X,p,x,s⟩ := normalize (thin_of hn g eg hu)
  obtain ⟨Y,q,y,t⟩ := normalize (thin_of hn h eh (hd ▸ hu))
  have eq := p.degree_eq.trans (hd.trans q.degree_eq.symm)
  refine p.trans (Walk.trans ?_ q.reverse)
  rcases s with sx | ⟨a,b,c,d,f,rfl⟩ <;> rcases t with sy | ⟨i,j,u,v,w,rfl⟩
  · exact simple_connected x y sx sy eq
  · exact (mixed x sx w eq).elim
  · exact (mixed y sy f eq.symm).elim
  · exact frame_connected hn f w

end ExactSwitch
