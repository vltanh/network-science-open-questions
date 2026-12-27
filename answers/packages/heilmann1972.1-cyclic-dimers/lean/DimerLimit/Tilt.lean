module

public import DimerLimit.Boundary

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {a k : ℕ} {I : Type*} {c : Finset V → I} {B K r μ : ℝ}

noncomputable def weightSum (G : Edges V) (x : Finset V → ℝ) := ∑ e ∈ G, x e

noncomputable def tilt (b : Finset V → ℝ) (μ : ℝ) (e : Finset V) := b e + μ

noncomputable def grand (G : Edges V) (b : Finset V → ℝ) (μ : ℝ) :=
  pressure G (tilt b μ)

noncomputable def loss (G : Edges V) (b : Finset V → ℝ) (r μ : ℝ) :=
  grand G b μ - r*μ

theorem prod_tilt (G : Edges V) (x b : Finset V → ℝ) (μ : ℝ) :
    prodSum G x (tilt b μ) = prodSum G x b + weightSum G x * μ := by
  simp only [prodSum,tilt,weightSum,mul_add,sum_add_distrib,sum_mul]

theorem cost_tilt (G : Edges V) (x b : Finset V → ℝ) (μ : ℝ) :
    cost G x (tilt b μ) + prodSum G x b = loss G b (weightSum G x) μ := by
  rw [cost,prod_tilt,loss,grand]
  ring

theorem prod_dist (h : Box G y L) (x z : Finset V → ℝ) :
    prodSum G z y - prodSum G x y ≤ L * ∑ e ∈ G, |z e - x e| := by
  have r := dot_change h z x
  simpa only [abs_sub_comm (x _) (z _)] using r

theorem tilt_bound (sub : F ⊆ ensemble G) (n : F.Nonempty)
    (eq : x = profile F (tilt b μ)) (w : Finset V → ℝ)
    (u : Box G y L) (h : Box G b B) (r : ℝ) :
    log (total F (tilt b μ)) - r*μ ≤ cost G w y + prodSum G w b +
      (B + L) * (∑ e ∈ G, |w e - x e|) + μ * (weightSum G x - r) := by
  have f := supporting sub n (tilt b μ) y
  rw [← eq,prod_tilt] at f
  have q := prod_dist u x w
  have v := dot_change h x w
  rw [cost] at f ⊢
  linarith

def Movable (G : Edges V) [DecidableEq V] (c : Finset V → I) (K : ℝ) :=
  ∀ x z : Finset V → ℝ, ConstantOn G c x → majorized G c x → majorized G c z →
    ∃ w, ConstantOn G c w ∧ Edmonds G w ∧ majorized G c w ∧
      (∑ e ∈ G, w e) = (∑ e ∈ G, z e) ∧
      (∑ e ∈ G, |w e - x e|) ≤ K * |(∑ e ∈ G, x e) - ∑ e ∈ G, z e|

variable [DecidableEq V] [Fintype I]

theorem moved_estimate (g : Pairs G) (d : Degree G a) (o : OrbitClasses G c)
    (q : Movable G c K) (h : Box G b B) (pb : 0 ≤ B)
    (sub : F ⊆ ensemble G) (n : F.Nonempty) (eq : x = profile F (tilt b μ))
    (f : ConstantOn G c x) (target : majorized G c z) (rZ : weightSum G z = r)
    (k : ℕ) (α : ℝ) :
    log (total F (tilt b μ)) - r*μ ≤ loss G b r α + (#G : ℝ) *
      errorTerm a k (Fintype.card I) + (B + limitPrice a k (Fintype.card I)) *
      (K * |weightSum G x - r|) + μ * (weightSum G x - r) := by
  have p : majorized G c x := eq ▸ profile_majorized c sub n (tilt b μ)
  obtain ⟨w,v,cw,_,s,t⟩ := q _ _ f p target
  have sw : weightSum G w = r := s.trans rZ
  obtain ⟨y,u,bnd⟩ := boundary g d o cw v k
  have init := tilt_bound sub n eq w u h r
  have fin := cost_tilt G w b α
  rw [sw] at fin
  have r' : (∑ e ∈ G, |w e - x e|) ≤ K * |weightSum G x - r| := by rw [← rZ]; exact t
  apply init.trans
  have term := mul_le_mul_of_nonneg_left r' (add_nonneg pb (limit_pos a k (Fintype.card I)).le)
  linarith [bnd (tilt b α)]

end DimerLimit
