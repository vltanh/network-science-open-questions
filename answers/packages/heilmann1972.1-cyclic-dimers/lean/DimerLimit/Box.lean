module

public import DimerLimit.Gradient

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {I : Type*} {c : Finset V → I} {r : I → ℝ}

def cube (I : Type*) (L : ℝ) : Set (I → ℝ) :=
  Set.Icc (fun _ => -L) (fun _ => L)

def optimum (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ) (L : ℝ) (r : I → ℝ) :=
  r ∈ cube I L ∧ IsMinOn (fun t : I → ℝ => cost G x (fun e => t (c e))) (cube I L) r

theorem minimum_exists [Fintype I] (G : Edges V) (c : Finset V → I)
    (x : Finset V → ℝ) (p : 0 ≤ L) : ∃ r, optimum G c x L r := by
  have n : (cube I L).Nonempty := ⟨fun _ => 0,fun _ => neg_nonpos.mpr p,fun _ => p⟩
  exact isCompact_Icc.exists_isMinOn n (cost_cont G c x).continuousOn

theorem class_constant (G : Edges V) (c : Finset V → I) (r : I → ℝ) :
    ConstantOn G c (fun e => r (c e)) := fun _ _ _ _ h => congrArg r h

variable [DecidableEq I]

theorem class_dot (a : ConstantOn G c x) (he : e ∈ G) (d : ℝ) :
    prodSum G x (fun f => if c f = c e then d else 0) =
      #(fiber G c (c e)) * (x e * d) := by
  simp only [prodSum,mul_ite,mul_zero,← sum_filter]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro f hf
  rw [a _ (mem_filter.mp hf).1 _ he (mem_filter.mp hf).2]

theorem optimum.direction (p : optimum G c x L r) (o : OrbitClasses G c)
    (a : ConstantOn G c x) (he : e ∈ G)
    {d u : ℝ} (hu : 0 < u)
    (ok : ∀ t, 0 < t → t < u → -L ≤ r (c e) + t*d ∧ r (c e) + t*d ≤ L) :
    x e * d ≤ profile (ensemble G) (fun f => r (c f)) e * d := by
  let y (f) := r (c f)
  let z (f) := if c f = c e then d else 0
  have cmp (t : ℝ) (pt : 0 < t) (st : t < u) :
      cost G x (fun f => y f + 0*z f) ≤ cost G x (fun f => y f + t*z f) := by
    let v (i) := r i + t * if i = c e then d else 0
    have each (i) : -L ≤ v i ∧ v i ≤ L := by
      by_cases eq : i = c e
      · simpa [v,eq] using ok t pt st
      · simpa [v,eq] using (show -L ≤ r i ∧ r i ≤ L from ⟨p.1.1 i,p.1.2 i⟩)
    have h : v ∈ cube I L := ⟨fun i => (each i).1,fun i => (each i).2⟩
    simpa only [y,zero_mul,add_zero] using
      (show cost G x (fun f => r (c f)) ≤ cost G x (fun f => y f + t*z f) from p.2 h)
  have bound := sub_nonneg.mp (min_right hu cmp (cost_deriv G x y z))
  have m := profile_constant o (class_constant G c r)
  unfold z y at bound
  rw [class_dot a he,class_dot m he] at bound
  have non : 0 < #(fiber G c (c e)) := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  exact le_of_mul_le_mul_left bound (by exact_mod_cast non)

theorem optimum.upper [DecidableEq V] (p : optimum G c x L r)
    (g : Pairs G) (o : OrbitClasses G c) (a : ConstantOn G c x)
    (he : e ∈ G) (pos : exp (-L) ≤ x e) :
    profile (ensemble G) (fun f => r (c f)) e ≤ x e := by
  by_cases lo : -L < r (c e)
  · have h := p.direction o a he (d := -1) (u := r (c e) + L) (by linarith) (by
      intro t pt st
      constructor <;> linarith [show r (c e) ≤ L from p.1.2 _])
    simpa using h
  exact (edge_cap g he _).trans ((exp_le_exp.mpr (le_of_not_gt lo)).trans pos)

theorem optimum.lower (p : optimum G c x L r)
    (o : OrbitClasses G c) (a : ConstantOn G c x)
    (he : e ∈ G) (hi : r (c e) < L) :
    x e ≤ profile (ensemble G) (fun f => r (c f)) e := by
  have h := p.direction o a he (d := 1) (u := L - r (c e)) (by linarith) (by
    intro t pt st
    constructor <;> linarith [show -L ≤ r (c e) from p.1.1 _])
  simpa using h

end DimerLimit
