module

public import DimerLimit.Periodic

@[expose] public section

open Finset

namespace DimerLimit

variable {X V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    {G : Edges V} {H : Edges W} {b : Finset V → ℝ} {c : Finset W → ℝ}
    {L : ℕ → Set X} {R k r : ℕ} {p : X → V} {q : X → W} {x z : X}

def Lifts (L : ℕ → Set X) (R : ℕ) (p : X → V) (q : X → W)
    (G : Edges V) (b : Finset V → ℝ) (H : Edges W) (c : Finset W → ℝ) :=
  ∀ i < R, ∀ x ∈ L i, ∀ v ∈ links G (p x), ∃ z ∈ L (i+1),
    p z = v ∧ q z ∈ links H (q x) ∧ b {v,p x} = c {q z,q x}

theorem Lifts.snip (l : Lifts L R p q G b H c) (m : Monotone L)
    (iq : Set.InjOn q (L R)) (hz : z ∈ L R) :
    Lifts L R p q (DimerLimit.snip G (p z)) b (DimerLimit.snip H (q z)) c := by
  intro i hi x hx v h
  obtain ⟨a,t⟩ := mem_filter.mp (mem_links.mp h)
  obtain ⟨u,hu,rfl,e,f⟩ := l i hi x hx v (mem_links.mpr a)
  refine ⟨u,hu,rfl,mem_links.mpr (mem_filter.mpr ⟨mem_links.mp e,?_⟩),f⟩
  simp only [mem_insert,mem_singleton] at t ⊢
  exact fun h => t (h.imp (fun y => congrArg p (iq hz (m hi hu) y))
    (fun y => congrArg p (iq hz (m hi.le hx) y)))

theorem lifting_agree (m : Monotone L) (ip : Set.InjOn p (L R)) (iq : Set.InjOn q (L R))
    (l : Lifts L R p q G b H c) (l' : Lifts L R q p H c G b)
    (kr : k+r ≤ R) (hx : x ∈ L k) : Agree b c r G (p x) H (q x) := by
  have : Nonempty X := ⟨x⟩
  induction r generalizing k x G H with
  | zero => exact trivial
  | succ r ih =>
    have s : k < R := by omega
    have hz : x ∈ L R := m s.le hx
    let f := fun v => q (Function.invFunOn p (L R) v)
    have eq (z : X) (h : z ∈ L (k+1)) : f (p z) = q z :=
      congrArg q (ip.leftInvOn_invFunOn (m s h))
    rw [Agree]
    refine ⟨f,⟨?_,?_,?_⟩,?_⟩
    · intro v hv
      obtain ⟨z,hz,rfl,u,_⟩ := l k s x hx v hv
      rw [eq _ hz]
      exact u
    · intro u hu v hv e
      obtain ⟨i,hi,rfl,_⟩ := l k s x hx u hu
      obtain ⟨j,hj,rfl,_⟩ := l k s x hx v hv
      rw [eq i hi,eq j hj] at e
      exact congrArg p (iq (m s hi) (m s hj) e)
    · intro v hv
      obtain ⟨z,hu,rfl,u,_⟩ := l' k s x hx v hv
      exact ⟨p z,u,eq z hu⟩
    · intro v hv
      obtain ⟨z,hu,rfl,_,e⟩ := l k s x hx v hv
      rw [eq z hu]
      exact ⟨e,ih (l.snip m iq hz) (l'.snip m ip hz) (by omega : k+1+r ≤ R) hu⟩

end DimerLimit
