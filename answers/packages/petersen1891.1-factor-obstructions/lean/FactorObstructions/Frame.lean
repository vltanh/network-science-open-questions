module

public import FactorObstructions.Defect
public import FactorObstructions.Normalized

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

namespace Frame

open Gadget Barrier

variable {I : Type*} [Fintype I] {f : Nodes V E → Option I} {i j : I} {b k : Bool}

def present : Labels V E → ℝ :=
  Sum.elim (fun _ => 0) fun _ => 1

def frame (G : Graph V E) := (lift G).support present

lemma extract (gl : G.Loopless) {N : (frame G).Subgraph} (hn : N.IsPerfectMatching) :
    ∃ M, G.TwoFactor M := by
  obtain ⟨F,hf⟩ := matching_from_support
    (G := lift G) (x := present) hn
  refine ⟨project F,fun v => ?_⟩
  have hs : loop v ∉ F := by
    intro hv
    have := hf.positive _ hv
    exact lt_irrefl (0 : ℝ) this
  have ht := project_row gl hf v
  simp [mark,hs] at ht
  exact_mod_cast ht

omit [Fintype V] [Fintype E] in
lemma link_adj (G : Graph V E) (e : E) (b j : Bool) :
    (frame G).Adj (slot (owner G e b) j) (port e b) := by
  refine ⟨by simp [slot,port], link e b j, zero_lt_one, ?_, ?_⟩
  · exact .inl rfl
  exact .inr rfl

omit [Fintype V] [Fintype E] in
lemma pair_adj (G : Graph V E) (e : E) :
    (frame G).Adj (port e false) (port e true) :=
  ⟨by simp [port],pair e,zero_lt_one,.inl rfl,.inr rfl⟩

omit [Fintype V] [Fintype E] in
lemma adjacent_slot {w : Nodes V E} (h : (frame G).Adj (slot v b) w) :
    ∃ e j, owner G e j = v ∧ w = port e j := by
  obtain ⟨hn,a,hp,hh,ht⟩ := h
  rcases a with u|e|⟨e,j,k⟩
  · exact (lt_irrefl (0 : ℝ) hp).elim
  · simp [hits,lift,slot,port] at hh
  obtain ⟨hv,hk⟩ := (hits_link_slot G e j k b v).mp hh
  refine ⟨e,j,hv,?_⟩
  rcases ht with hl|hr
  · change slot (owner G e j) k = w at hl
    rw [hv,hk] at hl
    contradiction
  exact hr.symm

omit [Fintype V] [Fintype E] in
lemma adjacent_port {w : Nodes V E} (h : (frame G).Adj (port e b) w) :
    w = slot (owner G e b) false ∨ w = slot (owner G e b) true ∨ w = port e (!b) := by
  obtain ⟨hn,a,hp,hh,ht⟩ := h
  rcases a with v|a|⟨a,j,k⟩
  · exact (lt_irrefl (0 : ℝ) hp).elim
  · obtain rfl := (hits_pair G a e b).mp hh
    right; right
    rcases ht with hl|hr
    · change port a false = w at hl
      subst w
      cases b
      · contradiction
      rfl
    change port a true = w at hr
    subst w
    cases b
    · rfl
    contradiction
  obtain ⟨rfl,rfl⟩ := (hits_link_port G a e b j k).mp hh
  rcases ht with hl|hr
  · change slot (owner G a j) k = w at hl
    subst w
    cases k <;> simp
  exact (hn hr).elim

lemma twins (hf : Normal (frame G) f) (v : V) (b j : Bool) (h : f (slot v b) = none) :
    f (slot v j) = none := by
  refine hf.twin (fun w hw => ?_) h
  obtain ⟨e,k,rfl,rfl⟩ := adjacent_slot hw
  exact link_adj _ _ _ _

lemma deleted (hf : Normal (frame G) f) (e : E) (b : Bool) (h : f (port e b) = none) :
    f (port e (!b)) ≠ none ∧
      f (slot (owner G e b) false) ≠ f (slot (owner G e b) true) :=
  (hf.three (fun _ hw => adjacent_port hw) h).2.2

end Frame

end FactorObstructions.Graph
