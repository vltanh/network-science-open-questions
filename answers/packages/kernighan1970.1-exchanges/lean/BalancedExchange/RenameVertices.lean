module

public import BalancedExchange.PairCycle

@[expose] public section
open Finset
namespace BalancedExchange

variable {X Y B : Type} [DecidableEq B] [Fintype X] [Fintype Y] [Fintype B]
  {p q : Y → B} {n d : ℕ} {w : Y → Y → ℝ}

omit [Fintype B] in
theorem relabel_nodes (e : X ≃ Y) (p : Y → B) (n : ℕ) :
    Balanced (p ∘ e) n ↔ Balanced p n := by
  have eq (i : B) : #(block (p ∘ e) i) = #(block p i) :=
    card_equiv e (fun x => by rw [in_block, in_block]; rfl)
  simp only [Balanced, eq]

omit [Fintype B] in
theorem cut_nodes (e : X ≃ Y) (p : Y → B) (w : Y → Y → ℝ) :
    cut (fun a b => w (e a) (e b)) (p ∘ e) = cut w p :=
  Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl

omit [Fintype B] in
theorem edits_nodes (e : X ≃ Y) (p q : Y → B) :
    edits (p ∘ e) (q ∘ e) = edits p q :=
  card_equiv e (fun x => by simp)

omit [Fintype B] in
theorem changed_nodes (e : X ≃ Y) (p q : Y → B) :
    changed (p ∘ e) (q ∘ e) = changed p q := by
  unfold changed
  congr 1
  ext i
  simp only [mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨v, h, g⟩
    exact ⟨_, h, g⟩
  · rintro ⟨v, h, g⟩
    exact ⟨e.symm v, by simpa using h, by simpa using g⟩

theorem distant_nodes (e : X ≃ Y) (far : Distant w p n d) :
    Distant (fun a b => w (e a) (e b)) (p ∘ e) n d := by
  obtain ⟨hp, pair, ⟨q, hq, better⟩, low⟩ := far
  have all (x : X → B) : ∃ y : Y → B, x = y ∘ e :=
    ⟨x ∘ e.symm, by funext v; simp⟩
  refine ⟨(relabel_nodes e _ _).mpr hp, ?_, ⟨q ∘ e, (relabel_nodes e _ _).mpr hq, ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := all x
    rw [relabel_nodes, changed_nodes, cut_nodes, cut_nodes]
    exact pair y
  · rwa [cut_nodes, cut_nodes]
  · intro x
    obtain ⟨y, rfl⟩ := all x
    simp only [relabel_nodes, cut_nodes, edits_nodes, changed_nodes]
    exact low y

def node_option (V : Type) : (V ⊕ Unit) ≃ Option V where
  toFun := Sum.elim some (fun _ => none)
  invFun a := a.elim (.inr ()) Sum.inl
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

theorem small_range {k n d : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (small : k = 3 ∨ n = 2 ∧ d = 2) : FarExample k n d := by
  obtain ⟨w, z, x, y, sym, _, _, _, strong, four, hx, pair, hy, gain,
    _, _, lower⟩ := sharp_radius hn (show 2 ≤ k-1 by omega)
  have size : Fintype.card (Option (Fin (k-1))) = k := by simp; omega
  have far : Distant (joined w z) x n d := by
    refine ⟨hx, pair, ⟨y, hy, gain⟩, fun t ht lt => ?_⟩
    obtain ⟨val, ed, ch⟩ := lower t ht lt
    refine ⟨val, ?_, ?_⟩ <;> rw [size] <;>
      rcases small with eq | ⟨eq, eq'⟩ <;> subst_vars <;> norm_num <;> omega
  have sw : ∀ a b, joined w z a b = joined w z b a := by
    intro a b
    cases a <;> cases b <;> first | rfl | apply sym
  let e := node_option (Lane n (Fin (k-1)))
  exact far_of_symmetric (E := Unit) size (by simp; omega)
    (fun a b => sw (e a) (e b)) four strong (distant_nodes e far)

end BalancedExchange
