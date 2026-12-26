module

public import PositiveDiameter.Degrees

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} {G : V → V → Prop} {m n d : ℕ} {x : V}

lemma clone_loopless (hl : Loopless G) (x : V) : Loopless (clone G x) := by
  intro v
  cases v with
  | none => exact id
  | some u => exact hl u

theorem clone_projection (hl : Loopless G) (ht : ∃ y, G x y ∧ G y x) :
    Projection (clone G x) G (fun v => v.getD x) := by
  refine ⟨fun v => ⟨some v, rfl⟩, ?_, ?_⟩
  · intro a b
    cases a with
    | none => cases b <;> simp [clone]
    | some u =>
      cases b with
      | none => simp [clone]
      | some v =>
        by_cases h : u = v
        · subst v; simp [clone, hl u]
        · simp [clone, h]
  · intro a b h he
    cases a with
    | none => exact ht
    | some u =>
      cases b with
      | none =>
        have hux : u = x := he
        subst u
        exact ht
      | some v => exact False.elim (h (congrArg some he))

lemma upper_step (hm : n < m) (hn : 3 ≤ n) :
    upper (m+1) n + (n-2) = upper m n + 2*m := by
  have h₁ := Nat.mul_le_mul_left n (show n - 1 ≤ m - 1 by omega)
  have h₂ := Nat.mul_le_mul (show n - 2 ≤ m - 1 by omega)
    (show m - n - 1 ≤ m - n by omega)
  have h₃ : n * (m-1) + (m-1) * (m-n) = m * (m-1) := by
    rw [Nat.mul_comm n, ← Nat.mul_add, Nat.add_sub_cancel' hm.le, Nat.mul_comm]
  have h₄ : (m+1) * (m+1-1) = m * (m-1) + 2*m := by
    obtain ⟨k, h⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
    rw [h, Nat.add_sub_cancel, Nat.add_comm 1, Nat.add_sub_cancel]
    ring
  unfold upper
  rw [h₄, show m+1-n-1 = (m-n-1)+1 by omega, Nat.mul_add, Nat.mul_one]
  omega

variable [Fintype V]

lemma has_twin (hx : 2 ≤ (block G x).card) :
    ∃ y, G x y ∧ G y x := by
  obtain ⟨a, ha, b, hb, he⟩ := one_lt_card.mp hx
  by_cases hh : x = a
  · have ht := mem_block.mp hb
    have hn : x ≠ b := by rw [hh]; exact he
    exact ⟨b, ht.adj hn, ht.symm.adj (Ne.symm hn)⟩
  · have ht := mem_block.mp ha
    exact ⟨a, ht.adj hh, ht.symm.adj (Ne.symm hh)⟩

theorem growth (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hx : d + 2 ≤ (block G x).card) :
    Loopless (clone G x) ∧ Exact (clone G x) n ∧
      size (clone G x) + d = upper (Fintype.card (Option V)) n := by
  have hp := clone_projection hl (has_twin (x := x) (by omega))
  refine ⟨clone_loopless hl _, (exact_projection hn hl hp).mpr h, ?_⟩
  obtain ⟨P, hf⟩ := profile_exists (by omega) hl h
  have he := deficit hn hm hf
  have hi := level_degree hn hf (x := x) (by omega)
  have hs := upper_step hm hn
  rw [clone_size, Fintype.card_option]
  omega

theorem deletion_size (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hx : d + 3 ≤ (block G x).card) :
    n < Fintype.card V - 1 ∧ without G x + d = upper (Fintype.card V - 1) n := by
  obtain ⟨P, hf⟩ := profile_exists (by omega) hl h
  have he := deficit hn hm hf
  have hi := level_degree hn hf (x := x) (by omega)
  have ha := many_extras hn hf (x := x) (by omega)
  have hb := card_le_card (inter_subset_right (s₁ := block G x) (s₂ := P.extras))
  have ho := order P (by omega)
  have hj : P.diag ≤ 1 := by unfold Profile.diag; split <;> omega
  have hm' : n < Fintype.card V - 1 := by omega
  have hs := upper_step hm' hn
  rw [Nat.sub_add_cancel (by omega)] at hs
  have hw := without_size hl x
  omega

end PositiveDiameter
