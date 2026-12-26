module

public import PositiveDiameter.Reduction

public section

open Finset
open scoped Classical

namespace PositiveDiameter

lemma Projection.comp {U V W : Type*} {G : U → U → Prop} {H : V → V → Prop}
    {K : W → W → Prop} {π : U → V} {σ : V → W}
    (hp : Projection G H π) (hs : Projection H K σ) :
    Projection G K (σ ∘ π) := by
  refine ⟨hs.1.comp hp.1, ?_, ?_⟩
  · intro x y
    rw [hp.2.1, hs.2.1]
    by_cases h : π x = π y <;> simp [h]
  · intro x y h he
    by_cases e : π x = π y
    · obtain ⟨z, h₁, h₂⟩ := hp.2.2 x y h e
      obtain ⟨hn, hf|hf⟩ := (hs.2.1 _ _).mp h₁
      · exact hs.2.2 _ _ hn hf
      · obtain ⟨hn', hg|hg⟩ := (hs.2.1 _ _).mp h₂
        · exact hs.2.2 _ _ hn hg.symm
        · exact ⟨_, hf, hg⟩
    · exact hs.2.2 _ _ e he

universe u

variable {V : Type u} [Fintype V] {G : V → V → Prop} {n d : ℕ}

theorem capped_projection (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n) :
    ∃ (W : Type u) (_ : Fintype W) (H : W → W → Prop) (π : V → W),
      Projection G H π ∧ Loopless H ∧ Exact H n ∧
      n < Fintype.card W ∧ Fintype.card W ≤ n + 4*d + 3 ∧
      size H + d = upper (Fintype.card W) n ∧
      ∀ v, (block H (π v)).card = min (d + 2) (block G v).card := by
  suffices hu : ∀ m, Fintype.card V ≤ m →
      ∃ (W : Type u) (_ : Fintype W) (H : W → W → Prop) (π : V → W),
        Projection G H π ∧ Loopless H ∧ Exact H n ∧
        n < Fintype.card W ∧ Fintype.card W ≤ n + 4*d + 3 ∧
        size H + d = upper (Fintype.card W) n ∧
        ∀ v, (block H (π v)).card = min (d + 2) (block G v).card from
    hu _ le_rfl
  intro m
  induction m generalizing V with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk
    by_cases ha : ∀ v, (block G v).card ≤ d + 2
    · refine ⟨V, inferInstance, G, id, ⟨Function.surjective_id, ?_, ?_⟩, hl, h, hm,
        core_bound hn hm hl h hd ha, hd, fun v => (min_eq_right (ha v)).symm⟩
      · intro x y
        by_cases he : x = y
        · simp [he, hl y]
        · simp [he]
      · exact fun x y h he => False.elim (h he)
    push Not at ha
    obtain ⟨x, hx⟩ := ha
    let H := fun u v : {v // v ≠ x} => G u.val v.val
    have hh : Loopless H := fun u => hl _
    obtain ⟨he, hm', hd'⟩ := reduction hn hm hl h hd hx
    rw [← erase_order x] at hm' hd'
    obtain ⟨W, i, K, σ, hs, hkl, hke, hkm, hkb, hkd, hkc⟩ :=
      ih hm' hh he hd' (by rw [erase_order]; omega)
    obtain ⟨π, hp, hπ⟩ := erase_projection hl (x := x) (by omega)
    refine ⟨W, i, K, σ ∘ π, hp.comp hs, hkl, hke, hkm, hkb, hkd, ?_⟩
    intro v
    rw [Function.comp_apply, hkc, erase_block hp hπ]
    by_cases he : x ∈ block G v
    · rw [card_erase_of_mem he, (mem_block.mp he).block_eq]
      omega
    · rw [erase_eq_of_notMem he]

end PositiveDiameter
