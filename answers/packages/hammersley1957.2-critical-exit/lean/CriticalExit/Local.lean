module

public import CriticalExit.Growth

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {I V : Type*} {p a b d f : ℝ} {n M : ℕ}

lemma avg_count (g : I → Bond V) (s : Finset I) (p : ℝ) (B Y : Finset V) (x : V) :
    avg p s (fun o => (#(Y.filter (Wet g o B x)) : ℝ)) = exits g s p B Y x := by
  unfold avg exits prob
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  simp only [mul_ite,mul_one,mul_zero]

lemma avg_moment (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : Finset I)
    {k : Finset I → ℕ}
    (h1 : ∀ o ⊆ s, b^k o ≤ 1 + d * k o) (hd : 0 ≤ d)
    (hf : avg p s (fun o => (k o : ℝ)) ≤ f) :
    avg p s (fun o => b^k o) ≤ 1 + d*f := by
  refine le_trans (avg_mono hp h1) ?_
  rw [avg_add, avg_const, avg_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hf hd)

namespace Medium
variable (G : Medium V I) {s : Finset I} {x : V}

lemma keep_local {o : Finset I} {B : Finset V} {v : V} (w : Wet G.edge o B x v) :
    Wet G.edge (o ∩ G.incident B) B x v := by
  induction w with
  | start => exact .start
  | @step u v i _ hu hi ha ih =>
    exact .step ih hu
      (mem_inter.mpr ⟨hi,mem_biUnion.mpr ⟨u,hu,(G.lists u i).mpr ⟨v,ha⟩⟩⟩) ha

lemma fresh_mean (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : Finset I) (n : ℕ) (x : V)
    (U : Finset V) :
    avg p s (fun o => (#(G.fresh n U x o) : ℝ)) ≤
      exits G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x := by
  let t := G.incident (G.ball x n)
  rw [← avg_count, ← avg_restrict p (subset_union_left (s₂ := t) (s₁ := s)),
    ← avg_restrict p (subset_union_right (s₁ := s) (s₂ := t))]
  refine avg_mono hp fun o _ => Nat.cast_le.mpr (card_le_card ?_)
  intro v hv
  obtain ⟨hl,hw⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨(mem_inter.mp hl).1,G.keep_local (hw.mono inter_subset_left inter_subset_left)⟩

theorem fresh_power (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : Finset I) (U : Finset V)
    (cap : ∀ u, #(G.layer u n) ≤ M) (hd : 0 ≤ d)
    (line : ∀ k : ℕ, k ≤ M → b^k ≤ 1 + d*k)
    (hf : exits G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x ≤ f)
    (limit : 1 + d*f ≤ a) :
    avg p s (fun o => b^#(G.fresh n U x o)) ≤ a := by
  apply le_trans _ limit
  refine avg_moment hp s ?_ hd ((G.fresh_mean hp s n x U).trans hf)
  intro o _
  exact line _ ((G.count_bound o n U x).trans ((card_filter_le _ _).trans (cap x)))

end Medium
end CriticalExit
