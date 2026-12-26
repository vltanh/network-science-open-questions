module

public import CriticalExit.Gate

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit


variable {V I : Type*}

namespace Medium
variable (G : Medium V I) {x y : V} {n M : ℕ}

lemma balls_reverse (symm : ∀ (i : I) (u v : V), (G.edge i).allows u v →
    ∃ j, (G.edge j).allows v u) (h : y ∈ G.ball x n) : x ∈ G.ball y n := by
  induction n generalizing y with
  | zero =>
    have e : y = x := by simpa [ball] using h
    exact e ▸ G.center _ _
  | succ n ih =>
    rcases (G.ball_step _ _ _).mp h with h|⟨z,hz,i,hi⟩
    · exact G.ball_grow _ _ (ih h)
    obtain ⟨j,hj⟩ := symm i z y hi
    exact G.ball_shift hj n (ih hz)

theorem degree_cap (symm : ∀ (i : I) (u v : V), (G.edge i).allows u v →
    ∃ j, (G.edge j).allows v u) (infinite : ∀ k, (G.layer x k).Nonempty)
    (cap : ∀ u, #(G.layer u n) ≤ M) : #(G.layer x 0) ≤ 3*M := by
  cases n with
  | zero => have := cap x; omega
  | succ n =>
    obtain ⟨c,hc⟩ := infinite (n+2)
    obtain ⟨b,hb,i,hi⟩ := G.previous hc
    obtain ⟨a,ha,j,hj⟩ := G.previous hb
    obtain ⟨k,hk⟩ := symm i _ _ hi
    obtain ⟨l,hl⟩ := symm j _ _ hj
    have sub : G.layer x 0 ⊆ G.layer a (n+1) ∪ G.layer b (n+1) ∪ G.layer c (n+1) := by
      intro y hy
      have hya := G.ball_add (G.balls_reverse symm (mem_sdiff.mp ha).1) (mem_sdiff.mp hy).1
      by_cases ya : y ∈ G.ball a (n+1)
      · by_cases yb : y ∈ G.ball b (n+1)
        · refine mem_union_right _ (mem_sdiff.mpr ⟨G.ball_shift hk _ yb,fun e => ?_⟩)
          have g := G.ball_add (mem_sdiff.mp hy).1 (G.balls_reverse symm e)
          rw [Nat.add_comm 1] at g
          exact (mem_sdiff.mp hc).2 g
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨G.ball_shift hl _ ya,yb⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hya,ya⟩))
    have e := card_le_card sub
    have ab := card_union_le (G.layer a (n+1)) (G.layer b (n+1))
    have abc := card_union_le (G.layer a (n+1) ∪ G.layer b (n+1)) (G.layer c (n+1))
    have := cap c
    have := cap b
    have := cap a
    omega

end Medium

/-- Sparse tests suffice when each test with a substantial survival probability
has a uniform chance of stopping before the next test. -/
theorem uniform_decay {A : V → ℕ → ℝ}
    (bound : ∀ v, A v 0 ≤ 1) (mono : ∀ v, Antitone (A v))
    (loss : ∀ t : ℝ, 0 < t → ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, ∃ m ≥ n, ∀ v,
      t ≤ A v m → A v m + d ≤ A v n) :
    ∀ t : ℝ, 0 < t → ∃ n, ∀ v, A v n < t := by
  intro t ht
  obtain ⟨d,hd,step⟩ := loss t ht
  have iter (i : ℕ) : ∃ n, ∀ v, t ≤ A v n → A v n + i*d ≤ 1 := by
    induction i with
    | zero => exact ⟨0,fun v _ => by simpa using bound v⟩
    | succ i ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hm,k⟩ := step n
      refine ⟨m,fun v h => ?_⟩
      rw [Nat.cast_succ]
      linarith [hn v (h.trans (mono v hm)),k v h]
  obtain ⟨i,hi⟩ := exists_nat_gt (1/d)
  obtain ⟨n,hn⟩ := iter i
  refine ⟨n,fun v => ?_⟩
  by_contra! h
  linarith [hn v h,(div_lt_iff₀ hd).mp hi]

end CriticalExit
