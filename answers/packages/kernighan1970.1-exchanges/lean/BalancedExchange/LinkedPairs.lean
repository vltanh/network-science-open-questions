module

public import BalancedExchange.MergedLoads

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n : ℕ} {x y : Layout q m n} {i j : Fin q}

/-- Valid unmerged assignments cannot improve equitable rows. A bonus
    on the first pair selects the fully merged pattern. Every strict
    improvement fills each level of divisible size. See `thm:link`. -/
theorem linked_pairs {L : Finset (Finset (Workers q m n))}
    (hq : 0 < q) (hm : 0 < m) (hn : 3 ≤ n) (lam : Hierarchy L) (rows : EvenRows L) :
    ∃ w : Workers q m n ⊕ Couple q → Workers q m n ⊕ Couple q → ℝ,
      (∀ u v, w u v = w v u) ∧ FourPoint (fun u v : Workers q m n => w (.inl u) (.inl v)) ∧
      StrongTriangle (fun u v : Workers q m n => w (.inl u) (.inl v)) ∧
      (∃ y : Layout q m n, Balanced y n ∧ cut w y < cut w (separate q m n)) ∧
      ∀ x : Layout q m n, Balanced x n → cut w x < cut w (separate q m n) →
        cut w (separate q m n) - cut w x = 1 ∧ obeys x ∧ (∀ i, merged x i) ∧
        ∀ S ∈ L, FreeSet S → ∀ t, #S = (m+q)*t → LevelLoad x S t := by
  let a : Fin q := ⟨0,hq⟩
  let b (x : Layout q m n) := together x (inr (first a)) (inr (second a))
  have b0 : b (separate q m n) = 0 := by simp [b, together, separate, first, second]
  have b1 : b (united q m n) = 1 := by simp [b, together, united, first, second]
  obtain ⟨P, sc, cost, rule⟩ := enforce_rules q m n
  have big : 2 ≤ n := by omega
  have lo (x : Layout q m n) (bal : Balanced x n) (px : P x = 0)
      (no : b x = 0) : profile L (separate q m n) ≤ profile L x := by
    have ok := (rule x).mp px
    refine no_merge big hm rows ok bal (fun i hi => ?_)
    have one : b x = 1 := (together_iff ..).mpr (cascade hn ok bal hi a)
    linarith
  obtain ⟨w, sym, four, strong, rep, imp, best⟩ :=
    force_best (b := b) lam sc (score_atom (first a) _) cost (fun _ => together_bit ..)
      (separate_balanced q m big) ((rule _).mpr (obeys_separate ..)) b0 lo
      ⟨_, united_balanced q m big, (rule _).mpr (obeys_united ..), b1⟩
  refine ⟨w, sym, four, strong, imp, fun x hx lt => ?_⟩
  obtain ⟨gain, px, yes, _⟩ := best x hx lt
  have ok := (rule x).mp px
  have all := cascade hn ok hx ((together_iff ..).mp yes)
  have opt (y : Layout q m n) (hy : Balanced y n) : cut w x ≤ cut w y := by
    by_contra! bad
    have := (best y hy (bad.trans lt)).1
    linarith
  exact ⟨gain, ok, all, fun _ hs away _ sz => merged_load sym rep lam hx ok all opt hs away sz⟩

end BalancedExchange
