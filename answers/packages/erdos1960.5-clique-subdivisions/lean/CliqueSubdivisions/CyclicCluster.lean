module

public import CliqueSubdivisions.CyclicProduct

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity Forest

variable {n : ℕ} {w z ε : ℝ}

lemma union_bound {Ω α : Type} [Fintype Ω] {p : Ω → ℝ} {P : Ω → Prop}
    (hp : ∀ x, 0 ≤ p x) (U : Finset α) (E : α → Ω → Prop)
    (h : ∀ x, P x → ∃ a ∈ U, E a x) :
    prob p P ≤ ∑ a ∈ U, prob p (E a) := by
  have h' := prob_union (A := P) (B := fun _ => False) hp U E (fun x hx _ => h x hx)
  simpa only [show prob p (fun _ => False) = 0 by simp [prob],zero_add] using h'

def bigTree (d : ℝ) (u : Fin n) (S : EdgeSet n) :=
  ∃ A ∈ ({u}ᶜ : Finset (Fin n)).powerset, d < (A.card:ℝ)+1 ∧ Rooted {u} A S

lemma root_sum (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hε : ε ≤ 1) (he : 32 ≤ ε*(n*z)) (u : Fin n) :
    prob (independent (w/(1+w))) (bigTree (ε*(n*z)) u) ≤
      n * (exp 5 * exp (-(ε/2048)*(n*z^3))) := by
  let y t := normalizer n w * ((((t : ℕ):ℝ)+1)^t*w^t*(1+w)^((n-t).choose 2))
  let f (A : Finset (Fin n)) := prob (independent (w/(1+w)))
    (fun S => ε*(n*z) < (A.card:ℝ)+1 ∧ Rooted {u} A S)
  let g (t : ℕ) := if ε*(n*z) < (t:ℝ)+1 then y t else 0
  let V : Finset (Fin n) := {u}ᶜ
  have hV : V.card = n-1 := by unfold V;rw [card_compl,card_singleton,Fintype.card_fin]
  have hg (A : Finset (Fin n)) (hA : A ⊆ V) : f A ≤ g A.card := by
    have hu : u ∉ A := fun hh => mem_compl.mp (hA hh) (mem_singleton_self _)
    unfold f g
    split
    · rename_i h
      simpa only [h,true_and] using
        (root_prob (A := A) hw u hu : prob _ _ ≤ y A.card)
    rename_i h
    simp [h,prob]
  have hu : 0 < n := Nat.zero_lt_of_lt u.isLt
  calc
    _ ≤ ∑ A ∈ V.powerset, f A :=
      union_bound (weight_pos hw) V.powerset
        (fun A S => ε*(n*z) < (A.card:ℝ)+1 ∧ Rooted {u} A S) (fun _ h => h)
    _ ≤ ∑ t ∈ range (V.card+1), (V.card.choose t:ℝ) * g t :=
      sum_powerset_bound V hg
    _ ≤ ∑ _t ∈ range n, exp 5 * exp (-(ε/2048)*(n*z^3)) := by
      rw [hV,Nat.sub_add_cancel hu]
      apply sum_le_sum
      intro t ht
      unfold g
      split
      · exact marked_bound hz hw hc hε he (mem_range.mp ht) (by assumption)
      rw [mul_zero]
      positivity
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

lemma cluster_bound (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hε : ε ≤ 1) (he : 32 ≤ ε*(n*z)) :
    prob (independent (w/(1+w))) (fun S : EdgeSet n =>
      ∃ v, ε*(n*z) < ((cluster S v).card:ℝ)) ≤
      n * (n * (exp 5 * exp (-(ε/2048)*(n*z^3)))) := by
  calc
    _ ≤ ∑ u : Fin n, prob (independent (w/(1+w))) (bigTree (ε*(n*z)) u) := by
      apply union_bound (weight_pos hw)
      rintro S ⟨v,hv⟩
      obtain ⟨u,hu,hr⟩ := cluster_root S v
      refine ⟨u,mem_univ _,_,mem_powerset.mpr ?_,?_,hr⟩
      · intro x hx
        exact mem_compl.mpr fun he' => (mem_erase.mp hx).1 (mem_singleton.mp he')
      rw [← Nat.cast_one,← Nat.cast_add,card_erase_add_one hu]
      exact hv
    _ ≤ ∑ _u : Fin n, n * (exp 5 * exp (-(ε/2048)*(n*z^3))) :=
      sum_le_sum fun u _ => root_sum hz hw hc hε he u
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end

end CliqueSubdivisions.Cyclic
