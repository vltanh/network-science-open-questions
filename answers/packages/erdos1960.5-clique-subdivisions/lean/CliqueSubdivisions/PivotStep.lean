module

public import CliqueSubdivisions.PivotGraph

/-! The probability of failure at first success equals the mean number of
pivotal edges on the failure event divided by the step index. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n R D k : ℕ} {H : SimpleGraph (Fin R)} {L : ℝ}

def prefixLaw (m : Fin (n.choose 2)) (S : EdgeSet n) :=
  prob uniformOrder fun π => through π m = S

lemma prefix_const (m : Fin (n.choose 2)) (S T : EdgeSet n) (h : S.card = T.card) :
    prefixLaw m S = prefixLaw m T := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq S T h
  rw [map_eq_image] at hσ
  change S.image σ = T at hσ
  unfold prefixLaw prob
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro π
  have he : through (σ * π) m = (through π m).image σ := by
    rw [through,through,image_image];rfl
  simp only [Equiv.coe_mulLeft,he,← hσ,image_inj σ.injective,uniformOrder]
  split <;> simp_all

lemma prefix_expectation (m : Fin (n.choose 2)) (f : EdgeSet n → ℝ) :
    ∑ S, prefixLaw m S * f S = ∑ π, uniformOrder π * f (through π m) := by
  unfold prefixLaw prob
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma prefix_total (m : Fin (n.choose 2)) : ∑ S, prefixLaw m S = 1 := by
  simpa only [mul_one,uniform_sum] using prefix_expectation m fun _ => 1

def failure (H : SimpleGraph (Fin R)) (D k : ℕ) (L : ℝ) (m : Fin (n.choose 2))
    (π : Ordering n) :=
  atStep (hubs D (demand H D)) π m ∧ good D R k L (through π m) ∧ ¬ occurs H (through π m)

lemma step_charge (H : SimpleGraph (Fin R)) (D k : ℕ) (L : ℝ) (m : Fin (n.choose 2)) :
    ((m.val:ℝ)+1) * prob uniformOrder (failure H D k L m) =
      ∑ S, prefixLaw m S * charge H D k L S := by
  let c := (Fintype.card (Ordering n) : ℝ)⁻¹
  let w (S : EdgeSet n) := if good D R k L S ∧ ¬ occurs H S then c else 0
  rw [prefix_expectation]
  refine Eq.trans ?_ ((reverse_sum (hubs D (demand H D)) (hubs_mono _ _) m w).trans ?_)
  · congr 1
    unfold prob
    apply sum_congr rfl
    intro π _
    by_cases hp : atStep (hubs D (demand H D)) π m
    · simp only [failure,hp,true_and,↓reduceIte]
      rfl
    simp [failure,hp]
  apply sum_congr rfl
  intro π _
  unfold w charge
  split <;> simp [uniformOrder,c,Ordering,mul_comm]

lemma failure_bound (hH : ∀ i, 2 ≤ deg H i) (hd : ∀ i, deg H i ≤ D) (hD : 4 ≤ D)
    (hk : 65536*(max D R+1)^4 ≤ k) (hl : 0 ≤ L) (m : Fin (n.choose 2)) :
    ((m.val:ℝ)+1) * prob uniformOrder (failure H D k L m) ≤ fee H D k L := by
  rw [step_charge]
  exact finite_charge hH hd hD hk hl (prefixLaw m)
    (fun _ => prob_nonneg uniform_nonneg _) (prefix_total m) (prefix_const m)

def success (H : SimpleGraph (Fin R)) (D : ℕ) (π : Ordering n) :=
  ∃ m, arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m

lemma success_of_first (hH : ∀ i, 2 ≤ deg H i) {π : Ordering n} {m : ℕ}
    (hf : arrives (hubs D (demand H D)) π m) (ho : occurs H (reveal π m)) :
    success H D π := by
  refine ⟨m,hf,ho,?_⟩
  rintro i hi ⟨l,hl⟩
  exact hf.2 _ hi (necessary H _ l hH hl D)

def covered (D R b k : ℕ) (L : ℝ) (I : Finset (Fin (n.choose 2))) (π : Ordering n) :=
  ∃ m ∈ I, arrives (hubs D b) π (m.val+1) ∧ good D R k L (through π m)

lemma window_le (hH : ∀ i, 2 ≤ deg H i) (D k : ℕ) (L : ℝ) (I : Finset (Fin (n.choose 2))) :
    prob uniformOrder (covered D R (demand H D) k L I) ≤
      prob uniformOrder (success (n := n) H D) +
        ∑ m ∈ I, prob uniformOrder (failure H D k L m) := by
  apply prob_union uniform_nonneg
  rintro π ⟨m,hm,hf,hg⟩ hs
  refine ⟨m,hm,arrives_step hf,hg,?_⟩
  rw [← reveal_step]
  exact fun ho => hs (success_of_first hH hf ho)

end

end CliqueSubdivisions.Pivot
