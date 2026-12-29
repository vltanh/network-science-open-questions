module

public import LastCycles.EdgeCost

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}
variable {f : Layout V r l} {u : Slot r l} {a : Slot r l → Fin (y+1)}

def pairSet (f : Layout V r l) (u : Slot r l) : Finset (V × V) :=
  {(f u,f (nxt u)),(f (nxt u),f u)}

omit [Fintype V] in
lemma mem_pairSet : (v,w) ∈ pairSet f u ↔
    f u = v ∧ f (nxt u) = w ∨ f u = w ∧ f (nxt u) = v := by
  simp [pairSet,eq_comm,and_comm]

omit [Fintype V] in
lemma unique_pair (hl : 3 ≤ l) {p : V × V} {z : Slot r l}
    (hu : p ∈ pairSet f u) (hz : p ∈ pairSet f z) : u = z := by
  rcases p with ⟨v,w⟩
  rcases mem_pairSet.mp hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases mem_pairSet.mp hz with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact f.injective (h₁.trans h₃.symm)
  · have hx := f.injective (h₁.trans h₄.symm)
    have hy := f.injective (h₂.trans h₃.symm)
    exact (nxt_twice_ne hl u (by rw [hy,hx])).elim
  · have hx := f.injective (h₁.trans h₄.symm)
    have hy := f.injective (h₂.trans h₃.symm)
    exact (nxt_twice_ne hl u (by rw [hy,hx])).elim
  exact f.injective (h₁.trans h₃.symm)

lemma edge_outside (d : ℕ) (G : Graph V) (T : Stamps V y)
    (a : Slot r l → Fin (y+1)) (x z : ℝ) (hp : (v,w) ∉ pairSet f u) :
    edge d f a (link G v w) (write T x v w) z u = edge d f a G T z u := by
  rw [mem_pairSet] at hp
  simp only [edge,link,write,hp,ite_false,or_false]

lemma edge_inside (d : ℕ) (s : Simple G) (T : Stamps V y)
    (a : Slot r l → Fin (y+1)) (x z : ℝ) (he : (v,w) ∈ options d univ G)
    (hp : (v,w) ∈ pairSet f u) :
    edge d f a (link G v w) (write T x v w) z u = if deployed f a G x u then 1 else 0 := by
  have hm : ¬G (f u) (f (nxt u)) := by
    rcases mem_pairSet.mp hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
      exact (mem_options.mp he).2.2.2
    rw [h₁,h₂]
    exact (mem_options.mp (flip_option s he)).2.2.2
  rw [mem_pairSet] at hp
  simp [edge,link,write,hp,deployed,hm]

lemma edge_transition (s : Stage d i G) (hp : (v,w) ∈ options d univ G)
    (hl : 3 ≤ l) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (T : Stamps V y) (x : ℝ) :
    edges d f a (link G v w) (write T x v w) (x+stepSize d G) ≤
      edges d f a G T (x+stepSize d G) +
      ∑ u, if (v,w) ∈ pairSet f u then payment d f a G T x u else 0 := by
  by_cases h : ∃ u, (v,w) ∈ pairSet f u
  · obtain ⟨u,h⟩ := h
    refine le_add_of_nonneg_of_le (edges_nonneg _ _ _ _ _ _) ?_
    rw [sum_eq_single_of_mem u (mem_univ _),ite_eq_left h]
    · rw [edges,← mul_prod_erase univ _ (mem_univ u),edge_inside d s.valid.simple _ _ _ _ hp h,
        payment]
      split
      · rw [one_mul]
        refine le_of_eq (prod_congr rfl ?_)
        intro z hz
        exact edge_outside _ _ _ _ _ _ (fun hh => (mem_erase.mp hz).1 (unique_pair hl hh h))
      simp
    intro z _ hz
    exact ite_eq_right (fun hh => hz (unique_pair hl hh h))
  push Not at h
  simp only [h,ite_false,sum_const_zero,add_zero,edges]
  exact le_of_eq (prod_congr rfl (fun u _ => edge_outside _ _ _ _ _ _ (h u)))

def spent (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) (p : V × V) :=
  ∑ u, if p ∈ pairSet f u then payment d f a G T x u else 0

lemma spent_nonneg (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) (p : V × V) :
    0 ≤ spent d f a G T x p := by
  exact sum_nonneg fun _ _ => ite_nonneg (payment_nonneg _ _ _ _ _ _ _) le_rfl

lemma spent_sum (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) :
    (∑ p ∈ options d univ G, spent d f a G T x p) ≤ 2 * ∑ u, payment d f a G T x u := by
  simp only [spent]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro u _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (payment_nonneg _ _ _ _ _ _ _)
  have h : ((options d univ G).filter fun p => p ∈ pairSet f u) ⊆ pairSet f u :=
    fun _ h => (mem_filter.mp h).2
  have h₂ : #(pairSet f u) ≤ 2 := by
    unfold pairSet
    exact (card_insert_le _ _).trans (by simp)
  exact_mod_cast (card_le_card h).trans h₂

lemma edges_payment (s : Stage d i G) (h : regularSpeed d (Fintype.card V) i x)
    (hx : 0 ≤ x) (hxy : x < y)
    (f : Layout V r l) (a : Slot r l → Fin (y+1)) (T : Stamps V y) :
    edges d f a G T (x+stepSize d G) +
      (exp 1)^(r*l) * ((∑ p ∈ options d univ G, spent d f a G T x p) /
        #(options d univ G)) ≤ edges d f a G T x := by
  refine le_trans ?_ (linear_product univ (edge d f a G T (x+stepSize d G)) (edge d f a G T x)
    (fun _ => edge_nonneg _ _ _ _ _ _ _) (fun _ => edge_nonneg _ _ _ _ _ _ _)
    (Or.inl (edge_down s hx hxy _ _ _)))
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (spent_sum d f a G T x) s.card_pos.le)
    (by positivity : 0 ≤ (exp 1)^(r*l))) ?_
  rw [mul_div_right_comm,← mul_assoc,mul_sum]
  apply sum_le_sum
  intro u _
  rw [payment]
  split
  · rename_i hh
    exact mul_le_mul_of_nonneg_right ((price_bound s h hx hxy _).trans (edge_decrease s hx hxy hh T))
      (prod_nonneg fun _ _ => edge_nonneg _ _ _ _ _ _ _)
  rw [mul_zero]
  exact mul_nonneg (sub_nonneg.mpr (edge_down s hx hxy _ _ _ _))
    (prod_nonneg fun _ _ => edge_nonneg _ _ _ _ _ _ _)

end LastCycles
