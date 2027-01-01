module

public import Pendant.Blocked

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

private def front (G : SimpleGraph V) (B : Finset V) (u : B) : Finset V :=
  Bᶜ.filter fun y => y ∈ boundary G B u

private lemma front_large (G : SimpleGraph V) (B : Finset V) (u : B)
    (s : ℝ) (hB : 2 * (B.card:ℝ) ≤ s) (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    s ≤ 2 * ((front G B u).card:ℝ) := by
  have inc : G.neighborFinset u \ B ⊆ front G B u := by
    intro y hy
    obtain ⟨ha,h⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_compl.mpr h, h, u, SimpleGraph.Reachable.rfl,
      (G.mem_neighborFinset u y).mp ha⟩
  have h := hd u
  rw [← G.card_neighborFinset_eq_degree] at h
  have h₁ : (G.neighborFinset u).card ≤ (front G B u).card + B.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card inc) _)
  have h₂ : ((G.neighborFinset u).card:ℝ) ≤ (front G B u).card + (B.card:ℝ) := by
    exact_mod_cast h₁
  linarith only [hB,h,h₂]

private def fill (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V) (u : V) : ℝ :=
  if h : u ∈ B then
    let S := front G B ⟨u,h⟩
    (∑ y ∈ S, f (insert y B)) / (S.card:ℝ)
  else f (insert u B)

private lemma free_fill (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    (x : V) (hx : x ∉ B) : fill G f B x = f (insert x B) := by simp [fill,hx]

private lemma equal_fill (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (h : G.Adj u v) :
    fill G f B u = fill G f B v := by
  have huv : (G.induce (B : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ :=
    SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr h)
  have he : boundary G B ⟨u,hu⟩ = boundary G B ⟨v,hv⟩ := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,ha⟩
      exact ⟨hx,y,huv.symm.trans hy,ha⟩
    · rintro ⟨hx,y,hy,ha⟩
      exact ⟨hx,y,huv.trans hy,ha⟩
  simp only [fill,hu,hv,↓reduceDIte,front,he]

private lemma square_fill (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    (u : V) (hu : u ∈ B) (s x : ℝ) (hs : 0 < s) (hB : 2 * (B.card:ℝ) ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    (fill G f B u - x)^2 ≤ (2/s) * ∑ y ∈ front G B ⟨u,hu⟩, (f (insert y B) - x)^2 := by
  let S := front G B ⟨u,hu⟩
  have hc : s ≤ 2*(S.card:ℝ) := front_large G B _ s hB hd
  have hp : (0:ℝ) < S.card := by linarith only [hc,hs]
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun y => f (insert y B)-x)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have ha : fill G f B u - x = (∑ y ∈ S, (f (insert y B) - x)) / S.card := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp only [fill,hu,↓reduceDIte]
    change (∑ y ∈ S, f (insert y B)) / S.card - x = _
    field_simp
  rw [ha,div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  refine h.trans ?_
  rw [mul_comm (2/s),mul_assoc,mul_comm (S.card:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  exact (mul_le_mul_of_nonneg_left hc hp.le).trans_eq (by ring)

private lemma square_at_site (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    (u : V) (hu : u ∈ B) (s : ℝ) (hs : 0 < s) (hB : 2 * (B.card:ℝ) ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    (fill G f B u)^2 ≤ (2/s) * ∑ y ∈ Bᶜ, f (insert y B)^2 := by
  have ht := square_fill G f B u hu s 0 hs hB hd
  simp only [sub_zero] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

private lemma square_at_edge (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    (u x : V) (hu : u ∈ B) (hx : x ∉ B) (s : ℝ) (hs : 0 < s) (hB : 2 * (B.card:ℝ) ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    (if G.Adj u x then (fill G f B u - fill G f B x)^2 else 0) ≤
      (6/s) * ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y := by
  by_cases h : G.Adj u x
  · rw [ite_eq_left h,free_fill G f B x hx]
    apply (square_fill G f B u hu s _ hs hB hd).trans
    let S := front G B ⟨u,hu⟩
    let F := fun y => (f (insert y B) - f (insert x B))^2
    have hmem : x ∈ S :=
      mem_filter.mpr ⟨mem_compl.mpr hx, hx, ⟨u,hu⟩, SimpleGraph.Reachable.rfl, h⟩
    have h₁ : (∑ y ∈ S, F y) = ∑ y ∈ S.erase x, F y := by
      rw [sum_erase_eq_sub hmem]
      simp [F]
    have h₂ : S.erase x ⊆ (insert x B)ᶜ := by
      rw [compl_insert]
      exact erase_subset_erase _ (filter_subset _ _)
    rw [h₁,show 6/s = (2/s)*3 by ring,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₂
      (fun y _ _ => mul_nonneg (by norm_num) (pairCost_nonneg G f B x y)))
    apply sum_le_sum
    intro y hy
    obtain ⟨hy',v,hr,hv⟩ := (mem_filter.mp (mem_erase.mp hy).2).2
    rw [show F y = (f (insert x B) - f (insert y B))^2 by unfold F; ring]
    exact boundary_pair G f B hx hy' ⟨u,hu⟩ v hr h hv
  · rw [ite_eq_right h]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => pairCost_nonneg ..)

/-- The component boundary mean controls the norm and energy of the filling. See `lem:average`. -/
theorem averaged {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (s : ℝ) (hr : 2 ≤ r) (hs : 2*(r:ℝ) ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    ∃ g : Finset V → V → ℝ, (∀ B i, i ∉ B → g B i = f (insert i B)) ∧
      (∑ B ∈ layer V (r-1), ∑ i ∈ B, (g B i)^2) ≤
        (2*((r:ℝ)-1)*r/s) * ∑ A ∈ layer V r, f A^2 ∧
      (∑ B ∈ layer V (r-1), vertexEnergy G (g B)) ≤
        (1+2*(extensionConstant r-1)/s) * exclusionEnergy G r f := by
  have hs' : 0 < s := by linarith only [hs,show (2:ℝ) ≤ r by exact_mod_cast hr]
  obtain _|k := r
  · omega
  have hB (B : Finset V) (h : B ∈ layer V k) : 2*(B.card:ℝ) ≤ s := by
    rw [mem_layer.mp h]
    push_cast at hs
    linarith only [hs]
  rw [Nat.add_sub_cancel]
  refine ⟨fill G f,free_fill G f,?_,?_⟩
  · calc
      _ ≤ ∑ B ∈ layer V k, ((k:ℝ)*(2/s)) * ∑ y ∈ Bᶜ, f (insert y B)^2 := by
        apply sum_le_sum
        intro B h
        refine (sum_le_sum (fun u hu => square_at_site G f B u hu s hs' (hB B h) hd)).trans_eq ?_
        rw [sum_const,nsmul_eq_mul,mem_layer.mp h,mul_assoc]
      _ = _ := by
        rw [← mul_sum,marked_incidence k (fun A => f A^2)]
        push_cast
        ring
  · calc
      _ ≤ ∑ B ∈ layer V k, (availableFlow G f B / 2 +
          6/s*(k:ℝ)*(∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y)) := by
        apply sum_le_sum
        intro B h
        rw [← mem_layer.mp h]
        exact extension_energy G f B _ _ (free_fill G f B)
          (fun hu hv ha => equal_fill G f B hu hv ha)
          (fun u x hu hx => square_at_edge G f B u x hu hx s hs' (hB B h) hd)
      _ = _ := by
        rw [sum_add_distrib,← sum_div,available_sum,← mul_sum,pairCost_sum]
        unfold extensionConstant
        push_cast
        ring

end Pendant
