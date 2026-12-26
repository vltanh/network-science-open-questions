module

public import FactorObstructions.Contract

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {N : Finset E}

omit [Fintype V] [Fintype E] in
lemma Matching.in_restriction (m : (G.contract S).Matching (G.restrict S x) M)
    (ha : a ∈ M) : G.near S a ∧ 0 < x a := restrict_pos (m.positive _ ha)

omit [Fintype V] in
lemma Matching.crossing (m : (G.contract S).Matching (G.restrict S x) M) :
    ∃! e, e ∈ M ∧ e ∈ G.cut S := by
  obtain ⟨e,⟨he,hh⟩,hu⟩ := m.covers none
  refine ⟨e, ⟨he,(none_crosses (m.in_restriction he).1).mp hh⟩, ?_⟩
  rintro f ⟨hf,hc⟩
  exact hu f ⟨hf, (none_crosses (cut_near hc)).mpr hc⟩

omit [Fintype E] in
lemma crosses_of_near (h : G.near S a) (h' : G.near Sᶜ a) : G.crosses S a := by
  unfold near at *
  unfold crosses
  simp only [mem_compl] at h'
  tauto

lemma Matching.common (m : (G.contract S).Matching (G.restrict S x) M)
    (n : (G.contract Sᶜ).Matching (G.restrict Sᶜ x) N)
    (he : e ∈ M) (hf : e ∈ N) : M ∩ N = {e} := by
  have hc : ∀ a ∈ M ∩ N, a ∈ G.cut S := fun a ha => mem_cut.mpr
    (crosses_of_near (m.in_restriction (mem_inter.mp ha).1).1
      (n.in_restriction (mem_inter.mp ha).2).1)
  ext a
  rw [mem_singleton]
  have h := mem_inter.mpr ⟨he,hf⟩
  exact ⟨fun ha => m.crossing.unique ⟨(mem_inter.mp ha).1,hc a ha⟩ ⟨he,hc e h⟩,
    fun ha => ha.symm ▸ h⟩

lemma Matching.on_side (m : (G.contract S).Matching (G.restrict S x) M)
    (n : (G.contract Sᶜ).Matching (G.restrict Sᶜ x) N)
    (he : e ∈ M) (hf : e ∈ N) (hv : v ∈ S) :
    ∃! a, a ∈ M ∪ N ∧ G.hits v a := by
  obtain ⟨a,⟨ha,hh⟩,hu⟩ := m.covers (some ⟨v,hv⟩)
  refine ⟨a,⟨mem_union_left _ ha,(contract_hits _ _).mp hh⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  apply hu
  refine ⟨?_,(contract_hits _ _).mpr hb'⟩
  rcases mem_union.mp hb with hm|hn
  · exact hm
  have hc : e ∈ G.cut S := mem_cut.mpr
    (crosses_of_near (m.in_restriction he).1 (n.in_restriction hf).1)
  have hd : b ∈ G.cut S := mem_cut.mpr
    (crosses_of_near (near_hit hv hb') (n.in_restriction hn).1)
  rw [← G.complement S] at hc hd
  rw [n.crossing.unique ⟨hn,hd⟩ ⟨hf,hc⟩]
  exact he

lemma Matching.join (m : (G.contract S).Matching (G.restrict S x) M)
    (n : (G.contract Sᶜ).Matching (G.restrict Sᶜ x) N)
    (he : e ∈ M) (hf : e ∈ N) : G.Matching x (M ∪ N) := by
  refine ⟨?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with hm|hn
    · exact (m.in_restriction hm).2
    exact (n.in_restriction hn).2
  intro v
  by_cases hv : v ∈ S
  · exact m.on_side n he hf hv
  have m' : (G.contract Sᶜᶜ).Matching (G.restrict Sᶜᶜ x) M := by
    exact (show S = Sᶜᶜ by rw [compl_compl]) ▸ m
  rw [union_comm]
  exact n.on_side m' hf he (mem_compl.mpr hv)

omit [Fintype V] in
lemma Integral.force (h : G.Integral x) (he : 0 < x e) : ∃ M, G.Matching x M ∧ e ∈ M := by
  obtain ⟨M, hm, hx⟩ := h (fun a => if a = e then 1 else 0)
  refine ⟨M, hm, ?_⟩
  by_contra hn
  simp [weight, ite_mul, hn] at hx
  exact (not_le.mpr he) hx

omit [Fintype V] in
/-- The best supported matching price conditional on a crossing edge. -/
lemma Integral.prices (h : G.Integral x) (w : E → ℝ) :
    ∃ p : E → ℝ, ∀ e, 0 < x e →
      (∃ M, G.Matching x M ∧ e ∈ M ∧ ∑ a ∈ M, w a = p e) ∧
      (∀ M, G.Matching x M → e ∈ M → ∑ a ∈ M, w a ≤ p e) := by
  suffices ∀ e, ∃ t : ℝ, 0 < x e →
      (∃ M, G.Matching x M ∧ e ∈ M ∧ ∑ a ∈ M, w a = t) ∧
      (∀ M, G.Matching x M → e ∈ M → ∑ a ∈ M, w a ≤ t) by
    choose p hp using this
    exact ⟨p,hp⟩
  intro e
  by_cases he : 0 < x e
  · let F := (univ : Finset E).powerset.filter fun M => G.Matching x M ∧ e ∈ M
    have hF (M) : M ∈ F ↔ G.Matching x M ∧ e ∈ M := by simp [F]
    obtain ⟨M,hm,ha⟩ := h.force he
    obtain ⟨N,hn,hb⟩ := exists_max_image F (fun M => ∑ a ∈ M, w a)
      ⟨M,(hF M).mpr ⟨hm,ha⟩⟩
    obtain ⟨hn,he'⟩ := (hF N).mp hn
    exact ⟨_,fun _ => ⟨⟨N,hn,he',rfl⟩,fun L hl he => hb L ((hF L).mpr ⟨hl,he⟩)⟩⟩
  exact ⟨0,fun h => (he h).elim⟩

noncomputable def charge (G : Graph V E) (S : Finset V) (p : E → ℝ) (e : E) :=
  if e ∈ G.cut S then p e else 0

omit [Fintype V] in
lemma Matching.charge_sum (m : (G.contract S).Matching (G.restrict S x) M)
    (he : e ∈ M) (hc : e ∈ G.cut S) (p : E → ℝ) : ∑ a ∈ M, G.charge S p a = p e := by
  rw [sum_eq_single_of_mem e he]
  · exact ite_eq_left hc
  intro a ha hn
  exact ite_eq_right fun h => hn (m.crossing.unique ⟨ha,h⟩ ⟨he,hc⟩)

lemma split_weight (G : Graph V E) (S : Finset V) (x w p : E → ℝ) :
    weight w x =
      weight (fun a => w a - G.charge S p a) (G.restrict S x) +
      weight (fun a => w a + G.charge S (fun b => p b - w b) a) (G.restrict Sᶜ x) := by
  unfold weight
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [charge, restrict, near, mem_cut, crosses, mem_compl]
  by_cases hl : G.left e ∈ S <;> by_cases hr : G.right e ∈ S <;>
    simp [hl,hr] <;> ring

lemma Integral.join (m : (G.contract S).Integral (G.restrict S x))
    (n : (G.contract Sᶜ).Integral (G.restrict Sᶜ x)) : G.Integral x := by
  intro w
  obtain ⟨p,hp⟩ := m.prices w
  have hl : weight (fun a => w a - G.charge S p a) (G.restrict S x) ≤ 0 := by
    obtain ⟨M,hm,hh⟩ := m (fun a => w a - G.charge S p a)
    obtain ⟨e, ⟨he,hc⟩, _⟩ := hm.crossing
    rw [sum_sub_distrib, hm.charge_sum he hc] at hh
    exact hh.trans (sub_nonpos.mpr ((hp _ (hm.positive _ he)).2 _ hm he))
  obtain ⟨N,hn,hr⟩ := n (fun a => w a + G.charge S (fun b => p b - w b) a)
  obtain ⟨e, ⟨he,hc⟩, _⟩ := hn.crossing
  have hx : 0 < G.restrict S x e := by
    rw [complement] at hc
    rw [restrict_cut hc]
    exact (hn.in_restriction he).2
  obtain ⟨M,hm,hf,ht⟩ := (hp _ hx).1
  refine ⟨M ∪ N, hm.join hn hf he, ?_⟩
  have hs := sum_union_inter (s₁ := M) (s₂ := N) (f := w)
  rw [hm.common hn hf he, sum_singleton, ht] at hs
  have hcharge : ∑ a ∈ N, G.charge S (fun b => p b - w b) a = p e - w e := by
    simpa [charge,complement] using hn.charge_sum he hc (fun b => p b - w b)
  rw [sum_add_distrib, hcharge] at hr
  rw [G.split_weight S x w p]
  exact (add_le_add hl hr).trans (by linarith)

end FactorObstructions.Graph
