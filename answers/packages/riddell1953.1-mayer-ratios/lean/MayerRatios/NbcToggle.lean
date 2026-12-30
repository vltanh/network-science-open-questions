module

public import MayerRatios.NbcEdges

@[expose] public section

namespace MayerRatios.Nbc

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {u v : V} {c : V → ℝ} {e a : Sym2 V} {F H : Finset (Sym2 V)}

/-- Adjoining the least edge cannot close a cycle if that edge is inactive. -/
lemma acyclic_of_inactive (hc : Function.Injective c) (ha : ∀ e ∈ F, ¬Active c F e) :
    (graph F).IsAcyclic := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · rw [h,graph,coe_empty,fromEdgeSet_empty]
      exact isAcyclic_bot
    obtain ⟨e,he,hm⟩ := F.exists_min_image (edgeKey c) h
    have hs : F.erase e ⊆ higher c F e := by
      intro a h
      obtain ⟨hne,hf⟩ := mem_erase.mp h
      exact mem_filter.mpr ⟨hf,(hm a hf).lt_of_ne ((key_injective hc).ne hne.symm)⟩
    have hn : ¬ (graph (F.erase e)).Reachable e.out.1 e.out.2 :=
      fun hr => ha e he (Reachable.mono (graph_mono hs) hr)
    have hrest := ih (F.erase e) (erase_ssubset he) (by
      intro b hb hh
      exact ha b (mem_of_mem_erase hb) (hh.mono (erase_subset _ _)))
    have hsplit : graph F = graph (F.erase e) ⊔ edge e.out.1 e.out.2 := by
      rw [graph,graph,edge,Sym2.mk_fst_out_snd_out,← fromEdgeSet_union,Set.union_singleton,
        ← coe_insert,insert_erase he]
    rw [hsplit]
    exact hrest.sup_edge_of_not_reachable hn

lemma survivor_tree (hc : Function.Injective c) (h : F ∈ survivors c H) :
    (graph F).IsTree := by
  obtain ⟨hs,hc',ha⟩ := survives_iff.mp h
  exact ⟨hc',acyclic_of_inactive hc (fun e he => ha e (hs he))⟩

lemma survivor_card {ι : Type} [Fintype ι] {c : Option ι → ℝ}
    {F H : Finset (Sym2 (Option ι))} (hc : Function.Injective c) (hh : Loopless H)
    (h : F ∈ survivors c H) : #F = Fintype.card ι := by
  have he := (survivor_tree hc h).card_edgeFinset
  rw [(hh.subset (survives_iff.mp h).1).edges,Fintype.card_option] at he
  exact Nat.succ.inj he

def toggle (F : Finset (Sym2 V)) (e : Sym2 V) : Finset (Sym2 V) :=
  if e ∈ F then F.erase e else insert e F

lemma toggle_twice (F : Finset (Sym2 V)) (e : Sym2 V) : toggle (toggle F e) e = F := by
  by_cases h : e ∈ F <;> simp [toggle,h]

lemma toggle_ne (F : Finset (Sym2 V)) (e : Sym2 V) : toggle F e ≠ F := by
  intro h
  have : e ∈ toggle F e ↔ e ∉ F := by by_cases he : e ∈ F <;> simp [toggle,he]
  rw [h] at this
  exact iff_not_self this

lemma toggle_subset (hs : F ⊆ H) (he : e ∈ H) : toggle F e ⊆ H := by
  unfold toggle
  split
  · exact (erase_subset _ _).trans hs
  · exact insert_subset he hs

lemma mem_toggle (hne : a ≠ e) : a ∈ toggle F e ↔ a ∈ F := by
  by_cases he : e ∈ F <;> simp [toggle,he,hne]

lemma higher_toggle (h : edgeKey c e ≤ edgeKey c a) :
    higher c (toggle F e) a = higher c F a := by
  ext b
  by_cases he : b = e
  · simp [higher,he,not_lt.mpr h]
  · simp [higher,mem_toggle he]

lemma active_toggle (h : edgeKey c e ≤ edgeKey c a) :
    Active c (toggle F e) a ↔ Active c F a := by
  rw [Active,Active,higher_toggle h]

private lemma connected_of_replacements {G G' : SimpleGraph V} (hc : G.Connected)
    (hr : ∀ u v, G.Adj u v → G'.Reachable u v) : G'.Connected := by
  have := hc.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨w⟩ := hc u v
  induction w with
  | nil => exact .rfl
  | cons h w ih => exact (hr _ _ h).trans ih

lemma toggle_connected (hf : (graph F).Connected) (he : Active c F e) :
    (graph (toggle F e)).Connected := by
  apply connected_of_replacements hf
  intro u v h
  by_cases hne : s(u,v) = e
  · subst e
    have h' := active_iff.mp ((active_toggle le_rfl).mpr he)
    exact Reachable.mono (graph_mono (filter_subset _ _)) h'
  · have hv := adj_iff.mp h
    exact (adj_iff.mpr ⟨(mem_toggle hne).mpr hv.1,hv.2⟩).reachable

lemma toggle_sign (n : ℕ) (F : Finset (Sym2 V)) (e : Sym2 V) :
    (-1:ℝ)^(n + #F) + (-1:ℝ)^(n + #(toggle F e)) = 0 := by
  by_cases h : e ∈ F
  · rw [toggle,ite_eq_left h,← card_erase_add_one h,← add_assoc,pow_succ]
    ring
  · rw [toggle,ite_eq_right h,card_insert_of_notMem h,← add_assoc,pow_succ]
    ring

private def paired (c : V → ℝ) (H : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  (spanning H).filter fun F => ¬ activeEdges c H F = ∅

private def Leading (c : V → ℝ) (H F : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  e ∈ activeEdges c H F ∧ ∀ b ∈ activeEdges c H F, edgeKey c b ≤ edgeKey c e

private lemma leading_exists (h : F ∈ paired c H) : ∃ e, Leading c H F e :=
  (activeEdges c H F).exists_max_image (edgeKey c)
    (Finset.ne_empty_iff_nonempty.mp (mem_filter.mp h).2)

private lemma Leading.unique (hc : Function.Injective c)
    (he : Leading c H F e) (ha : Leading c H F a) : e = a :=
  key_injective hc (le_antisymm (ha.2 e he.1) (he.2 a ha.1))

private lemma Leading.after_toggle (he : Leading c H F e) : Leading c H (toggle F e) e := by
  obtain ⟨hh,ha⟩ := active_mem.mp he.1
  refine ⟨active_mem.mpr ⟨hh,(active_toggle le_rfl).mpr ha⟩,?_⟩
  intro b hb
  rcases le_total (edgeKey c b) (edgeKey c e) with h|h
  · exact h
  · obtain ⟨hh',ha'⟩ := active_mem.mp hb
    exact he.2 b (active_mem.mpr ⟨hh',(active_toggle h).mp ha'⟩)

private lemma Leading.paired_toggle (he : Leading c H F e) (h : F ∈ paired c H) :
    toggle F e ∈ paired c H := by
  obtain ⟨hh,ha⟩ := active_mem.mp he.1
  obtain ⟨hs,hc⟩ := spanning_mem.mp (mem_filter.mp h).1
  exact mem_filter.mpr ⟨spanning_mem.mpr ⟨toggle_subset hs hh,toggle_connected hc ha⟩,
    Finset.ne_empty_iff_nonempty.mpr ⟨e,he.after_toggle.1⟩⟩

private lemma paired_vanish (hc : Function.Injective c) (H : Finset (Sym2 V)) (n : ℕ) :
    (∑ F ∈ paired c H, (-1:ℝ)^(n + #F)) = 0 := by
  choose best hb using (fun (F : Finset (Sym2 V)) (h : F ∈ paired c H) => leading_exists h)
  refine sum_involution (fun F h => toggle F (best F h)) (fun F h => toggle_sign n F _)
    (fun F _ _ => toggle_ne F _) (fun F h => (hb F h).paired_toggle h) ?_
  intro F h
  have h' := (hb F h).paired_toggle h
  rw [Leading.unique hc (hb _ h') (hb F h).after_toggle,toggle_twice]

/-- Toggling the largest active edge pairs the nonzero signs away from the survivors. -/
lemma alternating_count {ι : Type} [Fintype ι] {c : Option ι → ℝ}
    {H : Finset (Sym2 (Option ι))} (hc : Function.Injective c) (hh : Loopless H) :
    (∑ F ∈ spanning H, (-1:ℝ)^(Fintype.card ι + #F)) = #(survivors c H) := by
  rw [← sum_filter_add_sum_filter_not (spanning H) (fun F => activeEdges c H F = ∅)]
  have he := paired_vanish hc H (Fintype.card ι)
  have hd : ((spanning H).filter fun F => ¬ activeEdges c H F = ∅) = paired c H := by
    ext F
    simp only [paired,mem_filter]
  have hg : ((spanning H).filter fun F => activeEdges c H F = ∅) = survivors c H := by
    ext F
    simp only [survivors,mem_filter]
  rw [hg,hd,he,add_zero]
  have h (F) (hF : F ∈ survivors c H) :
      (-1:ℝ)^(Fintype.card ι + #F) = 1 := by
    rw [survivor_card hc hh hF,← two_mul,pow_mul]
    norm_num
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one]

end
end MayerRatios.Nbc
