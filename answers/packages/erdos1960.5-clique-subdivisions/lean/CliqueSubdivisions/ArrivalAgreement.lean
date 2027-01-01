module

public import CliqueSubdivisions.Orthants
public import CliqueSubdivisions.HistogramProduct

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {w : ∀ n, Ω n → ℝ}

lemma scalar_agreement (hw : ∀ n x, 0 ≤ w n x)
    (X Y : ∀ n, Ω n → ℕ) (hle : ∀ n x, X n x ≤ Y n x) (a : ℝ)
    (hx : ∀ b, Tendsto (fun n => prob (w n) (fun x => b ≤ X n x)) atTop (𝓝 (tail a b)))
    (hy : ∀ b, Tendsto (fun n => prob (w n) (fun x => b ≤ Y n x)) atTop (𝓝 (tail a b))) :
    Tendsto (fun n => prob (w n) (fun x => X n x ≠ Y n x)) atTop (𝓝 0) := by
  let gap (b : ℕ) (n : ℕ) (x : Ω n) := X n x < b ∧ b ≤ Y n x
  have hgap (b) : Tendsto (fun n => prob (w n) (gap b n)) atTop (𝓝 0) := by
    have ht := (hy b).sub (hx b)
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards with n
    unfold prob
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := hle n x
    unfold gap
    split_ifs <;> first | omega | simp_all [not_lt]
  have hz : Tendsto (tail a) atTop (𝓝 0) := by
    unfold tail
    simpa only [sub_self, poissonAtom] using ((Histogram.atom_sum a).tendsto_sum_nat.const_sub (1:ℝ))
  refine tendsto_order.mpr ⟨fun z h => Eventually.of_forall fun n =>
    h.trans_le (prob_nonneg (hw n) _),?_⟩
  intro ε hε
  obtain ⟨K,hK⟩ := (hz.eventually_lt_const hε).exists
  have h := (hy K).add (tendsto_finsetSum (range K) (fun i _ => hgap i))
  simp only [sum_const_zero,add_zero] at h
  filter_upwards [h.eventually_lt_const hK] with n hn
  refine lt_of_le_of_lt (prob_union (hw n) (range K) (fun b => gap b n) ?_) hn
  intro x hx' hy'
  have := hle n x
  refine ⟨Y n x,mem_range.mpr (lt_of_not_ge hy'),?_,le_rfl⟩
  omega

lemma ordered_agreement {ι : Type} [Fintype ι] (hw : ∀ n x, 0 ≤ w n x)
    (X Y : ∀ n, Ω n → ι → ℕ) (hle : ∀ n x, X n x ≤ Y n x) (a : ι → ℝ)
    (hx : ∀ i b, Tendsto (fun n => prob (w n) (fun x => b ≤ X n x i))
      atTop (𝓝 (tail (a i) b)))
    (hy : ∀ i b, Tendsto (fun n => prob (w n) (fun x => b ≤ Y n x i))
      atTop (𝓝 (tail (a i) b))) :
    Tendsto (fun n => prob (w n) (fun x => X n x ≠ Y n x)) atTop (𝓝 0) := by
  have h := rare_union w hw (fun i n x => X n x i ≠ Y n x i) (fun i =>
    scalar_agreement hw (fun n x => X n x i) (fun n x => Y n x i)
      (fun n x => hle n x i) (a i) (hx i) (hy i))
  apply h.congr'
  filter_upwards with n
  congr 1
  funext x
  exact propext ⟨fun hne he => by obtain ⟨i,hi⟩ := hne; exact hi (congrFun he i),
    fun hne => by by_contra! h; exact hne (funext h)⟩

lemma event_gap {α : Type} {X Y : ∀ n, Ω n → α} (hw : ∀ n x, 0 ≤ w n x)
    (h : Tendsto (fun n => prob (w n) (fun x => X n x ≠ Y n x)) atTop (𝓝 0))
    (E : α → Prop) :
    Tendsto (fun n => prob (w n) (fun x => E (X n x)) -
      prob (w n) (fun x => E (Y n x))) atTop (𝓝 0) := by
  have h' := h.neg
  rw [neg_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h ?_ ?_
  · filter_upwards with n
    rw [neg_le_sub_iff_le_add]
    exact prob_add (hw n) (fun x hx hn he => hn (by rw [he]; exact hx))
  · filter_upwards with n
    rw [sub_le_iff_le_add']
    exact prob_add (hw n) (fun x hx hn he => hn (by rw [← he]; exact hx))

end Arrival
end CliqueSubdivisions
