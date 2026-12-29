module

public import SparseColours.PartialOverlap

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} {n m k l : ℕ} {S T U : Pattern V} {z : Word V}
variable [NeZero l] {f g : ZMod l ↪ V}

variable [Fintype V]

def polygonCount (l : ℕ) [NeZero l] (z : Word V) : ℝ :=
  ∑ f : ZMod l ↪ V, copyWeight (polygon f) z

def polygonMean (V : Type) [Fintype V] (m l : ℕ) : ℝ :=
  (Fintype.card V).descFactorial l * edgeMean V m l

lemma multiply_embeddings (V : Type) [Fintype V] (l : ℕ) [NeZero l] (a : ℝ) :
    (∑ _ : ZMod l ↪ V, a) = (Fintype.card V).descFactorial l * a := by
  rw [sum_const,card_univ,Fintype.card_embedding_eq,ZMod.card,nsmul_eq_mul]

lemma count_mean (hl : 3 ≤ l) (hn : 2 ≤ Fintype.card V) (hm : l ≤ m) :
    testMean (V:=V) m (polygonCount l) = polygonMean V m l := by
  unfold polygonCount polygonMean
  rw [test_sum,← multiply_embeddings V l]
  apply sum_congr rfl
  intro f _
  rw [copy_mean (polygon_valid hl _) hn (by rwa [polygon_size hl]),polygon_size hl]

lemma mixed_count (hl : 3 ≤ l) (hn : 2 ≤ Fintype.card V) (hm : 2*l ≤ m)
    (f : ZMod l ↪ V) :
    testMean m (fun z => copyWeight (polygon f) z * polygonCount l z) =
      edgeMean V m l * ∑ U ∈ (polygon f).powerset, (extensions l U).card *
        edgeMean V (m-l) (l-U.card) := by
  have h (g : ZMod l ↪ V) : testMean m
      (fun z => copyWeight (polygon f) z * copyWeight (polygon g) z) =
      edgeMean V m l * ∑ U ∈ (polygon f).powerset, (if U ⊆ polygon g then (1:ℝ) else 0) *
        edgeMean V (m-l) (l-U.card) := by
    rw [pair_mean (polygon_valid hl _) (polygon_valid hl _) hn (by
      rw [polygon_size hl,polygon_size hl]; omega),polygon_size hl,polygon_size hl]
  simp only [polygonCount,mul_sum,test_sum]
  simp_rw [h]
  rw [← mul_sum,sum_comm]
  simp only [← sum_mul,sum_boole,extensions]
  rw [mul_sum]

lemma count_variance (hl : 3 ≤ l) (hn : 2 ≤ Fintype.card V) (hm : 2*l ≤ m)
    {B : ℝ} (hB : ∀ f : ZMod l ↪ V, ∑ U ∈ (polygon f).powerset, (extensions l U).card *
        edgeMean V (m-l) (l-U.card) ≤ polygonMean V m l + B) :
    testMean (V:=V) m (fun z => (polygonCount l z - polygonMean V m l)^2) ≤
      polygonMean V m l * B := by
  have := pair_nonempty hn
  have h : testMean (V:=V) m (fun z => polygonCount l z * polygonCount l z) ≤
      polygonMean V m l * (polygonMean V m l + B) := by
    have he (z : Word V) : polygonCount l z * polygonCount l z =
        ∑ f : ZMod l ↪ V, copyWeight (polygon f) z * polygonCount l z := by
      rw [← sum_mul]; rfl
    simp only [he,test_sum,mixed_count hl hn hm]
    refine le_trans (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hB f) (by
      unfold edgeMean; positivity)) ?_
    rw [multiply_embeddings,← mul_assoc]; exact le_rfl
  have hv := count_mean hl hn (by omega : l ≤ m)
  have he (z : Word V) : (polygonCount l z - polygonMean V m l)^2 =
      polygonCount l z * polygonCount l z - (2*polygonMean V m l) * polygonCount l z +
        polygonMean V m l ^ 2 := by ring
  simp only [he,testMean,draws_add,draws_sub,draws_mul,draws_const] at h hv ⊢
  linarith only [h,congrArg (fun x => 2 * polygonMean V m l * x) hv]

end SparseColours.Occ
