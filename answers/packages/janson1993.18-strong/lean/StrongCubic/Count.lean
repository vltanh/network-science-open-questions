module

public import StrongCubic.Triangular

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


lemma isolate (r a c n : ℤ) (hr : r ≠ 0) (e : -r*a = c + r*n) :
    n = -a - c / r := by
  have h : c = r * (-a - n) := by linear_combination -e
  rw [h,Int.mul_ediv_cancel_left _ hr]
  ring

lemma strong_iter (k : ℕ) (V : Vertices) (hk : V.card < k) :
    strong V = strongStep k (splits V) (merges V) := by
  induction k generalizing V with
  | zero => omega
  | succ k ih =>
    simp only [strongStep,← card_labels V]
    split
    · next hv => rw [card_eq_zero.mp hv, strong_empty]
    next hv =>
    have H := blockRow V
    let a := splits V
    let b := merges V
    let g := fun u v : ℕ => (u+v : ℤ) * strongStep k u v * table (a-u) (b-v)
    have hi : ∀ U ⊆ V, U.card < V.card →
        (U.card : ℤ) * strong U * signed (V \ U) = g (splits U) (merges U) := by
      intro U hu hlt
      rw [ih U (by omega),signedCounts,card_labels U,Nat.cast_add]
      unfold splits merges
      rw [count_sdiff hu,count_sdiff hu]
    rw [proper_terms V _ g hi,show V \ V = ∅ from sdiff_self,signed_empty,mul_one,signedCounts] at H
    have hn : (V.card : ℤ) ≠ 0 := by exact_mod_cast hv
    have he := isolate _ _ _ _ hn H
    simp only [g,a,b,card_labels V,Nat.cast_add,mul_assoc] at he ⊢
    exact he

/-- The second table counts strongly connected pairings. See `thm:strong`. -/
theorem strongCounts (V : Vertices) : strong V = count (splits V) (merges V) := by
  exact strong_iter _ _ (by rw [card_labels]; omega)

/-- The diagonal counts strong bijections between the two sets of slots. See `cor:cubic`. -/
theorem cubic (V : Vertices) {r : ℕ} (hu : splits V = r) (hv : merges V = r) :
    count r r = ((Finset.univ.filter
      (fun f : ↥(heads V) ≃ ↥(tails V) => Source (Closed f.toEmbedding) V)).card : ℤ) := by
  have hn := strongCounts V
  rw [hu,hv] at hn
  rw [← hn,strong,← sum_boole]
  symm
  refine sum_bij (fun f _ => f.toEmbedding) (fun _ _ => mem_univ _) ?_ ?_ (by intros; rfl)
  · intro f _ g _ he
    exact Equiv.ext (fun i => congrArg (fun p : Pairing V => p i) he)
  · intro f _
    have e : Fintype.card ↥(heads V) = Fintype.card ↥(tails V) := by
      rw [Fintype.card_coe,Fintype.card_coe,head_count,tail_count,hu,hv,add_comm]
    have h := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,e⟩
    exact ⟨Equiv.ofBijective f h,mem_univ _,rfl⟩

end StrongCubic
