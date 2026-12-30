module

public import MayerRatios.FrontAttachAverage
public import MayerRatios.FrontAttachPermute

@[expose] public section

namespace MayerRatios.Front

open Finset Nbc
open scoped Classical
noncomputable section

namespace Attachment

variable {d n : ℕ} {ι : Type} {f : Space d → ℝ}

lemma expected_kernel [Fintype ι] {c : Option ι → ℝ} (hc : Function.Injective c)
    (f : Space d → ℝ) (X : ι → Space d) :
    expected c (retention f X) = Test.kernel f (fun _ => 1) X := by
  rw [expected_option,← kernel_expectation hc,Test.constant]

lemma shifted {X : ι → Space d} {Y : Option ι → Space d} {a : Space d}
    (hf : Repulsive f) (he : ∀ i, Y i = pinned X i + a) :
    retention f Y ∘ free (Option ι) = retention f X := by
  funext e
  induction e using Sym2.ind with
  | _ i j =>
    rw [Function.comp_apply,free_edge,retention_mk hf,retention_mk hf]
    change f (Y i - Y j) = _
    rw [he,he,add_sub_add_right_eq_sub]

lemma incident (hf : Repulsive f) (Y : ι → Space d) (i : ι) :
    retention f Y (spoke ι i) = f (Y i) := by
  change retention f Y s(some i,none) = _
  rw [retention_mk hf]
  exact congrArg f (sub_zero _)

lemma kernel_bound [Fintype ι] (hf : Repulsive f) (X : ι → Space d) (Y : Option ι → Space d)
    {a : Space d} (he : ∀ i, Y i = pinned X i + a) :
    Test.kernel f (fun _ => 1) X * (∑ i, f (Y i)) ≤ Test.kernel f (fun _ => 1) Y := by
  obtain ⟨c,hc,hn⟩ := coords (Option ι)
  have h := add_vertex hn (retention_nonneg hf Y) (retention_le hf Y)
  rw [shifted hf he,expected_kernel hc,expected_kernel (raise_inj hc hn)] at h
  simpa only [incident hf Y] using h

lemma pinned_eq (f : Space d → ℝ) (x : Space d) (Y : Fin n → Space d) :
    pinnedK f x Y = Test.kernel f (fun _ => 1) (fun i => Y i - x) := by
  rw [Test.constant,Fintype.card_fin,pinnedK]

end Attachment

/-- Attach a single site, retaining all edges to the other sites as alternatives. -/
theorem attach {d n : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (x y : Space d)
    (Y : Fin n → Space d) :
    pinnedK f x Y * (f (x-y) + ∑ j, f (Y j - y)) ≤
      pinnedK f x (Fin.cons y Y : Fin (n+1) → Space d) := by
  let Z := fun i : Option (Fin n) => i.elim x Y - y
  have he (i : Fin (n+1)) : Z (finSuccEquiv n i) = (Fin.cons x Y : Fin (n+1) → Space d) i - y := by
    cases i using Fin.cases <;> simp [Z]
  have ht (i) : Z i = pinned (fun j => Y j - x) i + (x-y) := by
    cases i <;> simp [pinned,Z]
  have h := Attachment.kernel_bound hf _ Z ht
  rw [Fintype.sum_option,Test.kernel_equiv (finSuccEquiv n) _ Z he hf] at h
  rw [swapK hf,Attachment.pinned_eq,Attachment.pinned_eq]
  exact h

end
end MayerRatios.Front
