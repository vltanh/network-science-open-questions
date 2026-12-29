module

public import StarClock.Exchange

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarClock

variable {V : Type} [Fintype V]

/-- A zero-sum contrast between leaves gives a mode at the positive root. See `lem:attain`. -/
theorem attain (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (hn : Fintype.card V = k+l) (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < β) (he : (k+1:ℝ)*β*(D*β-(D-l)) = (k:ℝ)*(l-1)) :
    Mode V k l D β := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (show k ≤ (univ : Finset V).card by rw [card_univ,hn]; omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < Sᶜ.card by rw [card_compl,hn]; omega)
  have hny := mem_compl.mp hy
  let w : V → ℝ := fun i => (if x=i then 1 else 0) - (if y=i then 1 else 0)
  let F : Finset V → ℝ := fun A => ∑ i ∈ A, w i
  have hw : ∑ i, w i = 0 := by simp [w,sum_sub_distrib]
  have hs' : F S = 1 := by simp [F,w,sum_sub_distrib,hx,hny]
  have unerase (A : Finset V) (ha : A.card = k+1) :
      ∑ i ∈ A, F (A.erase i) = (k:ℝ)*F A := by
    calc
      _ = ∑ i ∈ A, (F A - w i) := by
        apply sum_congr rfl
        intro i hi
        exact eq_sub_of_add_eq (sum_erase_add A w hi)
      _ = _ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ha]
        change ((↑(k+1:ℕ):ℝ)*F A - F A) = _
        push_cast
        ring
  have add (B : Finset V) (hb : B.card = k) :
      ∑ i ∈ Bᶜ, F (insert i B) = ((l:ℝ)-1)*F B := by
    have hc : Bᶜ.card = l := by rw [card_compl,hn,hb]; omega
    have hz : ∑ i ∈ Bᶜ, w i = -F B := by
      apply eq_neg_of_add_eq_zero_left
      exact (sum_compl_add_sum B w).trans hw
    calc
      _ = ∑ i ∈ Bᶜ, (w i + F B) := by
        apply sum_congr rfl
        intro i hi
        exact sum_insert (mem_compl.mp hi)
      _ = _ := by rw [sum_add_distrib,hz,sum_const,nsmul_eq_mul,hc]; ring
  refine ⟨fun A => k*F A,fun B => (k+1:ℝ)*β*F B,?_,?_,Or.inr ⟨S,hs,?_⟩⟩
  · intro A ha
    rw [← mul_sum,unerase A ha]
  · intro B hb
    rw [← mul_sum,add B hb]
    linarith only [congrArg (fun z : ℝ => z * F B) he]
  · dsimp only
    rw [hs']
    positivity

end StarClock
