module

public import LateClique.Join

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique


variable {n d k : ℕ} {S : Finset (Fin n)} {G : Graph (Fin n)}

def complete (S : Finset (Fin n)) : Graph (Fin n) :=
  fun x y => x ∈ S ∧ y ∈ S ∧ x ≠ y

lemma clique_prepared (hs : #S = d+1) : prepared d S (complete S) := by
  have hdeg (x : Fin n) (hx : x ∈ S) : deg (complete S) x = d := by
    have he : neighbors (complete S) x = S.erase x := by
      ext y
      simp [complete,hx,ne_comm,and_comm]
    rw [deg,he,card_erase_of_mem hx,hs]
    omega
  have hv : Valid d S (complete S) := by
    refine ⟨⟨fun x h => h.2.2 rfl,fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩,fun _ _ h => h.1,?_⟩
    intro x
    by_cases hx : x ∈ S
    · exact (hdeg _ hx).le
    have hnone : neighbors (complete S) x = ∅ := by ext y; simp [complete,hx]
    simp [deg,hnone]
  exact (prepared_iff hv).mpr hdeg

lemma clique_separation (hn : d+1 < n) (hs : #S = d+1) (hg : prepared d Sᶜ G) :
    disconnected (joinOn G (complete S)) := by
  have h : #S < #(univ : Finset (Fin n)) := by simpa [hs]
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨S,card_pos.mp (by omega),⟨v,hv⟩,join_separated hg (clique_prepared hs)⟩

lemma choose_lower (hn : 2*k ≤ n) :
    (n:ℝ)^k ≤ 2^k * (k.factorial:ℝ) * n.choose k := by
  have h : n^k ≤ 2^k * k.factorial * n.choose k := by
    rw [mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ ≤ (2*(n+1-k))^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
  exact_mod_cast h

lemma log_index (hd : 1 ≤ d) : (d-1)*(d+1) = d^2-1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one]
  have he : (a+1)^2 = a*(a+1+1) + 1 := by ring
  rw [he,Nat.add_sub_cancel]

lemma cancel_choose (hd : 1 ≤ d) (hn : 2*(d+1) ≤ n) {c P : ℝ} (hc : 0 < c)
    (h : c * n.choose (d+1) ≤ P * ((n:ℝ) * (log n)^(d-1))^(d+1)) :
    c / (2^(d+1) * ((d+1).factorial:ℝ)) ≤ P * (log n)^(d^2-1) := by
  have hn0 : 0 < n := by omega
  have hf : 0 < ((d+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 2^(d+1) * ((d+1).factorial:ℝ)
    by positivity)
  rw [mul_pow,← pow_mul,log_index hd] at hmul
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ)^(d+1))).mp
  exact (mul_le_mul_of_nonneg_left (choose_lower hn) hc.le).trans (by linarith)

/-- Lower bound for a regular finish with a clique component. See `prop:clique`. -/
theorem cliqueLower (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) →
      c ≤ process (V := Fin n) d (fun G => regular d G ∧ disconnected G ∧
        ∃ S : Finset (Fin n), #S = d+1 ∧ separated G S ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G x y) * (Real.log n)^(d^2-1) := by
  obtain ⟨c,hc,N,hN⟩ := family_lower d (d+1) hd
  have hf : 0 < ((d+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine ⟨c/(2^(d+1) * ((d+1).factorial:ℝ)),by positivity,max N (2*(d+1)),?_⟩
  intro n hn he
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  apply cancel_choose hd hn'' hc
  let T := powersetCard (d+1) (univ : Finset (Fin n))
  have hcard : #T = n.choose (d+1) := by simp [T,card_powersetCard]
  have ht : T.Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  have hk (S) (hs : S ∈ T) : #S = d+1 := (mem_powersetCard.mp hs).2
  rw [← hcard]
  apply hN n hn' he (Nat.even_mul_succ_self d) T ht hk
  intro S hs G hg
  have h := clique_prepared (hk S hs)
  exact ⟨complete S,h,join_regular hg h,clique_separation (by omega) (hk S hs) hg,
    S,hk S hs,join_separated hg h,fun x hx y hy hne => Or.inr ⟨hx,hy,hne⟩⟩

end LateClique
