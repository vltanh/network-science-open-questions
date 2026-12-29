module

public import LateClique.SmallLimit
public import LateClique.SmallState
public import LateClique.Transition

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d k j t : ℕ} {S : Finset V} {G : Graph V} {x y : V}

lemma signed_small_gain (k j : ℕ) :
    ((2*j*(2*j-1):ℕ):ℝ) * (smallProb k (j-1)-smallProb k j) -
      ((k*(2*j):ℕ):ℝ) * smallProb k j - ((2*j*k:ℕ):ℝ) * smallProb k j = 0 := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one,show 2*(j+1)-1 = 2*j+1 by omega]
    push_cast
    linear_combination -2*((j:ℝ)+1) * small_step k j

lemma sum_selected (A : Finset (V × V)) (h : A ⊆ options d univ G) (w : ℝ) :
    (∑ p ∈ options d univ G, if p ∈ A then w else 0) = #A * w := by
  rw [sum_ite_mem,inter_eq_right.mpr h,sum_const,nsmul_eq_mul]

lemma small_average (f : V → V → ℝ) (hg : SmallState d S G) (hs : #S = k)
    (hd : k ≤ d) (ha : #(active d Sᶜ G) = 2*j)
    (hn : (options d univ G).Nonempty)
    (hf : ∀ x y, (x,y) ∈ options d univ G →
       f x y - smallProb k j =
         (if (x,y) ∈ options d Sᶜ G then smallProb k (j-1) - smallProb k j else 0) -
         (if (x,y) ∈ S ×ˢ active d Sᶜ G then smallProb k j else 0) -
         (if (x,y) ∈ active d Sᶜ G ×ˢ S then smallProb k j else 0)) :
    (∑ p ∈ options d univ G, f p.1 p.2) / #(options d univ G) = smallProb k j := by
  have hL : S ×ˢ active d Sᶜ G ⊆ options d univ G := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact small_cross hg (hs ▸ hd) hx hy
  have hR : active d Sᶜ G ×ˢ S ⊆ options d univ G := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact flip_option hg.valid.simple (small_cross hg (hs ▸ hd) hy hx)
  rw [div_eq_iff (by exact_mod_cast (card_pos.mpr hn).ne'),mul_comm,← sub_eq_zero]
  conv_lhs => rhs; rw [← nsmul_eq_mul,← sum_const]
  rw [← sum_sub_distrib,sum_congr rfl (fun p hp => hf p.1 p.2 hp),sum_sub_distrib,
    sum_sub_distrib,sum_selected _ hL,sum_selected _ hR,
    sum_selected _ (options_mono (subset_univ _)),small_outer_count hg,card_product,
    card_product,ha,hs]
  exact signed_small_gain k j

lemma small_run (hg : SmallState d S G) (hs : #S = k) (hk : 1 ≤ k)
    (hd : k ≤ d) (ha : #(active d Sᶜ G) = 2*j)
    (ht : deficit d univ G / 2 ≤ t) :
    run d (indicator (smallFinish d S)) t G = smallProb k j := by
  induction t generalizing G j with
  | zero =>
    have hn : ¬ (options d univ G).Nonempty := by
      rintro ⟨⟨x,y⟩,hp⟩
      have h := deficit_link hg.valid.simple hp
      omega
    obtain ⟨he,ho⟩ := small_stopped hg hs hk hd hn
    rw [he,card_empty] at ha
    have hj : j = 0 := by omega
    simp [run,indicator,ho,hj,smallProb]
  | succ t ih =>
    by_cases hn : (options d univ G).Nonempty
    · rw [run,ite_eq_left hn]
      apply small_average (fun x y => run d (indicator (smallFinish d S)) t (link G x y))
        hg hs hd ha hn
      intro x y hp
      have ht' : deficit d univ (link G x y) / 2 ≤ t := by
        have h := deficit_link hg.valid.simple hp
        omega
      have hp' := mem_options.mp hp
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · have hnext := small_next hg hp (iff_of_true hx hy)
          have hc : #(active d Sᶜ (link G x y)) = 2*j := by
            rw [inner_after_link hg hp hx hy,ha]
          simp [ih hnext hc ht',hx,hy]
        have he : run d (indicator (smallFinish d S)) t (link G x y) = 0 :=
          run_impossible _ _ x y (fun _ h => h.1 _ hx _ hy) _ (Or.inr (Or.inl ⟨rfl,rfl⟩))
        simp [hx,hy,he,hp'.2.1.2]
      by_cases hy : y ∈ S
      · have he : run d (indicator (smallFinish d S)) t (link G x y) = 0 :=
          run_impossible _ _ y x (fun _ h => h.1 _ hy _ hx) _ (Or.inr (Or.inr ⟨rfl,rfl⟩))
        simp [hx,hy,he,hp'.1.2]
      have hc := (outer_after_link hg ha hp hx hy).2
      have hnext := small_next hg hp (iff_of_false hx hy)
      simp [ih hnext hc ht',hx,hy,hp'.1.2,hp'.2.1.2,hp'.2.2]
    obtain ⟨he,ho⟩ := small_stopped hg hs hk hd hn
    rw [he,card_empty] at ha
    have hj : j = 0 := by omega
    rw [no_steps hn]
    simp [indicator,ho,hj,smallProb]

/-- Exact product for a deficient clique and a regular exterior. See `lem:tiny`. -/
theorem smallProcess {V : Type} [Fintype V] {d k j t : ℕ}
    (S : Finset V) (hs : #S = k) (hk : 1 ≤ k) (hd : k ≤ d)
    (G : Graph V) (hg : SmallState d S G) (ha : #(active d Sᶜ G) = 2*j)
    (ht : deficit d univ G / 2 ≤ t) :
    run d (indicator (smallFinish d S)) t G = smallProb k j ∧
      smallProb k j = ∏ i ∈ range k, ((2*i+1:ℕ):ℝ) / ((2*j+2*i+1:ℕ):ℝ) := by
  exact ⟨small_run hg hs hk hd ha ht,small_product k j⟩

end LateClique
