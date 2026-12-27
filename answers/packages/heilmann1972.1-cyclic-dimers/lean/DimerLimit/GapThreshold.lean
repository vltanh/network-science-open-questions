module

public import DimerLimit.GapLocal

@[expose] public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G : Edges V} {A : Finset V} {b : Finset V → ℝ}
    {r u v : V} {T K B : ℝ} {n : ℕ}

noncomputable def near (G : Edges V) (b : Finset V → ℝ) (A : Finset V) (r : V) (K : ℝ) :=
  insert r (A.filter fun x => K * joint G b r x ≤ 1)

theorem mem_near : u ∈ near G b A r K ↔ u = r ∨ u ∈ A ∧ K * joint G b r u ≤ 1 := by
  simp only [near,mem_insert,mem_filter]

omit [DecidableEq V] in
theorem joint_symm (G : Edges V) (b : Finset V → ℝ) (u v : V) :
    joint G b u v = joint G b v u := by
  unfold joint
  congr 1
  funext M
  exact propext and_comm

theorem shrink (hb : ∀ e ∈ G, 0 ≤ b e) (pk : 0 ≤ K) (bb : 1 ≤ B) :
    near G b A r (K*B) ⊆ near G b A r K := by
  intro u hu
  rw [mem_near] at *
  rcases hu with h|⟨a,h⟩
  · exact Or.inl h
  · have n : 0 ≤ joint G b r u := prob_nonneg hb _
    exact Or.inr ⟨a,(mul_le_mul_of_nonneg_right (le_mul_of_one_le_right pk bb) n).trans h⟩

theorem star_pair (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hT : 1 ≤ T) (mon : ∀ v, 1 ≤ T * vacancy G b v) (pk : 0 < K)
    (hu : u ∈ near G b A r K) (hv : v ∈ near G b A r K) (ne : u ≠ v) :
    joint G b u v ≤ 2*T/K := by
  have pt := zero_lt_one.trans_le hT
  rw [le_div_iff₀ pk,mul_comm]
  rcases mem_near.mp hu with rfl|⟨_,hu⟩
  · rcases mem_near.mp hv with rfl|⟨_,hv⟩
    · exact (ne rfl).elim
    · linarith
  rcases mem_near.mp hv with rfl|⟨_,hv⟩
  · rw [joint_symm]
    linarith
  have a : 0 ≤ joint G b u v := prob_nonneg hb _
  have c := joint_triangle g hb (u := u) (z := v) r ne
  rw [joint_symm G b u r] at c
  have j := mul_le_mul_of_nonneg_left c (mul_nonneg pk.le pt.le)
  have k := mul_le_mul_of_nonneg_left (mon r) (mul_nonneg pk.le a)
  have m := mul_le_mul_of_nonneg_left (add_le_add hu hv) pt.le
  linarith only [j,k,m]

theorem star_boundary (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hT : 1 ≤ T) (mon : ∀ v, 1 ≤ T * vacancy G b v) (pk : 0 < K) (bT : 2*T ≤ B)
    (hu : u ∈ near G b A r (K*B)) (hv : v ∉ near G b A r K) (av : v ∈ A) :
    1 ≤ 2*T*K * joint G b u v := by
  have pt := zero_lt_one.trans_le hT
  have n : 0 ≤ joint G b r v := prob_nonneg hb _
  have nr : r ≠ v := fun eq => hv (mem_near.mpr (Or.inl eq.symm))
  have hi : 1 < K * joint G b r v :=
    lt_of_not_ge (fun a => hv (mem_near.mpr (Or.inr ⟨av,a⟩)))
  rcases mem_near.mp hu with rfl|⟨_,tiny⟩
  · rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hi.le
  have c := joint_triangle g hb (u := r) (z := v) u nr
  have z : 0 ≤ joint G b r u := prob_nonneg hb _
  have j := mul_le_mul_of_nonneg_left c (mul_nonneg pk.le pt.le)
  have k := mul_le_mul_of_nonneg_left (mon u) (mul_nonneg pk.le n)
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bT pk.le) z
  linarith only [hi,tiny,j,k,m]

theorem star_size (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hT : 1 ≤ T) (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (big : 2*T ≤ (n : ℝ)) (A : Finset V) (r : V) :
    #(near G b A r (4*T^2*(n : ℝ)^2)) < n := by
  have pt := zero_lt_one.trans_le hT
  have pn : 0 < (n : ℝ) := by linarith
  by_contra! fail
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq fail
  have sz : 2*T ≤ (#S : ℝ) := by rw [c]; exact big
  have err : T * (#S : ℝ)^2 < 2*T*(n : ℝ)^2 := by
    rw [c]
    linarith [show 0 < T * (n : ℝ)^2 by positivity]
  apply large_set_pair hb hT mon sz err
  intro u hu v hv ne
  have t := star_pair g hb hT mon (by positivity : 0 < 4*T^2*(n : ℝ)^2)
    (sub hu) (sub hv) ne
  apply le_trans (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2*T*(n : ℝ)^2))
  exact le_of_eq (by field_simp; ring)

theorem star_decrease (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hT : 1 ≤ T) (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (odd : ∀ S : Finset V, 3 ≤ #S → #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    (big : 2*T ≤ (n : ℝ)) (carry : covered G ⊆ A) (hk : 1 ≤ K)
    (bdef : B = 64*T^4*(n : ℝ)^3)
    (few : #(near G b A r K) ≤ n) (many : 2 ≤ #(near G b A r (K*B))) :
    #(near G b A r (K*B)) < #(near G b A r K) := by
  have pt := zero_lt_one.trans_le hT
  have pk := zero_lt_one.trans_le hk
  have hn : 1 ≤ (n : ℝ) := by linarith
  have pn := zero_lt_one.trans_le hn
  have bT : 2*T ≤ B := by
    have aux := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT (n := 3))
      (one_le_pow₀ hn (n := 3))
    rw [bdef]
    linarith only [mul_le_mul_of_nonneg_left aux pt.le,pt]
  have pb : 0 < B := by linarith
  apply card_lt_card
  apply ssubset_of_subset_of_ne (shrink hb pk.le (by linarith))
  intro eq
  have two : 2 ≤ #(near G b A r K) := eq ▸ many
  have out (u) (hu : u ∈ near G b A r K) :
      ∑ e ∈ crossing G (near G b A r K) u, b e ≤ 2*T*K := by
    apply boundary_sum g hb (by positivity) hu
    exact fun _ hv av => star_boundary g hb hT mon pk bT (eq.symm ▸ hu) hv (carry av)
  apply no_gap g hb hT mon (S := near G b A r K) _ two
    (show (#(near G b A r K) : ℝ) ≤ n by exact_mod_cast few)
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 2*T) hk)
    (by positivity : 0 ≤ 2*T/(K*B)) _ out
  · intro u hu v hv ne
    exact star_pair g hb hT mon (mul_pos pk pb) (eq.symm ▸ hu) (eq.symm ▸ hv) ne
  · intro o
    exact odd _ (by omega) o
  · rw [bdef]
    exact le_of_eq (by field_simp; ring)

end DimerLimit.Gap
