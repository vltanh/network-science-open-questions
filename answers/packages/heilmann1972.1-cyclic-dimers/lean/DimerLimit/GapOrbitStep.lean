module

public import DimerLimit.GapThreshold

@[expose] public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ}
    {r x y z : V} {K B T : ℝ} {q n : ℕ}

omit [DecidableEq V] in
theorem map_joint (π : V ↪ V) (sub : ∀ e ∈ G, e.map π ∈ G)
    (wt : ∀ e ∈ G, b (e.map π) = b e) (u v : V) :
    joint G b (π u) (π v) = joint G b u v := by
  classical
  let E : Finset V ↪ Finset V := ⟨map π,map_injective π⟩
  let W : Edges V ↪ Edges V := ⟨map E,map_injective E⟩
  have same : (ensemble G).map W = ensemble G := by
    refine eq_of_subset_of_card_le ?_ (card_map _).ge
    intro N hn
    obtain ⟨M,hm,rfl⟩ := mem_map.mp hn
    obtain ⟨mg,mm⟩ := mem_ensemble.mp hm
    apply mem_ensemble.mpr
    refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_map.mp he
      exact sub _ (mg hf)
    · intro e he f hf w ew fw
      obtain ⟨i,hi,rfl⟩ := mem_map.mp he
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hf
      obtain ⟨a,ha,rfl⟩ := mem_map.mp ew
      exact congrArg E (mm i hi j hj a ha ((mem_map' π).mp fw))
  have fm (M : Edges V) (w : V) : free (W M) (π w) ↔ free M w := by
    constructor
    · intro h i hi wi
      exact h _ ((mem_map' E).mpr hi) ((mem_map' π).mpr wi)
    · intro h i hi wi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact h _ hj ((mem_map' π).mp wi)
  unfold joint prob event
  simp only [sum_filter]
  congr 1
  conv_lhs => rw [← same,sum_map]
  apply sum_congr rfl
  intro M hm
  simp only [fm]
  have mw : mass b (W M) = mass b M := by
    change (∏ e ∈ M.map E, b e) = _
    rw [prod_map]
    exact prod_congr rfl fun e he => wt e ((mem_ensemble.mp hm).1 he)
  rw [mw]
  split <;> simp_all only

variable [Fintype V]

noncomputable def halo (G : Edges V) (b : Finset V → ℝ) (r : V) (K : ℝ) :=
  near G b univ r K

theorem mem_halo : x ∈ halo G b r K ↔ x = r ∨ K * joint G b r x ≤ 1 := by
  simp [halo,mem_near]

theorem halo_mono {L : ℝ} (hb : ∀ e ∈ G, 0 ≤ b e) (le : L ≤ K) :
    halo G b r K ⊆ halo G b r L := by
  intro v h
  rw [mem_halo] at *
  exact h.imp id fun h' => (mul_le_mul_of_nonneg_right le (prob_nonneg hb _)).trans h'

theorem halo_flip (p : x ∈ halo G b r K) : r ∈ halo G b x K := by
  rw [mem_halo] at *
  rw [joint_symm G b x r]
  exact p.imp Eq.symm id

theorem halo_relay (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hT : 1 ≤ T)
    (mon : ∀ v, 1 ≤ T * vacancy G b v) (pk : 0 < K) (bt : 2*T ≤ B)
    (h : x ∈ halo G b r (K*B)) (f : y ∈ halo G b x (K*B)) :
    y ∈ halo G b r K := by
  rw [mem_halo]
  by_cases eq : r = y
  · exact Or.inl eq.symm
  right
  have pb : 0 < B := by linarith
  have c := star_pair g hb hT mon (mul_pos pk pb) (halo_flip h) f eq
  rw [le_div_iff₀ (mul_pos pk pb)] at c
  apply le_of_mul_le_mul_right _ pb
  linarith only [c,bt]

theorem halo_move (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hT : 1 ≤ T)
    (mon : ∀ v, 1 ≤ T * vacancy G b v) (pk : 0 < K) (bt : 2*T ≤ B)
    (π : V ↪ V) (eq : ∀ i j, joint G b (π i) (π j) = joint G b i j)
    (a : y ∈ halo G b r (K*B)) (c : z ∈ halo G b r (K*B)) :
    π z ∈ halo G b (π y) K := by
  have h := halo_relay g hb hT mon pk bt (halo_flip a) c
  rw [mem_halo] at *
  rw [eq]
  exact h.imp (congrArg _) id

theorem halo_apart (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hT : 1 ≤ T)
    (mon : ∀ v, 1 ≤ T * vacancy G b v) (pk : 0 < K) (bt : (2*T)*(2*T) ≤ B)
    (π : V ↪ V) (eq : ∀ i j, joint G b (π i) (π j) = joint G b i j)
    (a : y ∈ halo G b r (K*B)) (out : π y ∉ halo G b r K) :
    Disjoint (halo G b r (K*B)) ((halo G b r (K*B)).map π) := by
  have pt : 1 ≤ 2*T := by linarith
  have d := halo_mono (G := G) (r := r) hb (mul_le_mul_of_nonneg_left bt pk.le)
  rw [← mul_assoc] at d
  apply disjoint_left.mpr
  intro v hv hm
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hm
  have h := halo_move g hb hT mon (mul_pos pk (zero_lt_one.trans_le pt))
    (le_refl (2*T)) π eq (d a) (d hu)
  apply out
  apply halo_relay g hb hT mon pk (le_refl (2*T)) _ (halo_flip h)
  exact halo_mono hb (le_mul_of_one_le_right (by positivity) pt) (d hv)

end DimerLimit.Gap
