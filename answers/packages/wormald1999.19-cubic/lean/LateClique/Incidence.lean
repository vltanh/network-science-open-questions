module

public import LateClique.TailDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d r e j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}


lemma mem_support {v : Fin k} :
    v ∈ support U ↔ ∃ p ∈ U, v = p.1 ∨ v = p.2 := by
  simp [support,star,Finset.Nonempty]

lemma ends_in_support (h : p ∈ U) : p.1 ∈ support U ∧ p.2 ∈ support U :=
  ⟨mem_support.mpr ⟨p,h,Or.inl rfl⟩,mem_support.mpr ⟨p,h,Or.inr rfl⟩⟩

lemma Target.inside (he : Target d E) (hu : U ⊆ E) : U ⊆ insidePairs E U := by
  intro p hp
  exact mem_filter.mpr ⟨mem_product.mpr (ends_in_support hp),he.1 p (hu hp),
    fun h => (mem_sdiff.mp h).2 hp⟩

lemma Target.all_active (he : Target d E) (hd : 1 ≤ d) : support E = univ := by
  ext v
  simp only [support,mem_filter,mem_univ,true_and,← card_pos,he.2]
  exact iff_true_intro hd

lemma Target.degree (he : Target d E) (hu : U ⊆ E) (v : Fin k) : #(star U v) ≤ d := by
  rw [← he.2 v]
  exact card_le_card (filter_subset_filter _ hu)

lemma incidence_sum (he : Target d E) (hu : U ⊆ E) :
    ∑ v ∈ support U, #(star U v) = 2 * #U := by
  have hc (v : Fin k) :
      #(star U v) = ∑ p ∈ U, ((if v = p.1 then 1 else 0)+(if v = p.2 then 1 else 0)) := by
    have h : #(star U v) = ∑ _p ∈ star U v, (1:ℕ) := by simp
    rw [h,star,sum_filter]
    refine sum_congr rfl ?_
    intro p hp
    have hne := (he.1 p (hu hp)).ne
    by_cases hv : v = p.1
    · simp [hv,hne]
    simp [hv]
  simp_rw [hc]
  rw [sum_comm]
  have h (p : Fin k × Fin k) (hp : p ∈ U) :
      (∑ v ∈ support U, ((if v = p.1 then 1 else 0)+(if v = p.2 then 1 else 0))) = 2 := by
    obtain ⟨hx,hy⟩ := ends_in_support hp
    simp [sum_add_distrib,hx,hy]
  rw [sum_congr rfl h]
  simp [mul_comm]

lemma Target.size (he : Target d E) (hd : 1 ≤ d) : 2 * #E = k * d := by
  rw [← incidence_sum he (Subset.refl E),he.all_active hd]
  simp [he.2]

lemma Target.nonempty (he : Target d E) (hd : 1 ≤ d) (hk : 1 ≤ k) : E.Nonempty := by
  have : 0 < 2 * #E := by rw [he.size hd]; positivity
  exact card_pos.mp (by omega)

lemma Target.handshake (he : Target d E) (hu : U ⊆ E) :
    2 * #U ≤ #(support U) * d := by
  rw [← incidence_sum he hu]
  simpa using sum_le_sum (s := support U) (fun v _ => he.degree hu v)

lemma layer_iff (hd : 1 ≤ d) : layer d e ≤ r ↔ 2 * e ≤ r*d := by
  unfold layer
  rw [Nat.div_le_iff_le_mul hd]
  omega

lemma layer_min (hd : 1 ≤ d) (e : ℕ) : 2*e ≤ layer d e * d :=
  (layer_iff hd).mp le_rfl

lemma layer_mono (hd : 1 ≤ d) {e' : ℕ} (h : e ≤ e') : layer d e ≤ layer d e' :=
  (layer_iff hd).mpr <| (Nat.mul_le_mul_left _ h).trans (layer_min hd _)

lemma layer_step (hd : 3 ≤ d) (e : ℕ) : layer d e ≤ layer d (e-1) + 1 := by
  apply (layer_iff (by omega : 1 ≤ d)).mpr
  rw [Nat.add_mul,one_mul]
  have := layer_min (by omega : 1 ≤ d) (e-1)
  omega

lemma layer_bound (hd : 1 ≤ d) (he : Target d E) (hu : U ⊆ E) :
    layer d #U ≤ #(support U) ∧ #(support U) ≤ k := by
  exact ⟨(layer_iff hd).mpr (he.handshake hu),by simpa using card_le_univ (support U)⟩

lemma layer_child (hd : 3 ≤ d) (he : Target d E) (hp : p ∈ E) :
    layer d #(E.erase p) = k := by
  have hd1 : 1 ≤ d := by omega
  have ht := he.size hd1
  obtain ⟨h,h'⟩ := layer_bound hd1 he (erase_subset p E)
  apply le_antisymm (h.trans h')
  by_contra! hx
  have h := Nat.mul_le_mul_right d (show layer d #(E.erase p) + 1 ≤ k by omega)
  rw [Nat.add_mul,one_mul] at h
  have hmin := layer_min hd1 #(E.erase p)
  have hc := card_erase_of_mem hp
  omega

lemma full_card_star (v : Fin k) : #(star (fullSet k) v) = k-1 := by
  let f (p : Fin k × Fin k) := if v = p.1 then p.2 else p.1
  let g (w : Fin k) := if v < w then (v,w) else (w,v)
  have h (p : Fin k × Fin k) (hp : p ∈ star (fullSet k) v) :
      p.1 < p.2 ∧ (v = p.1 ∨ v = p.2) := by simpa [star,fullSet] using hp
  have hc : #(star (fullSet k) v) = #((univ : Finset (Fin k)).erase v) := by
    apply card_bij' (fun p _ => f p) (fun w _ => g w)
    · intro p hp
      obtain ⟨hlt,hv|hv⟩ := h p hp
      · simp [f,hv,hlt.ne']
      · simp [f,hv,hlt.ne,hlt.ne']
    · intro w hw
      have hne := (mem_erase.mp hw).1
      by_cases hl : v < w
      · simp [g,star,fullSet,hl]
      simp [g,star,fullSet,hl,show w < v by omega]
    · intro p hp
      obtain ⟨hlt,hv|hv⟩ := h p hp
      · simp [f,g,hv,hlt]
      simp [f,g,hv,hlt.ne',not_lt_of_ge hlt.le]
    · intro w hw
      have hne := (mem_erase.mp hw).1
      by_cases hl : v < w <;> simp [f,g,hl,hne.symm]
  simpa [card_erase_of_mem (mem_univ v)] using hc

lemma full_target (d : ℕ) : Target d (fullSet (d+1)) := by
  exact ⟨fun _ h => (mem_filter.mp h).2,fun v => by rw [full_card_star,Nat.add_sub_cancel]⟩

lemma full_size (hk : 2 ≤ k) : 2 * #(fullSet k) + k = k^2 := by
  have h : Target (k-1) (fullSet k) :=
    ⟨fun _ h => (mem_filter.mp h).2,full_card_star⟩
  rw [h.size (by omega),Nat.mul_sub,mul_one,sq]
  have : k ≤ k*k := by simpa using Nat.mul_le_mul_right k (by omega : 1 ≤ k)
  omega

lemma inside_all (he : Target d E) (hd : 1 ≤ d) : insidePairs E E = fullSet k := by
  ext p
  simp [insidePairs,he.all_active hd,fullSet]

lemma inside_full (U : EdgeSet k) (hu : U ⊆ fullSet k) :
    insidePairs (fullSet k) U = U := by
  ext p
  constructor
  · intro h
    have hp := (mem_filter.mp h).2
    by_contra hp'
    exact hp.2 <| mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ p,hp.1⟩,hp'⟩
  · intro h
    exact mem_filter.mpr ⟨mem_product.mpr (ends_in_support h),(mem_filter.mp (hu h)).2,
      fun h' => (mem_sdiff.mp h').2 h⟩

lemma size_two (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) : 2 ≤ k := by
  obtain ⟨⟨x,y⟩,h⟩ := he.nonempty hd hk
  have hxy : x < y := he.1 _ h
  omega

end LateClique
