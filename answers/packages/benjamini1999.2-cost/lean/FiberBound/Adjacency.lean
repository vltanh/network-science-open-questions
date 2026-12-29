module

public import FiberBound.Bags

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

variable {M : Type} [Group M]

variable [Fintype Q]

def nonid (M : Type) [Group M] [Fintype M] : Finset M := univ.erase 1

@[simp] lemma mem_nonid [Fintype M] {b : M} : b ∈ nonid M ↔ b ≠ 1 := by simp [nonid]

lemma card_nonid [Fintype M] : ((nonid M).card:ℝ) = Fintype.card M-1 := by
  rw [nonid,card_erase_of_mem (mem_univ _),card_univ,
    Nat.cast_sub (show 1 ≤ Fintype.card M from Fintype.card_pos), Nat.cast_one]

def occupied (K : Finset (Flag M Q)) (x : Bags M Q) : Finset (Equiv.Perm Q) :=
  univ.filter fun σ => (x,σ) ∈ K

@[simp] lemma mem_occupied {K : Finset (Flag M Q)} {x : Bags M Q} {σ : Equiv.Perm Q} :
    σ ∈ occupied K x ↔ (x,σ) ∈ K := by simp [occupied]

def support (K : Finset (Flag M Q)) : Finset (Bags M Q) := K.image Prod.fst

@[simp] lemma mem_support {K : Finset (Flag M Q)} {x : Bags M Q} :
    x ∈ support K ↔ (occupied K x).Nonempty := by
  simp [support,Finset.Nonempty,Prod.exists]

lemma sum_bags (K : Finset (Flag M Q)) (f : Flag M Q → ℝ) :
    ∑ v ∈ K, f v = ∑ x ∈ support K, ∑ σ ∈ occupied K x, f (x,σ) := by
  rw [← sum_fiberwise_of_maps_to (t := support K) (g := Prod.fst)
    (fun v hv => mem_image_of_mem Prod.fst hv) f]
  refine sum_congr rfl fun x _ => sum_bij (fun v _ => v.2) ?_ ?_ ?_ ?_
  · rintro ⟨y,a⟩ hv
    obtain ⟨h,rfl⟩ := mem_filter.mp hv
    exact mem_occupied.mpr h
  · intro v hv w hw h
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) h
  · intro a ha
    exact ⟨(x,a),mem_filter.mpr ⟨mem_occupied.mp ha,rfl⟩,rfl⟩
  · intro v hv
    rw [← (mem_filter.mp hv).2]

variable [Fintype M]

def neighbors (J : Finset Q) (v : Flag M Q) : Finset (Flag M Q) :=
  (((chosen J v.2 ×ˢ nonid M).sigma (fun p => uses J univ p.1))).image
    (fun p => (hop p.1.1 p.1.2 * v.1,p.2))

@[simp] lemma mem_neighbors {J : Finset Q} {v w : Flag M Q} :
    w ∈ neighbors J v ↔ joined J v w := by
  constructor
  · intro h
    obtain ⟨⟨⟨i,b⟩,σ⟩,hp,rfl⟩ := mem_image.mp h
    simp at hp
    exact ⟨i,hp.1.1,hp.2,b,hp.1.2,rfl⟩
  · rintro ⟨i,hi,hj,b,hb,he⟩
    exact mem_image.mpr ⟨⟨(i,b),w.2⟩,by simp [hi,hb,hj],Prod.ext he.symm rfl⟩

omit [Fintype Q] in
lemma neighbors_count (J : Finset Q) (v : Flag M Q) (K : Finset (Flag M Q))
    (C : Bags M Q → Finset (Equiv.Perm Q))
    (hc : ∀ w : Flag M Q, w ∈ K ↔ joined J v w ∧ w.2 ∈ C w.1) :
    (K.card:ℝ) = ∑ i ∈ chosen J v.2, ∑ b ∈ nonid M, count J (C (hop i b * v.1)) i := by
  let A := chosen J v.2 ×ˢ nonid M
  let B := fun p : Q × M => uses J (C (hop p.1 p.2 * v.1)) p.1
  have he : (A.sigma B).card = K.card := by
    refine card_bij (fun p _ => (hop p.1.1 p.1.2 * v.1,p.2)) ?_ ?_ ?_
    · rintro ⟨⟨i,b⟩,σ⟩ h
      simp [A,B] at h
      exact (hc _).mpr ⟨⟨i,h.1.1,h.2.2,b,h.1.2,rfl⟩,h.2.1⟩
    · rintro ⟨⟨i,b⟩,σ⟩ h ⟨⟨j,c⟩,τ⟩ h' he
      simp [A] at h h'
      obtain ⟨rfl,rfl⟩ := unique_point (i := i) (j := j) h.1.2 h'.1.2
        (mul_right_cancel (congrArg Prod.fst he))
      have hστ : σ = τ := congrArg Prod.snd he
      subst τ; rfl
    · rintro ⟨w,σ⟩ hw
      obtain ⟨⟨i,hi,hj,b,hb,he⟩,hσ⟩ := (hc _).mp hw
      change w = _ at he
      subst w
      exact ⟨⟨(i,b),σ⟩,by simp [A,B,hi,hb,hj, show σ ∈ C _ from hσ],rfl⟩
  rw [← he,card_sigma,Nat.cast_sum,sum_product]
  rfl

lemma degree_card (J : Finset Q) (v : Flag M Q) :
    ((neighbors J v).card:ℝ) = J.card * ((Fintype.card M:ℝ)-1) * width J := by
  rw [neighbors_count J v _ (fun _ => univ) (by simp)]
  simp [card_nonid,mul_assoc]

lemma induced_formula (J : Finset Q) (K : Finset (Flag M Q)) (v : Flag M Q) :
    induced (joined J) K v = ∑ i ∈ chosen J v.2, ∑ b ∈ nonid M,
      count J (occupied K (hop i b*v.1)) i := by
  exact neighbors_count J v _ (occupied K) (fun w => by simp [and_comm])

lemma degree_sum (J : Finset Q) (K : Finset (Flag M Q)) :
    (∑ v ∈ K, induced (joined J) K v) = ∑ x ∈ support K, ∑ i : Q,
      ∑ b ∈ nonid M, count J (occupied K x) i * count J (occupied K (hop i b*x)) i := by
  rw [sum_bags]
  refine sum_congr rfl fun x _ => ?_
  have he (σ : Equiv.Perm Q) : induced (joined J) K (x,σ) =
      ∑ i : Q, if i ∈ chosen J σ then ∑ b ∈ nonid M,
        count J (occupied K (hop i b*x)) i else 0 := by
    rw [induced_formula,← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_sum]
  rfl

/-- Take every flag meeting a fixed point. -/
lemma star (J : Finset Q) (hj : 0 < J.card) (a : ℝ)
    (ha : a ∈ upperBounds (finiteScores (joined (M := M) J))) :
    (Fintype.card M-1:ℝ)*width J ≤ a := by
  obtain ⟨i,hi⟩ := card_pos.mp hj
  let K : Finset (Flag M Q) :=
    (univ.image (hop (M := M) i)) ×ˢ (uses J univ i)
  have ho (c : M) : occupied K (hop i c) = uses J univ i := by
    ext σ
    simp [K]
  have hu : i ∈ chosen J 1 := (mem_chosen _ _ _).mpr hi
  have hk : K.Nonempty := ⟨(hop i (1:M),1),by simp [K,hu]; exact ⟨1,hop_one _⟩⟩
  have hd (v : Flag M Q) (hv : v ∈ K) :
      (Fintype.card M-1:ℝ)*width J ≤ induced (joined J) K v := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    obtain ⟨b,_,hb⟩ := mem_image.mp h₁
    rw [induced_formula]
    refine le_trans ?_ (single_le_sum (f := fun j => ∑ c ∈ nonid M,
      count J (occupied K (hop j c * v.1)) j)
      (fun _ _ => sum_nonneg fun _ _ => count_nonneg _ _ _) (mem_uses _ _ _ _ |>.mp h₂).2)
    rw [← hb]
    simp [hop_prod,ho,card_nonid]
  refine le_trans ?_ (ha (show _ ∈ finiteScores (joined J) from ⟨K,hk,rfl⟩))
  rw [le_div_iff₀ (by exact_mod_cast card_pos.mpr hk)]
  simpa [mul_comm] using sum_le_sum hd

end Incidence

end FiberBound
