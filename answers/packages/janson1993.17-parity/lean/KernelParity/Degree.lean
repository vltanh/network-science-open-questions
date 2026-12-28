module

public import KernelParity.Defs

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity


/-- Closure under outgoing arcs is equivalent to reachability. See `lem:paths`. -/
theorem strong_iff {n : ℕ} (G : Graph n) :
    Strong G ↔ ∀ i j, Relation.ReflTransGen (fun u v => 0 < G u v) i j := by
  constructor
  · intro h i j
    let E := fun u v => 0 < G u v
    exact h (Relation.ReflTransGen E i) (fun _ _ he hp => hp.tail he)
      i j Relation.ReflTransGen.refl
  · intro h P hp i j hi
    induction h i j with
    | refl => exact hi
    | tail _ he ih => exact hp _ _ he ih

variable {n r : ℕ} {G : Graph n}

lemma sum_indeg (G : Graph n) : (∑ i, indeg G i) = arcs G := by
  unfold indeg arcs outdeg
  exact sum_comm

lemma mem_kernels : G ∈ kernels r n ↔ Kernel r G := by
  rw [kernels,mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  rw [Fintype.mem_piFinset]
  intro i
  rw [Fintype.mem_piFinset]
  intro j
  rw [mem_range]
  have ho : G i j ≤ outdeg G i := single_le_sum (f := G i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have ha : outdeg G i ≤ arcs G :=
    single_le_sum (f := outdeg G) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have he := h.2.2
  omega

@[simp] lemma mem_high : G ∈ highSet r n ↔ Kernel r G ∧ High G := by
  simp [highSet,mem_kernels]

@[simp] lemma mem_low : G ∈ lowSet r n ↔ Kernel r G ∧ Low G := by
  simp [lowSet,mem_kernels]

/-- A mixed vertex makes the degree bound strict. See `lem:bound`. -/
theorem bound {n r : ℕ} {G : Graph n} (h : Kernel r G) :
    n ≤ 2*r ∧ (High G → n < 2*r) := by
  have le : ∀ i ∈ (univ : Finset (Fin n)), 3 ≤ indeg G i + outdeg G i :=
    fun i _ => (h.1 i).2.2
  have he : (∑ _i : Fin n, 3) = 3*n := by simp [mul_comm]
  have hs : (∑ i, (indeg G i + outdeg G i)) = (n+r) + (n+r) := by
    rw [sum_add_distrib,sum_indeg,← show arcs G = ∑ i, outdeg G i from rfl,h.2.2]
  constructor
  · have hle := sum_le_sum le
    rw [he,hs] at hle
    omega
  · rintro ⟨x,_,ha,hb⟩
    have lt := sum_lt_sum le ⟨x,mem_univ _,by omega⟩
    rw [he,hs] at lt
    omega

lemma forced_ne {x y : Fin n} (h : Forced G x y) : x ≠ y := by
  rintro rfl
  have ha := h.1
  have hb := h.2.2.2.1
  omega

lemma first_unique {x y : Fin n} (h : First G x) (g : First G y) : x = y :=
  le_antisymm (h.2 _ g.1) (g.2 _ h.1)

lemma anchor_exists (hr : 0 < r) (h : Kernel r G) : ∃ x, Anchor G x := by
  have big : ∀ f : Fin n → ℕ, (∑ i, f i) = n+r → ∃ i, 1 < f i := by
    intro f hf
    by_contra! ht
    have hb : (∑ i, f i) ≤ ∑ _ : Fin n, 1 := sum_le_sum (fun i _ => ht i)
    simp [hf] at hb
    omega
  obtain ⟨a,ha⟩ := big (indeg G) ((sum_indeg G).trans h.2.2)
  obtain ⟨b,hb⟩ := big (outdeg G) h.2.2
  by_contra! hn
  have hc : ∀ i j, 0 < G i j → 1 < indeg G i → 1 < indeg G j := by
    intro i j he hi
    have h1 := (h.1 i).2.1
    have h2 : ¬ 1 < outdeg G i := fun g => hn i (Or.inl ⟨hi,g⟩)
    obtain ⟨h3,_,h4⟩ := h.1 j
    by_contra! hj
    exact hn i (Or.inr ⟨j,hi,by omega,he,by omega,by omega⟩)
  exact hn b (Or.inl ⟨h.2.1 (fun i => 1 < indeg G i) hc a b ha,hb⟩)

/-- The first anchor is either mixed or the tail of a forced pair. See `lem:choice`. -/
theorem dichotomy {n r : ℕ} {G : Graph n} (hr : 0 < r) (h : Kernel r G) :
    (High G ∨ Low G) ∧ ¬(High G ∧ Low G) := by
  obtain ⟨i,hi⟩ := anchor_exists hr h
  obtain ⟨x,hx,hmin⟩ := exists_min_image (univ.filter (Anchor G)) id
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have first : First G x :=
    ⟨(mem_filter.mp hx).2,fun j hj => hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  constructor
  · rcases first.1 with hmix|⟨y,hy⟩
    · exact Or.inl ⟨x,first,hmix⟩
    · exact Or.inr ⟨x,y,first,hy⟩
  · rintro ⟨⟨u,hu,_,hy⟩,⟨v,w,hv,_,hz,_⟩⟩
    have eq := first_unique hu hv
    subst v
    omega

end KernelParity
