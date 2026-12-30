module

public import RoleRepair.Distance

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RoleRepair


variable {V M : Type}

variable {I K A : Type} [Fintype I] [Fintype K]
variable {r : A → A → Prop}

lemma neighbours {T : I → I → Prop} {x y : I} :
    y ∈ block T x ↔ T x y := by simp [block]

lemma uniform (h : Equivalence r) (a b : I → A) (i : I) (S : Finset I)
    (m : ∀ j ∈ S, r (a i) (a j) ∧ r (b i) (b j))
    (e : (bad r a b).card < S.card) : r (a i) (b i) := by
  by_contra hn
  apply Nat.not_le.mpr e
  apply card_le_card
  intro j hj
  obtain ⟨x,y⟩ := m j hj
  exact (gap _ _ j).mpr fun z => hn (h.trans x (h.trans z (h.symm y)))

lemma strict {f g : I → K} (j : Paired f g) (h : Equivalence r)
    (u v : K → A) {t : ℕ} (e : (bad r u v).card ≤ t) (i : I) (S : Finset I)
    (big : 2*t < S.card)
    (m : ∀ k ∈ S, r (u (f i)) (u (f k)) ∧ r (u (g i)) (u (g k)))
    (o : (bad r (v ∘ f) (v ∘ g)).card ≤ t) : r (u (f i)) (u (g i)) := by
  apply uniform h (u ∘ f) (u ∘ g) i S m
  have p := perturb j h v u
  rw [flip h v u] at p
  omega

variable [Fintype V] [Fintype M]

lemma actorsExact (X D : Table V M) {t b c : ℕ} (g : margin X t b c)
    (e : dist X D (roles X) ≤ t) : actorsAt D t = people X := by
  have q := (canonical X).1
  ext x y
  refine ⟨?_, fun h => (sound X D q e).1 h⟩
  intro a d i
  apply strict (actorsPair d x y) ident X.tie D.tie ((Nat.le_add_right _ _).trans e) i
    (block (roles X) i.1 ×ˢ block (people X) i.2) _ _ (a d)
  · rw [card_product, Nat.mul_comm (block (roles X) i.1).card]
    exact lt_of_lt_of_le g.2.2.1 (Nat.mul_le_mul (g.1.1 _) (g.1.2 _))
  intro j r
  obtain ⟨m,n⟩ := mem_product.mp r
  have m' := neighbours.mp m
  have n' := neighbours.mp n
  cases d
  · exact ⟨q.link m' n' (q.actor.refl x),q.link m' n' (q.actor.refl y)⟩
  exact ⟨q.link m' (q.actor.refl x) n',q.link m' (q.actor.refl y) n'⟩

lemma supportExact (X D : Table V M) {t b c : ℕ} (g : margin X t b c)
    (e : dist X D (roles X) ≤ t) : labelsAt D t 0 = stage X 0 := by
  have q := (canonical X).1
  have a := (Nat.le_add_right _ _).trans e
  ext m n
  rw [labelsAt,stage]
  constructor
  · intro z i
    apply strict (labelsPair m n) ident X.tie D.tie a i
      (block (people X) i.1 ×ˢ block (people X) i.2) _ _ z
    · rw [card_product]
      exact lt_of_lt_of_le g.2.1 (Nat.mul_le_mul (g.1.1 _) (g.1.1 _))
    intro j f
    obtain ⟨x,y⟩ := mem_product.mp f
    exact ⟨q.link (q.role.refl m) (neighbours.mp x) (neighbours.mp y),
      q.link (q.role.refl n) (neighbours.mp x) (neighbours.mp y)⟩
  exact compare (labelsPair m n) ident X.tie D.tie a

omit [Fintype V] [Fintype M] in
lemma previous (X : Table V M) (k : ℕ) : finer (stage X k) (stage X 0) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro m n h
    rw [stage] at h
    exact ih h.1

lemma roleExact (X D : Table V M) {t b c : ℕ} (g : margin X t b c)
    (e : dist X D (roles X) ≤ t) (k : ℕ) : labelsAt D t k = stage X k := by
  induction k with
  | zero => exact supportExact X D g e
  | succ k ih =>
    have q := (canonical X).1
    have le : finer (roles X) (stage X k) := fun _ _ h => h k
    have a := (fewer (liftMono le) X.op D.op).trans ((Nat.le_add_left _ _).trans e)
    have j := liftEq (stageEq X k)
    ext m n
    rw [labelsAt,stage,ih]
    refine and_congr_right fun f => ⟨?_,?_⟩
    · intro o d i
      rcases g.2.2.2.2 with l|l
      · apply strict (productPair d m n) j X.op D.op a i (block (roles X) i)
          (lt_of_lt_of_le l (g.1.2 _)) _ (o d)
        intro y h
        have r := neighbours.mp h
        cases d
        · exact ⟨liftMono le (q.comp r (q.role.refl m)), liftMono le (q.comp r (q.role.refl n))⟩
        exact ⟨liftMono le (q.comp (q.role.refl m) r), liftMono le (q.comp (q.role.refl n) r)⟩
      exact liftMono le (stable X (l (previous X k f)) d i)
    exact fun h d => compare (productPair d m n) j X.op D.op a (h d)

/-- Thresholds recover actor classes, every role refinement and the limiting relation. See `thm:decoder`. -/
theorem decoder {V M : Type} [Fintype V] [Fintype M] (X D : Table V M)
    {t b c : ℕ} (g : margin X t b c) (e : dist X D (roles X) ≤ t) :
    actorsAt D t = people X ∧
      (∀ k, labelsAt D t k = stage X k) ∧
      (fun m n => ∀ k, labelsAt D t k m n) = roles X := by
  have aux := roleExact X D g e
  refine ⟨actorsExact X D g e, aux,?_⟩
  ext m n
  simp [aux,roles]

/-- Every admissible competitor refines both clean partitions. See `thm:refine`. -/
theorem refine {V M : Type} [Fintype V] [Fintype M] (X D Y : Table V M)
    {t b c : ℕ} {P : V → V → Prop} {R : M → M → Prop}
    (g : margin X t b c) (e : dist X D (roles X) ≤ t)
    (h : Compatible Y P R) (j : dist Y D R ≤ t) :
    finer P (people X) ∧ finer R (roles X) := by
  obtain ⟨u,v⟩ := sound Y D h j
  obtain ⟨a,k,_⟩ := decoder X D g e
  rw [a] at u
  exact ⟨u, fun _ _ d i => by rw [← k]; exact v i d⟩

end RoleRepair
