module

public import RoleRepair.Canonical

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RoleRepair


variable {V M : Type}

variable {I K A : Type} [Fintype I] [Fintype K]
variable {r s : A → A → Prop}

lemma gap (u v : I → A) : ∀ i, i ∈ bad r u v ↔ ¬r (u i) (v i) := by
  simp [bad]

lemma fewer (e : finer r s) (u v : I → A) :
    (bad s u v).card ≤ (bad r u v).card := by
  apply card_le_card
  intro i h
  exact (gap _ _ i).mpr fun z => (gap _ _ i).mp h (e z)

lemma flip (h : Equivalence r) (u v : I → A) : bad r u v = bad r v u := by
  ext i
  rw [gap, gap]
  exact not_congr ⟨h.symm,h.symm⟩

lemma triangle (h : Equivalence r) (u v w : I → A) :
    (bad r u w).card ≤ (bad r u v).card + (bad r v w).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i e
  rw [mem_union,gap,gap]
  exact or_iff_not_imp_left.mpr fun hn z => (gap _ _ i).mp e (h.trans (not_not.mp hn) z)

lemma ident {A : Type} : Equivalence (@Eq A) := ⟨Eq.refl,Eq.symm,Eq.trans⟩

/-- Raw edit cost plus quotient loss bounds the discrepancies visible through the report. See `lem:penalty`. -/
theorem penalty {V M : Type} [Fintype V] [Fintype M] (X C D : Table V M)
    {R : M → M → Prop} (hr : Equivalence R) :
    dist X D R ≤ dist C D Eq + dist X C R := by
  have x := triangle ident X.tie C.tie D.tie
  have y := triangle (liftEq hr) X.op C.op D.op
  have z := fewer (liftMono (show finer Eq R from by rintro _ _ rfl; exact hr.refl _)) C.op D.op
  unfold dist
  omega

/-- A coordinate has a single comparison index, regardless of the side. -/
structure Paired (f g : I → K) : Prop where
  back : ∃ p : K → I, (∀ i, p (f i) = i) ∧ (∀ i, p (g i) = i)

lemma perturb {f g : I → K} (j : Paired f g)
    (h : Equivalence r) (u v : K → A) :
    (bad r (v ∘ f) (v ∘ g)).card ≤
    (bad r (u ∘ f) (u ∘ g)).card + (bad r u v).card := by
  obtain ⟨p,a,b⟩ := j.back
  refine le_trans (card_le_card ?_) ((card_union_le (bad r (u ∘ f) (u ∘ g))
    ((bad r u v).image p)).trans (Nat.add_le_add_left card_image_le _))
  intro i m
  rw [mem_union, gap]
  apply or_iff_not_imp_left.mpr
  intro h0
  by_cases l : r (u (f i)) (v (f i))
  · by_cases z : r (u (g i)) (v (g i))
    · exact False.elim ((gap _ _ i).mp m (h.trans (h.symm l) (h.trans (not_not.mp h0) z)))
    exact mem_image.mpr ⟨g i,(gap _ _ _).mpr z,b i⟩
  exact mem_image.mpr ⟨f i,(gap _ _ _).mpr l,a i⟩

lemma compare {f g : I → K} (j : Paired f g) (h : Equivalence r)
    (u v : K → A) {t : ℕ} (e : (bad r u v).card ≤ t) (z : ∀ i, r (u (f i)) (u (g i))) :
    (bad r (v ∘ f) (v ∘ g)).card ≤ t := by
  have zero : bad r (u ∘ f) (u ∘ g) = ∅ := by
    ext i
    simp [gap,z]
  simpa [zero] using (perturb j h u v).trans (Nat.add_le_add_left e _)

lemma actorsPair (d : Bool) (x y : V) :
    Paired (side (M := M) d x) (side d y) := by
  cases d
  · exact ⟨⟨fun i => (i.1,i.2.1),fun _ => rfl,fun _ => rfl⟩⟩
  exact ⟨⟨fun i => (i.1,i.2.2),fun _ => rfl,fun _ => rfl⟩⟩

lemma productPair (d : Bool) (m n : M) : Paired (slot d m) (slot d n) := by
  cases d
  · exact ⟨⟨Prod.fst, fun _ => rfl, fun _ => rfl⟩⟩
  exact ⟨⟨Prod.snd, fun _ => rfl, fun _ => rfl⟩⟩

lemma labelsPair (m n : M) :
    Paired (fun i : V × V => (m,i)) (fun i => (n,i)) :=
  ⟨⟨Prod.snd, fun _ => rfl, fun _ => rfl⟩⟩

/-- Every compatible candidate fitting the budget passes every threshold test. See `lem:sound`. -/
theorem sound {V M : Type} [Fintype V] [Fintype M] (X D : Table V M)
    {P : V → V → Prop} {R : M → M → Prop} {t : ℕ}
    (h : Compatible X P R) (e : dist X D R ≤ t) :
    finer P (actorsAt D t) ∧ ∀ k, finer R (labelsAt D t k) := by
  have a := (Nat.le_add_right _ _).trans e
  have b := (Nat.le_add_left _ _).trans e
  constructor
  · intro x y p d
    exact compare (actorsPair d x y) ident X.tie D.tie a ((canonical X).2 _ _ h |>.1 p d)
  · intro k
    induction k with
    | zero =>
      intro m n u
      rw [labelsAt]
      apply compare (labelsPair m n) ident X.tie D.tie a
      exact fun i => h.link u (h.actor.refl _) (h.actor.refl _)
    | succ k ih =>
      intro m n u
      rw [labelsAt]
      refine ⟨ih u,fun d => le_trans (fewer (liftMono ih) _ _) ?_⟩
      apply compare (productPair d m n) (liftEq h.role) X.op D.op b
      intro i
      cases d
      · exact h.comp (h.role.refl _) u
      exact h.comp u (h.role.refl _)

end RoleRepair
