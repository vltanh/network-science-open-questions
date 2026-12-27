module

public import ExactSwitch.Reduction

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

variable {a b c d A B C D : V}

omit [Fintype V] in
theorem frame_valid (a b c d : V) : Valid false (frame a b c d) := by
  constructor
  · intro i j
    unfold frame Pairs
    grind
  · intro i
    change frame a b c d i i = 0
    simp [frame]

theorem Four.exactly (f : Four a b c d) (n : Fintype.card V = k + 2) :
    Exact (frame a b c d) k := by
  apply (tightOrder (frame_valid a b c d) n).mpr
  refine ⟨⟨a,c,f.2.1,by simp [frame, Pairs]⟩,?_⟩
  intro i j t ij it x y
  unfold Four at f
  unfold frame Pairs at x y
  grind

omit [Fintype V] in
theorem Four.balance (f : Four a b c d) (i j : V) :
    frame a b c d i j + edge a c i j + edge b d i j =
      (if i = j then 0 else 1) + edge a b i j + edge c d i j := by
  rw [add_assoc, add_assoc, f.unit, f.cross.unit]
  unfold Four at f
  unfold frame Pairs
  grind

theorem Four.degree (f : Four a b c d) (i : V) :
    degree (frame a b c d) i + 1 = Fintype.card V := by
  have h := sum_congr (s₁ := univ) rfl (fun j _ ↦ f.balance i j)
  simp [edge, ite_and, sum_add_distrib] at h
  have u : (∑ j : V, if i = j then 0 else 1 : ℕ) + 1 = Fintype.card V := by
    have diag : (∑ j : V, if i = j then 1 else 0) = 1 := by simp
    have ones : (∑ _j : V, (1 : ℕ)) = Fintype.card V := by simp
    conv_lhs => rhs; rw [← diag]
    rw [← ones, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> decide
  unfold ExactSwitch.degree
  omega

omit [Fintype V] in
private lemma available (v : Valid false G) (f : Four a b c d)
    (ab : 0 < G a b) (cd : 0 < G c d) (i j : V) :
    edge a b i j + edge c d i j ≤ G i j := by
  rw [f.unit]
  have sym := v.symm i j
  unfold Pairs
  grind

private lemma direct (n : Fintype.card V = k + 2) (f : Four a b c d) (t : Four A B C D)
    {i j u v : V} (s : Four i j u v) (ij : 0 < frame a b c d i j)
    (uv : 0 < frame a b c d u v)
    (eq : ∀ x y, frame A B C D x y + edge i j x y + edge u v x y =
      frame a b c d x y + edge i u x y + edge j v x y) :
    Walk false k (frame a b c d) (frame A B C D) := by
  apply Relation.ReflTransGen.single
  exact ⟨frame_valid .., f.exactly n, frame_valid .., t.exactly n, i,j,u,v,Or.inr s,
    fun x y ↦ ⟨available (frame_valid ..) s ij uv x y, eq x y⟩⟩

private lemma rear (n : Fintype.card V = k + 2) (f : Four a b c d) :
    Walk false k (frame a b c d) (frame a b d c) := by
  have r := f
  unfold Four at r
  have t : Four a b d c := by unfold Four; grind
  apply direct n f t (show Four a d c b by unfold Four; grind)
  · unfold frame Pairs
    grind
  · unfold frame Pairs
    grind
  · intro x y
    have g := f.balance x y
    have h := t.balance x y
    unfold edge at *
    omega

private lemma cross (n : Fintype.card V = k + 2) (f : Four a b c d) :
    Walk false k (frame a b c d) (frame c b a d) := by
  have r := f
  unfold Four at r
  have t : Four c b a d := by unfold Four; grind
  apply direct n f t (show Four a b d c by unfold Four; grind)
  · unfold frame Pairs
    grind
  · unfold frame Pairs
    grind
  · intro x y
    have g := f.balance x y
    have h := t.balance x y
    unfold edge at *
    omega

private lemma fresh (n : Fintype.card V = k + 2) (f : Four a b c d) (t : Four A b c d)
    (ne : A ≠ a) : Walk false k (frame a b c d) (frame A b c d) := by
  have r := f
  have z := t
  unfold Four at r z
  apply direct n f t (show Four a b c A by unfold Four; grind)
  · unfold frame Pairs
    grind
  · unfold frame Pairs
    grind
  · intro x y
    have g := f.balance x y
    have h := t.balance x y
    unfold edge at *
    omega

omit [Fintype V] in
private lemma reflect (a b c d : V) : frame b a d c = frame a b c d := by
  funext i j
  unfold frame Pairs
  grind

omit [Fintype V] in
private lemma rotate (a b c d : V) : frame c d a b = frame a b c d := by
  funext i j
  unfold frame Pairs
  grind

omit [Fintype V] in
private lemma reverse_frame (a b c d : V) : frame d c b a = frame a b c d :=
  (reflect c d a b).trans (rotate a b c d)

private lemma place (n : Fintype.card V = k + 2) (f : Four a b c d) (x : V) :
    ∃ y z w, Four x y z w ∧ Walk false k (frame a b c d) (frame x y z w) ∧
      (x ≠ b → y = b) ∧ (x ≠ c → z = c) ∧ (x ≠ d → w = d) := by
  have u := f
  unfold Four at u
  by_cases ea : x = a
  · subst x
    exact ⟨b,c,d,f,Relation.ReflTransGen.refl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
  by_cases eb : x = b
  · subst x
    have v := rear n f
    rw [← reflect a b d c] at v
    exact ⟨a,c,d,by unfold Four; grind,v,by grind⟩
  by_cases ec : x = c
  · subst x
    exact ⟨b,a,d,by unfold Four; grind,cross n f,by grind⟩
  by_cases ed : x = d
  · subst x
    have v := (cross n f).trans (rear n (show Four c b a d by unfold Four; grind))
    have w := v.trans (cross n (show Four c b d a by unfold Four; grind))
    exact ⟨b,c,a,by unfold Four; grind,w,by grind⟩
  have t : Four x b c d := by unfold Four; grind
  exact ⟨b,c,d,t,fresh n f t ea,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

/-- Frames on arbitrary ordered quadruples communicate by independent switches.
    `lem:frames` -/
theorem frame_connected (n : Fintype.card V = k + 2) (f : Four a b c d) (t : Four A B C D) :
    Walk false k (frame a b c d) (frame A B C D) := by
  obtain ⟨b₁,c₁,d₁,f₁,w₁,_⟩ := place n f A
  unfold Four at f₁ t
  obtain ⟨a₂,d₂,c₂,f₂,w₂,y₂,_⟩ := place n (show Four b₁ A d₁ c₁ by unfold Four; grind) B
  have aeq := y₂ (by grind)
  subst a₂
  rw [reflect A b₁ c₁ d₁, reflect A B c₂ d₂] at w₂
  unfold Four at f₂
  obtain ⟨d₃,a₃,b₃,f₃,w₃,_,z₃,u₃⟩ := place n (show Four c₂ d₂ A B by unfold Four; grind) C
  have aeq := z₃ (by grind)
  have beq := u₃ (by grind)
  subst a₃ b₃
  rw [rotate A B c₂ d₂, rotate A B C d₃] at w₃
  unfold Four at f₃
  obtain ⟨c₄,b₄,a₄,_,w₄,y₄,z₄,u₄⟩ := place n (show Four d₃ C B A by unfold Four; grind) D
  rw [y₄ (by grind), z₄ (by grind), u₄ (by grind), reverse_frame A B C d₃,
    reverse_frame A B C D] at w₄
  exact w₁.trans (w₂.trans (w₃.trans w₄))

end ExactSwitch
