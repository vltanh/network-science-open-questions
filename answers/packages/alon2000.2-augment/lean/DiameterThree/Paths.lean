module

public import DiameterThree.Padded

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

open Matrix

variable {V : Type} [Fintype V]

variable {G H : SimpleGraph V} {A R : Kernel V} {d : ℝ}

def beginH (A R : Kernel V) := R + R*(A+R) + A*R

def mixed (A R : Kernel V) :=
  beginH A R + R*(A*A) + A*(A*R) + R*(A*R) + (A+R)*(R*(A+R))

lemma begin_good (a : good A) (b : good R) : good (beginH A R) :=
  (b.add (b.mul (a.add b))).add (a.mul b)

lemma mix_good (a : good A) (b : good R) : good (mixed A R) :=
  ((((begin_good a b).add (b.mul (a.mul a))).add (a.mul (a.mul b))).add
     (b.mul (a.mul b))).add ((a.add b).mul (b.mul (a.add b)))

lemma Model.split_path (h : Model G A d) {i u j : V}
    (g : Step (G ⊔ H) i u) (f : Step (G ⊔ H) u j) :
    (i = j ∨ 1 ≤ A i j ∨ 1 ≤ (A*A) i j) ∨ 1 ≤ beginH A (edge H) i j := by
  have a := h.pos
  have b := edge_good H
  have L := b i j
  have M := b.mul (a.add b) i j
  have N := a.mul b i j
  simp only [Step, SimpleGraph.sup_adj] at g f
  simp only [beginH, Matrix.add_apply]
  rcases g with rfl|g|g
  · rcases f with rfl|f|f
    · exact Or.inl (.inl rfl)
    · exact Or.inl (.inr (.inl (h.hit f)))
    · right; linarith [edge_hit f]
  · rcases f with rfl|f|f
    · exact Or.inl (.inr (.inl (h.hit g)))
    · exact Or.inl (.inr (.inr (across a a (h.hit g) (h.hit f))))
    · right; linarith [across a b (h.hit g) (edge_hit f)]
  · rcases f with rfl|f|f
    · right; linarith [edge_hit g]
    · have t : 1 ≤ (A + edge H) u j := (h.hit f).trans (le_add_of_nonneg_right (b u j))
      right; linarith [across b (a.add b) (edge_hit g) t]
    · have t : 1 ≤ (A + edge H) u j := (edge_hit f).trans (le_add_of_nonneg_left (a u j))
      right; linarith [across b (a.add b) (edge_hit g) t]


lemma Model.cover_all (h : Model G A d) (hr : Three (G ⊔ H)) (i j : V) :
    1 ≤ (ball A d + mixed A (edge H)) i j := by
  obtain ⟨u,v,f,g,t⟩ := hr i j
  have a := h.pos
  have b := edge_good H
  have c := a.add b
  have k := (h.cover i j).1
  have m := mix_good a b i j
  rw [Matrix.add_apply]
  have near (e : Near A i j) := le_add_of_le_of_nonneg ((h.cover i j).2 e) m
  have eq : mixed A (edge H) = beginH A (edge H) * A + edge H +
      (A+edge H)*edge H + (A+edge H)*((A+edge H)*edge H) := by
    simp only [mixed, beginH, add_mul, mul_add, mul_assoc]
    ext u v
    simp only [Matrix.add_apply]
    ring
  have left := h.split_path f g
  simp only [Step, SimpleGraph.sup_adj] at t
  rcases t with rfl|t|t
  · rcases left with (e|e|e)|e
    · exact near (.inl e)
    · exact near (.inr (.inl e))
    · exact near (.inr (.inr (.inl e)))
    · have m' : beginH A (edge H) i v ≤ mixed A (edge H) i v := by
        simp only [mixed, Matrix.add_apply]
        linarith only [b.mul (a.mul a) i v, a.mul (a.mul b) i v,
          b.mul (a.mul b) i v, c.mul (b.mul c) i v]
      exact le_add_of_nonneg_of_le k (e.trans m')
  · rcases left with (rfl|e|e)|e
    · exact near (.inr (.inl (h.hit t)))
    · exact near (.inr (.inr (.inl (across a a e (h.hit t)))))
    · have p := across (a.mul a) a e (h.hit t)
      rw [mul_assoc] at p
      exact near (.inr (.inr (.inr p)))
    · rw [eq, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
      linarith only [k, b i j, c.mul b i j, c.mul (c.mul b) i j,
        across (begin_good a b) a e (h.hit t)]
  · have c' {i j : V} (e : Step (G ⊔ H) i j) : i = j ∨ 1 ≤ (A+edge H) i j := by
      rcases e with rfl|e
      · exact .inl rfl
      right
      rcases (SimpleGraph.sup_adj _ _ _ _).mp e with e|e
      · exact (h.hit e).trans (le_add_of_nonneg_right (b i j))
      · exact (edge_hit e).trans (le_add_of_nonneg_left (a i j))
    have l := c' f
    have r := c' g
    have E := edge_hit t
    rw [eq, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
    have p := (begin_good a b).mul a i j
    have q := c.mul b i j
    have z := c.mul (c.mul b) i j
    have y := b i j
    rcases l with rfl|l <;> rcases r with rfl|r
    · linarith only [p,q,z,k,E]
    · linarith only [p,z,y,k,across c b r E]
    · linarith only [p,z,y,k,across c b l E]
    · linarith only [p,q,y,k,across c (c.mul b) l (across c b r E)]


lemma Model.master (h : Model G A d) (hr : Three (G ⊔ H)) (x : V → ℝ) (hx : 0 ≤ x) :
    total x ^ 2 + x ⬝ᵥ ball A d *ᵥ (1-x) ≤
      volume d * total x + x ⬝ᵥ mixed A (edge H) *ᵥ x := by
  have u : total x • (1 : V → ℝ) ≤ (ball A d + mixed A (edge H)) *ᵥ x := by
    intro i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact sum_le_sum fun j _ => le_mul_of_one_le_left (hx j) (h.cover_all hr i j)
  have k := dotLE hx u
  rw [add_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, dotOnes] at k
  rw [mulVec_sub, h.toFlat.row_ball, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotOnes]
  linarith

lemma Model.last (h : Model G A d) (hr : Three (G ⊔ H)) (i j : V)
    (hi : H.degree j = 0) (hp : ¬Near A i j) :
    ∃ v, 1 ≤ beginH A (edge H) i v ∧ 1 ≤ A v j := by
  obtain ⟨u,v,f,g,t⟩ := hr i j
  rcases t with rfl|t
  · rcases g with rfl|g
    · rcases f with rfl|f
      · exact (hp (.inl rfl)).elim
      · rcases (SimpleGraph.sup_adj _ _ _ _).mp f with f|f
        · exact (hp (.inr (.inl (h.hit f)))).elim
        · have := f.degree_pos_right; omega
    · rcases (SimpleGraph.sup_adj _ _ _ _).mp g with g|g
      · rcases h.split_path f (Or.inl rfl : Step (G ⊔ H) u u) with (rfl|e|e)|e
        · exact (hp (.inr (.inl (h.hit g)))).elim
        · exact (hp (.inr (.inr (.inl (across h.pos h.pos e (h.hit g)))))).elim
        · have p := across (h.pos.mul h.pos) h.pos e (h.hit g)
          rw [mul_assoc] at p
          exact (hp (.inr (.inr (.inr p)))).elim
        · exact ⟨u,e,h.hit g⟩
      · have := g.degree_pos_right; omega
  rcases (SimpleGraph.sup_adj _ _ _ _).mp t with t|t
  · rcases h.split_path f g with (rfl|e|e)|e
    · exact (hp (.inr (.inl (h.hit t)))).elim
    · exact (hp (.inr (.inr (.inl (across h.pos h.pos e (h.hit t)))))).elim
    · have p := across (h.pos.mul h.pos) h.pos e (h.hit t)
      rw [mul_assoc] at p
      exact (hp (.inr (.inr (.inr p)))).elim
    · exact ⟨v,e,h.hit t⟩
  · have := t.degree_pos_right; omega


def residual (H : SimpleGraph V) (A : Kernel V) (x : V → ℝ) (j : V) :=
  if H.degree j = 0 then max (1 - (A *ᵥ (1-x)) j) 0 else 0

lemma residual_pos (H : SimpleGraph V) (A : Kernel V) (x : V → ℝ) :
    0 ≤ residual H A x := by
  intro i; simp only [residual,Pi.zero_apply]; split <;> simp

lemma Model.deficit (h : Model G A d) (hr : Three (G ⊔ H))
    (x : V → ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    ((Fintype.card V : ℝ) - volume d) * total (residual H A x) ≤
    d * total (beginH A (edge H) *ᵥ x) := by
  let z := residual H A x
  let R := beginH A (edge H)
  have rb := begin_good h.pos (edge_good H)
  have hz : 0 ≤ z := residual_pos _ _ _
  have a : total z • (1 : V → ℝ) ≤ ball A d *ᵥ z + R *ᵥ (x * (A *ᵥ 1)) := by
    intro i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.add_apply,
      mulVec, dotProduct, Pi.mul_apply, mul_sum, total]
    rw [sum_comm (f := fun j k => R i j * (x j * A j k)), ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have b := mul_nonneg (h.cover i j).1 (hz j)
    have c (k : V) (_ : k ∈ univ) : 0 ≤ R i k * (x k * A k j) :=
      mul_nonneg (rb i k) (mul_nonneg (hx k) (h.pos k j))
    by_cases p : Near A i j
    · exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (hz j) ((h.cover i j).2 p))
        (sum_nonneg c)
    by_cases e : H.degree j = 0
    · obtain ⟨v,u,t⟩ := h.last hr i j e p
      refine le_add_of_nonneg_of_le b (le_trans ?_ (single_le_sum c (mem_univ v)))
      refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (hx v) (h.pos v j)) u)
      refine le_trans ?_ (le_mul_of_one_le_right (hx v) t)
      have q : A j v = A v j := congrArg (fun L : Kernel V => L v j) h.sym
      have ny : 0 ≤ 1-x := fun i => sub_nonneg.mpr (hy i)
      have g := atVec h.pos ny j v
      rw [q] at g
      simp only [z,residual,ite_eq_left e, max_le_iff]
      have l := (le_mul_of_one_le_left (ny v) t).trans g
      simp only [Pi.sub_apply, Pi.one_apply] at l
      exact ⟨by linarith, hx v⟩
    · have t : z j = 0 := by simp [z,residual,e]
      rw [t]; exact add_nonneg (by simp) (sum_nonneg c)
  have b := sum_le_sum (s := univ) (fun i _ => a i)
  change total (total z • (1 : V → ℝ)) ≤ total _ at b
  rw [total_mul, total_add, h.toFlat.ball_total, h.row, show
      x * (d • (1 : V → ℝ)) = d • x from by ext; simp [mul_comm],
      mulVec_smul, total_mul, show total (1 : V → ℝ) = Fintype.card V from by simp [total]] at b
  unfold z R at b
  linarith

end DiameterThree
