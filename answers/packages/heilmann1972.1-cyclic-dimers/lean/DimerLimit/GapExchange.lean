module

public import DimerLimit.GapDelete

@[expose] public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v w x y z : V} {e : Finset V} {a R : ℝ}

def safe (S : Finset V) (u : V) (p : Edges V × Edges V) :=
  Closed (p.1 ∪ p.2) (zone S u (p.1 ∪ p.2))

def cut (e : Finset V) (p : Edges V × Edges V) := (p.1.erase e,p.2)

def cuts (S : Finset V) (u : V) (e : Finset V) (p : Edges V × Edges V) :=
  e ∈ p.1 ∧ safe S u (cut e p)

theorem erase_pair_inj {p q : Edges V × Edges V}
    (ep : e ∈ p.1) (eq : e ∈ q.1) (same : cut e p = cut e q) : p = q := by
  apply Prod.ext
  · exact erase_inj ep eq (congrArg Prod.fst same)
  · have b := congrArg Prod.snd same
    exact b

theorem drop_price (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (ys : y ∈ S.erase u) (he : e ∈ crossing G S y)
    {A : Finset (Edges V × Edges V)}
    (hit : ∀ p ∈ A, p.1 ∈ ensemble G ∧ p.2 ∈ ensemble G ∧ free p.2 u ∧ cuts S u e p) :
    ∑ p ∈ A, pair G b p ≤ b e * joint G b u y := by
  obtain ⟨eg,ey,_⟩ := mem_crossing.mp he
  unfold joint
  rw [← left_mass hb,mul_sum]
  apply push_sum (fun p => turn S u (cut e p))
  · intro p hp
    obtain ⟨m,n,f,c,d⟩ := hit p hp
    have a := free_erase (mem_ensemble.mp m).2 c ey
    obtain ⟨r,t,h,w⟩ := turn_good g (erase_good m e) n d f
    exact mem_product.mpr ⟨mem_event.mpr ⟨mem_ensemble.mp r,h,(w y ys).1 a⟩,t⟩
  · intro p hp q hq eq
    exact erase_pair_inj (hit p hp).2.2.2.1 (hit q hq).2.2.2.1 ((turn_inv S u).injective eq)
  · intro p hp
    rw [turn_weight,pair,pair,wt_erase (hit p hp).2.2.2.1]
    simp [cut,mul_assoc]
  · intro p hp
    obtain ⟨m,n⟩ := mem_product.mp hp
    exact mul_nonneg (hb e eg) (pair_nonneg hb (from_event m) n)

theorem zero_price (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (zs : z ∈ S.erase u) {A : Finset (Edges V × Edges V)}
    (hit : ∀ p ∈ A, p.1 ∈ ensemble G ∧ p.2 ∈ ensemble G ∧ free p.2 u ∧
      free (inside p.1 S) z ∧ safe S u p) :
    ∑ p ∈ A, pair G b p ≤ prob G b (fun M => free M u ∧ free (inside M S) z) := by
  rw [← left_mass hb]
  apply push_sum (turn S u)
  · intro p hp
    obtain ⟨m,n,f,zf,d⟩ := hit p hp
    obtain ⟨r,t,h,w⟩ := turn_good g m n d f
    exact mem_product.mpr ⟨mem_event.mpr ⟨mem_ensemble.mp r,h,(w z zs).2 zf⟩,t⟩
  · exact (turn_inv S u).injective.injOn
  · exact fun p _ => (turn_weight S u p G b).ge
  · intro p hp
    obtain ⟨m,n⟩ := mem_product.mp hp
    exact pair_nonneg hb (from_event m) n

noncomputable def inputs (G : Edges V) (S : Finset V) (u z : V) :=
  event G (fun M => free (inside M S) u ∧ free (inside M S) z) ×ˢ event G (isolated S u)

theorem unpack {p : Edges V × Edges V} (hp : p ∈ inputs G S u z) :
    p.1 ∈ ensemble G ∧ p.2 ∈ ensemble G ∧ free (inside p.1 S) u ∧
    free (inside p.1 S) z ∧ isolated S u p.2 := by
  obtain ⟨m,n⟩ := mem_product.mp hp
  exact ⟨from_event m,from_event n,(mem_event.mp m).2.1,(mem_event.mp m).2.2,(mem_event.mp n).2⟩

def mark (G : Edges V) (S : Finset V) (u y : V) (p : Edges V × Edges V) :=
  ∃ e ∈ crossing G S y, cuts S u e p

theorem marked_price (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (pa : 0 ≤ a)
    (ys : y ∈ S.erase u) (out : ∑ e ∈ crossing G S y, b e ≤ R)
    (tiny : joint G b u y ≤ a) (z : V) [DecidablePred (mark G S u y)] :
    ∑ p ∈ inputs G S u z with mark G S u y p, pair G b p ≤ R * a := by
  classical
  let A := (inputs G S u z).filter (mark G S u y)
  have pos (p) (hp : p ∈ A) : 0 ≤ pair G b p :=
    pair_nonneg hb (unpack (mem_filter.mp hp).1).1 (unpack (mem_filter.mp hp).1).2.1
  have price (e) (he : e ∈ crossing G S y) :
      ∑ p ∈ A with cuts S u e p, pair G b p ≤ b e * a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left tiny (hb e (mem_crossing.mp he).1))
    apply drop_price g hb ys he
    intro p hp
    obtain ⟨h,c⟩ := mem_filter.mp hp
    obtain ⟨m,n,_,_,iso⟩ := unpack (mem_filter.mp h).1
    exact ⟨m,n,iso.1,c⟩
  apply le_trans (finite_budget (I := crossing G S y) (Q := cuts S u) pos
    (fun p hp => (mem_filter.mp hp).2))
  apply le_trans (sum_le_sum price)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right out pa

theorem stopped_exchange (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (pa : 0 ≤ a) (us : u ∈ S)
    (zs : z ∈ S.erase u) (out : ∀ y ∈ S, ∑ e ∈ crossing G S y, b e ≤ R)
    (tiny : ∀ y ∈ S.erase u, joint G b u y ≤ a) :
    prob G b (fun M => free (inside M S) u ∧ free (inside M S) z) *
      prob G b (isolated S u) ≤ (1 + (#S : ℝ) * R) * a := by
  classical
  let A := inputs G S u z
  have pos (p) (hp : p ∈ A) : 0 ≤ pair G b p := pair_nonneg hb (unpack hp).1 (unpack hp).2.1
  have cover (p) (hp : p ∈ A) : safe S u p ∨ ∃ y ∈ S.erase u, mark G S u y p := by
    obtain ⟨m,n,f,_,iso⟩ := unpack hp
    exact stop_or_erase g m n f iso
  have none : ∑ p ∈ A with safe S u p, pair G b p ≤ (1+R) * a := by
    apply le_trans _ (one_delete hb pa (out z (mem_erase.mp zs).2) (tiny z zs))
    apply zero_price g hb zs
    intro p hp
    obtain ⟨h,c⟩ := mem_filter.mp hp
    obtain ⟨m,n,_,fz,iso⟩ := unpack h
    exact ⟨m,n,iso.1,fz,c⟩
  have some (y) (hy : y ∈ S.erase u) :=
    marked_price g hb pa hy (out y (mem_erase.mp hy).2) (tiny y hy) z
  rw [← rect]
  apply le_trans (split_budget (P := safe S u) (Q := mark G S u) pos cover)
  apply le_trans (add_le_add none (sum_le_sum some))
  rw [sum_const,nsmul_eq_mul]
  have card : (#(S.erase u) : ℝ) + 1 = #S := by exact_mod_cast card_erase_add_one us
  rw [← card]
  exact le_of_eq (by ring)

end DimerLimit.Gap
