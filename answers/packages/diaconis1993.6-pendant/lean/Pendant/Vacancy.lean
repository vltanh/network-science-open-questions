module

public import Pendant.MoveSums

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [DecidableEq V]

private lemma concatenate (t S X a b : ℝ) (ht : 0 < t) (h₁ : a^2 ≤ X) (h₂ : b^2 ≤ t*S) :
    (a+b)^2 ≤ (t+1)*(X+S) := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [sq_nonneg (t*a-b),mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ t*(t+1)),mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ t+1)]

private lemma path_bound {G : SimpleGraph V} (F J : V → ℝ) (hJ : ∀ x, 0 ≤ J x)
    (h : ∀ x y, G.Adj x y → (F x - F y)^2 ≤ J x)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (F u - F v)^2 ≤ (p.length+1 : ℝ) * ∑ x ∈ p.support.toFinset, J x := by
  induction p with
  | nil => simpa using hJ _
  | @cons u x v hx p ih =>
    rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_cons,List.nodup_cons] at hp
    have hi := ih (p.isPath_def.mpr hp.2)
    rw [SimpleGraph.Walk.support_cons,List.toFinset_cons,sum_insert (by simpa using hp.1),
      SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    have hz := concatenate (p.length+1) _ _ _ _ (by positivity) (h u x hx) hi
    rwa [sub_add_sub_cancel] at hz

private lemma walk_bound [Fintype V] {G : SimpleGraph V} (F J : V → ℝ) (hJ : ∀ x, 0 ≤ J x)
    (h : ∀ x y, G.Adj x y → (F x - F y)^2 ≤ J x)
    {u v : V} (hr : G.Reachable u v) :
    (F u - F v)^2 ≤ (Fintype.card V : ℝ) * ∑ x, J x := by
  obtain ⟨p,hp⟩ := hr.exists_isPath
  apply (path_bound F J hJ h p hp).trans
  exact mul_le_mul (by exact_mod_cast hp.length_lt) (sum_le_univ_sum_of_nonneg hJ)
    (sum_nonneg fun _ _ => hJ _) (by positivity)

def boundary (G : SimpleGraph V) (B : Finset V) (u : B) : Set V :=
  {x | x ∉ B ∧ ∃ v : B, (G.induce (B : Set V)).Reachable u v ∧ G.Adj v x}

def outsideValue (f : Finset V → ℝ) (B : Finset V) (S : Set V) :=
  if h : S.Nonempty then f (insert (Classical.choose h) B) else 0

def extendSite (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V) (u : V) :=
  if h : u ∈ B then outsideValue f B (boundary G B ⟨u,h⟩) else f (insert u B)

lemma extendSite_free (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V) (u : V) (hu : u ∉ B) :
    extendSite G f B u = f (insert u B) := by simp [extendSite,hu]

lemma extendSite_equal (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (h : G.Adj u v) :
    extendSite G f B u = extendSite G f B v := by
  have huv : (G.induce (B : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ :=
    SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr h)
  have he : boundary G B ⟨u,hu⟩ = boundary G B ⟨v,hv⟩ := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,ha⟩
      exact ⟨hx,y,huv.symm.trans hy,ha⟩
    · rintro ⟨hx,y,hy,ha⟩
      exact ⟨hx,y,huv.trans hy,ha⟩
  simp only [extendSite,hu,hv,↓reduceDIte,he]

lemma extendSite_value (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    {u x : V} (hu : u ∈ B) (hx : x ∉ B) (h : G.Adj u x) :
    ∃ (y : V) (v : B), y ∉ B ∧ (G.induce (B : Set V)).Reachable ⟨u,hu⟩ v ∧
      G.Adj v y ∧ extendSite G f B u = f (insert y B) := by
  have hs : (boundary G B ⟨u,hu⟩).Nonempty :=
    ⟨x,hx,⟨u,hu⟩,SimpleGraph.Reachable.rfl,h⟩
  obtain ⟨hy,v,hr,hv⟩ := Classical.choose_spec hs
  refine ⟨Classical.choose hs,v,hy,hr,hv,?_⟩
  simp only [extendSite,hu,↓reduceDIte,outsideValue,hs]

private lemma shift_set (B : Finset V) (x y v : V) (hx : x ∉ B) (hv : v ∈ B) :
    insert y ((insert x B).erase v) = insert x (insert y (B.erase v)) := by
  rw [erase_insert_of_ne (show x ≠ v from fun e => hx (e ▸ hv)),insert_comm y x]

lemma vacancy_bound (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    (x : V) {y : V} (hy : y ∉ B) (u v : B)
    (hr : (G.induce (B : Set V)).Reachable u v) :
    let A := insert x B
    let F := fun z : V => f (insert y (A.erase z))
    (F u - F v)^2 ≤ (B.card:ℝ) * ∑ z ∈ A, incoming G f (insert y (A.erase z)) z := by
  let A := insert x B
  let F := fun z : V => f (insert y (A.erase z))
  let J := fun z : V => incoming G f (insert y (A.erase z)) z
  have hJ (z : V) : 0 ≤ J z := incoming_nonneg ..
  have h (z w : B) (he : (G.induce (B : Set V)).Adj z w) : (F z - F w)^2 ≤ J z := by
    have hw : (w:V) ∈ A := mem_insert_of_mem w.property
    have hz : (z:V) ∈ A := mem_insert_of_mem z.property
    have he' : G.Adj (z:V) w := SimpleGraph.induce_adj.mp he
    have hne : y ≠ (w:V) := fun e => hy (e ▸ w.property)
    have hz' : (w:V) ∈ insert y (A.erase z) :=
      mem_insert_of_mem (mem_erase.mpr ⟨he'.ne.symm,hw⟩)
    have heq : insert (z:V) ((insert y (A.erase (z:V))).erase (w:V)) =
        insert y (A.erase (w:V)) := by
      rw [erase_insert_of_ne hne,erase_right_comm,insert_comm (z:V) y,
        insert_erase (mem_erase.mpr ⟨he'.ne,hz⟩)]
    have hb := incoming_ge G f _ hz' he'.symm
    rwa [heq] at hb
  have hi := walk_bound (fun z : B => F z) (fun z : B => J z) (fun z => hJ z) h hr
  rw [Fintype.card_coe, show (∑ z : B, J z) = ∑ z ∈ B, J z from sum_attach B J] at hi
  apply hi.trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_insert x B) (fun z _ _ => hJ z)) (by positivity)

private lemma three_terms (a b c d : ℝ) :
    (a-d)^2 ≤ 3*((a-b)^2+(d-c)^2+(c-b)^2) := by
  linarith only [sq_nonneg ((a-b)-(b-c)),sq_nonneg ((b-c)-(c-d)),sq_nonneg ((a-b)-(c-d))]

lemma boundary_pair (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    {x y : V} (hx : x ∉ B) (hy : y ∉ B) (u v : B)
    (hr : (G.induce (B : Set V)).Reachable u v) (hu : G.Adj u x) (hv : G.Adj v y) :
    (f (insert x B) - f (insert y B))^2 ≤ 3 * pairCost G f B x y := by
  let A := insert x B
  let F := fun z : V => f (insert y (A.erase z))
  have h₁ := incoming_ge G f (insert x B) (mem_insert_of_mem v.property) hv
  have h₂ := incoming_ge G f (insert y B) (mem_insert_of_mem u.property) hu
  rw [shift_set B y x u hy u.property, insert_comm y x,
    ← shift_set B x y u hx u.property] at h₂
  apply (three_terms _ (F v) (F u) _).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h₁ h₂) (vacancy_bound G f B x hy u v hr)) (by norm_num)

lemma boundary_charge [Fintype V] (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    {u x : V} (hu : u ∈ B) (hx : x ∉ B) :
    (if G.Adj u x then (extendSite G f B u - extendSite G f B x)^2 else 0) ≤
      3 * ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y := by
  have hp : 0 ≤ 3 * ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => pairCost_nonneg ..)
  by_cases h : G.Adj u x
  · obtain ⟨y,v,hy,hr,hv,he⟩ := extendSite_value G f B hu hx h
    rw [ite_eq_left h,extendSite_free G f B x hx,he]
    by_cases hxy : y = x
    · simpa only [hxy,sub_self,zero_pow (by norm_num : 2 ≠ 0)] using hp
    · have hym : y ∈ (insert x B)ᶜ := by simp [hxy,hy]
      rw [show (f (insert y B) - f (insert x B))^2 =
        (f (insert x B) - f (insert y B))^2 from by ring]
      exact (boundary_pair G f B hx hy ⟨u,hu⟩ v hr h hv).trans
        (mul_le_mul_of_nonneg_left (single_le_sum
          (f := pairCost G f B x) (fun _ _ => pairCost_nonneg ..) hym) (by norm_num))
  · simpa [h] using hp

end Pendant
