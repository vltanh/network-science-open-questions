module

public import BipartiteWalk.Mass

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} [LinearOrder V] {c : V → Bool} {s : Finset V}
  {p : V → V} {x y z a b u v : V} [Fintype V]

omit [LinearOrder V] [Fintype V] in
lemma root_mark (hp : Forest c {x} p) :
    Mark c {x} p x a b ↔ c a = c x ∧ c b = !c x := by
  have h (v : V) : owner {x} p v = x := mem_singleton.mp (owner_mem hp v)
  simp only [Mark,h]
  grind

omit [LinearOrder V] in
lemma full (c : V → Bool) : Forest c univ id := by
  exact ⟨fun _ _ ↦ rfl,fun v h ↦ False.elim (h (mem_univ v)),
    fun v ↦ ⟨v,.stop (mem_univ _)⟩⟩

/-- Free initial marks and the single free terminal letter. `thm:endpoints` -/
theorem endpoints {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool} (r : V) :
    decorated c {r} r = trees c r ×ˢ (side c (c r) ×ˢ side c (!c r)) ∧
    decorated c univ r = {id} ×ˢ ({r} ×ˢ side c (!c r)) := by
  constructor
  · ext ⟨p,a,b⟩
    simp only [mem_decorated,mem_product,trees,side,inside,mem_filter,mem_univ,true_and]
    exact and_congr_right fun h ↦ root_mark h
  · ext ⟨p,a,b⟩
    simp only [mem_decorated,mem_product,mem_singleton,side,inside,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hp,hm⟩
      have he := owner_old hp (mem_univ b)
      have h := owner_old hp (mem_univ a)
      rw [mark_test,he,h] at hm
      exact ⟨funext (fun v ↦ hp.1 v (mem_univ v)),by grind,hm.2.1⟩
    · rintro ⟨rfl,rfl,h⟩
      have hf := full (V := V) c
      refine ⟨hf,?_⟩
      rw [mark_test,owner_old hf (mem_univ b),owner_old hf (mem_univ a)]
      grind

omit [LinearOrder V] in
lemma outside (hs : s ≠ univ) : ∃ y, y ∉ s := by
  by_contra! h
  exact hs (eq_univ_of_forall h)

lemma draw_pos (hc : ∀ b, (side c b).Nonempty) (_hx : x ∈ s) (hs : s ≠ univ) :
    0 < #(draw c s x) := by
  obtain ⟨y,hy⟩ := outside hs
  by_cases h : c y = c x
  · obtain ⟨b,hb⟩ := hc (!c x)
    exact card_pos.mpr ⟨(y,b),mem_draw.mpr ⟨h,(mem_filter.mp hb).2,.inl hy⟩⟩
  · exact card_pos.mpr ⟨(x,y),mem_draw.mpr ⟨rfl,by cases e : c x <;> grind,.inr hy⟩⟩

lemma output_card (c : V → Bool) (s : Finset V) (x : V) :
    #(outputs c s x) = ∑ e ∈ moves c s x, #(targets c s x e) := by
  rw [outputs,card_biUnion]
  · exact sum_congr rfl (fun _ _ ↦ card_image_of_injective _ (by intro a b h; simpa using h))
  · intro a _ b _ h
    exact disjoint_left.mpr fun i hi hi' ↦ by
      obtain ⟨_,_,rfl⟩ := mem_image.mp hi
      obtain ⟨_,_,e⟩ := mem_image.mp hi'
      exact h (congrArg Prod.fst e.symm)

lemma prod_step (c : V → Bool) (hy : y ∉ s) :
    degree c y * ∏ v ∈ (insert y s)ᶜ, degree c v = ∏ v ∈ sᶜ, degree c v := by
  have h : (insert y s)ᶜ = sᶜ.erase y := by ext; simp
  rw [h,mul_prod_erase _ _ (mem_compl.mpr hy)]

lemma move_unseen {e : Step V} (he : e ∈ moves c s x) : e.2.2 ∉ s :=
  (mem_moves.mp he).2.1

lemma count_aux {s : Finset V} {x : V} (hc : ∀ b, (side c b).Nonempty)
    (hx : x ∈ s) (k : ℕ) (hk : #sᶜ ≤ k) :
    #(decorated c s x) = degree c x * ∏ y ∈ sᶜ, degree c y := by
  by_cases h : s = univ
  · subst s
    rw [(endpoints (c := c) x).2]
    simp [degree]
  cases k with
  | zero =>
    have hne := outside h
    obtain ⟨v,hv⟩ := hne
    have := card_pos.mpr (show sᶜ.Nonempty from ⟨v,mem_compl.mpr hv⟩)
    omega
  | succ k =>
    apply Nat.mul_right_cancel (draw_pos hc hx h)
    have hcard := card_filter_advance (c := c) hx (fun _ ↦ True)
    simp only [filter_true,inputs,card_product,output_card] at hcard
    rw [hcard]
    have hmass := (mass (c := c) hx).2.2.2.2
    rw [← draw_count] at hmass
    calc
      _ = ∑ e ∈ moves c s x, (∏ y ∈ sᶜ, degree c y) * #(spare c s x e.1) := by
        refine sum_congr rfl fun e he ↦ ?_
        have hy := move_unseen he
        rw [targets,card_product,count_aux (x := e.2.2) hc (mem_insert_self ..) k,prod_step c hy]
        have hl : (insert e.2.2 s)ᶜ = sᶜ.erase e.2.2 := by ext; simp
        rw [hl,card_erase_of_mem (mem_compl.mpr hy)]
        omega
      _ = _ := by rw [← mul_sum,hmass]; ring
termination_by k

/-- Number of marked residual forests at every covered prefix. `thm:completion` -/
theorem completion {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hc : ∀ b, (side c b).Nonempty)
    (hx : x ∈ s) :
    #(decorated c s x) = degree c x * ∏ y ∈ sᶜ, degree c y := by
  exact count_aux hc hx _ le_rfl

/-- Uniform conditional continuation and the exact numerator of one labelled event. `thm:kernel` -/
theorem exactKernel {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hc : ∀ b, (side c b).Nonempty)
    (hx : x ∈ s) {e : Step V} (he : e ∈ moves c s x) :
    let W := ∏ y ∈ sᶜ, degree c y
    0 < W ∧ 0 < #(draw c s x) ∧ #(inputs c s x) = W * degree c x * #(draw c s x) ∧
    #(decorated c (insert e.2.2 s) e.2.2) = W ∧
    #((inputs c s x).filter fun t ↦ (advance c s x t).1 = e) = W * #(spare c s x e.1) := by
  dsimp only
  have hy := move_unseen he
  have hs : s ≠ univ := by intro h; exact hy (h.symm ▸ mem_univ _)
  have hn : #(decorated c (insert e.2.2 s) e.2.2) = ∏ y ∈ sᶜ, degree c y := by
    rw [completion hc (mem_insert_self ..),prod_step _ hy]
  refine ⟨Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun a _ ↦
    (card_pos.mpr (hc (!c a))).ne'),draw_pos hc hx hs,?_,hn,?_⟩
  · rw [inputs,card_product,completion hc hx,mul_comm (degree c x)]
  · rw [card_filter_advance (c := c) hx (fun o ↦ o.1 = e)]
    have eq : (outputs c s x).filter (fun o ↦ o.1 = e) =
        (targets c s x e).image (fun t ↦ (e,t)) := by
      ext ⟨u,f,w⟩
      simp only [mem_filter,mem_outputs,targets,mem_product,mem_image,Prod.mk.injEq]
      grind
    rw [eq,card_image_of_injective _ (by intro a b h; simpa using h),targets,card_product,hn]

/-- First-step equations for the alternating walk. `thm:walk` -/
theorem firstStep (m n i j a b d : ℚ) (hn : 0 < n) (h : i*j < m*n) :
    let D := m*n - i*j
    (n*a = n-j ∧ m*n*b = i*j*(a+b) ∧ m*n*d = j*(m-i) + i*j*d) ↔
    (a = (n-j)*D/(n*D) ∧ b = i*j*(n-j)/(n*D) ∧ d = j*n*(m-i)/(n*D) ∧ a+b+d = 1) := by
  have hz : 0 < m*n - i*j := sub_pos.mpr h
  dsimp only
  constructor
  · rintro ⟨ha,hb,hd⟩
    have ea : a = (n-j)*(m*n-i*j)/(n*(m*n-i*j)) := by
      rw [eq_div_iff (mul_pos hn hz).ne',← ha]
      ring
    have eb : b = i*j*(n-j)/(n*(m*n-i*j)) := by
      rw [eq_div_iff (mul_pos hn hz).ne',← ha]
      linarith only [congrArg (· * n) hb]
    have ed : d = j*n*(m-i)/(n*(m*n-i*j)) := by
      rw [eq_div_iff (mul_pos hn hz).ne']
      linarith only [congrArg (· * n) hd]
    refine ⟨ea,eb,ed,?_⟩
    rw [ea,eb,ed,← add_div,← add_div,div_eq_iff (mul_pos hn hz).ne']
    ring
  · rintro ⟨rfl,rfl,rfl,_⟩
    refine ⟨?_,?_,?_⟩
    all_goals
      apply mul_right_cancel₀ (mul_pos hn hz).ne'
      simp only [add_mul,mul_assoc,div_mul_cancel₀ _ (mul_pos hn hz).ne']
      ring

end BipartiteWalk
