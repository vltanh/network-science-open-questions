module

public import DimerLimit.Slice
public import DimerLimit.Test

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}
variable {I : Type*} {c : Finset V → I} {x : Finset V → ℝ}

def OrbitClasses (G : Edges V) (c : Finset V → I) :=
  ∀ e ∈ G, ∀ f ∈ G, c e = c f →
    ∃ π : V ↪ V, (∀ d ∈ G, d.map π ∈ G) ∧ (∀ d ∈ G, c (d.map π) = c d) ∧ e.map π = f

def ConstantOn (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ) :=
  ∀ e ∈ G, ∀ f ∈ G, c e = c f → x e = x f

def majorized (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ) :=
  ∀ p : Price I, ∃ M ∈ ensemble G,
    (∑ e ∈ G, price p (c e) * x e) ≤ ∑ e ∈ M, price p (c e)

theorem majorized.test (h : majorized G c x) (o : OrbitClasses G c)
    (a : ConstantOn G c x) : Tests G x := by
  classical
  intro w lim inv
  have constant : ∀ e ∈ G, ∀ f ∈ G, c e = c f → w e = w f := by
    intro e he f hf k
    obtain ⟨π,g,t,rfl⟩ := o e he f hf k
    have r : Preserves G x π :=
      ⟨g,fun d hd => a _ (g d hd) _ hd (t _ hd)⟩
    exact (inv π r _ he).symm
  have byclass (i : I) : ∃ y : Fin 4, ∀ e ∈ G, c e = i → (↑y.val : ℝ) - 1 = w e := by
    by_cases b : ∃ e ∈ G, c e = i
    · obtain ⟨e,he,rfl⟩ := b
      have le := lim e he
      refine ⟨⟨w e + 1,by omega⟩,?_⟩
      intro f hf k
      rw [constant f hf e he k]
      simp
    · exact ⟨0,fun e he k => (b ⟨e,he,k⟩).elim⟩
  let p (i) := (byclass i).choose
  have eq : ∀ e ∈ G, price p (c e) = w e := fun e he => (byclass (c e)).choose_spec e he rfl
  obtain ⟨M,hm,s⟩ := h p
  refine ⟨M,hm,?_⟩
  calc
    _ = ∑ e ∈ G, price p (c e) * x e :=
      sum_congr rfl fun e he => by rw [eq e he]
    _ ≤ _ := s
    _ = _ := sum_congr rfl fun e he => eq _ ((mem_ensemble.mp hm).1 he)

variable [DecidableEq I]

def fiber (G : Edges V) (c : Finset V → I) (i : I) :=
  G.filter fun e => c e = i

noncomputable def amount (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ) (i : I) :=
  ∑ e ∈ fiber G c i, x e

noncomputable def spread (G : Edges V) (c : Finset V → I) (y : I → ℝ) (e : Finset V) :=
  y (c e) / #(fiber G c (c e))

theorem spread_constant (G : Edges V) (c : Finset V → I) (y : I → ℝ) :
    ConstantOn G c (spread G c y) := by
  intro e _ f _ eq
  simp only [spread,eq]

theorem recover (h : ConstantOn G c x) (he : e ∈ G) :
    spread G c (amount G c x) e = x e := by
  let F := fiber G c (c e)
  have pos : 0 < (#F : ℝ) := by
    exact_mod_cast (show 0 < #F from card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩)
  have eq : (∑ f ∈ F, x f) = ∑ _ ∈ F, x e :=
    sum_congr rfl fun f hf => h f (mem_filter.mp hf).1 e he (mem_filter.mp hf).2
  change (∑ f ∈ F, x f) / (#F : ℝ) = x e
  rw [eq,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ pos.ne']

variable [Fintype I]

theorem amount_sum (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ) :
    ∑ i, amount G c x i = ∑ e ∈ G, x e := sum_fiberwise G c x

theorem amount_score (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ)
    (p : Price I) : dot p (amount G c x) = ∑ e ∈ G, price p (c e) * x e := by
  rw [← sum_fiberwise G c (fun e => price p (c e) * x e)]
  apply sum_congr rfl
  intro i hi
  rw [amount,mul_sum]
  apply sum_congr rfl
  intro e he
  rw [(mem_filter.mp he).2]

end DimerLimit
