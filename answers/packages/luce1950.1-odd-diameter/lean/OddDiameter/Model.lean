module

public import OddDiameter.AllArms

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Triangle

variable {s i j n : ℕ}
  {V : Type*} {G : V → Finset V} {x y : V}

lemma trace_run (hr : Run G x y s) :
    ∃ p : ℕ → V, p 0 = x ∧ p s = y ∧ ∀ i < s, G (p i) = {p (i+1)} := by
  induction hr with
  | stop v => exact ⟨fun _ => v, rfl, rfl, fun i hi => False.elim (by omega)⟩
  | @step v u z s hv _ ih =>
    obtain ⟨p, h₀, he, hp⟩ := ih
    let q : ℕ → V := fun n => match n with
      | 0 => v
      | j+1 => p j
    refine ⟨q, rfl, he, fun i hi => ?_⟩
    cases i with
    | zero => change G v = {p 0}; rw [h₀, hv]
    | succ i => exact hp i (by omega)

structure Model (G : V → Finset V) (s : ℕ) where
  hs : 1 ≤ s
  label : Fin 3 → V
  inj : Function.Injective label
  degree : ∀ i, (G (label i)).card = 2
  path : Edge → ℕ → V
  first : ∀ e, path e 0 ∈ G (label e.val.1)
  run : ∀ e, Run G (path e 0) (label e.val.2) s
  last : ∀ e, path e s = label e.val.2
  step : ∀ e i, i < s → G (path e i) = {path e (i+1)}

namespace Model

variable (M : Model G s)

def vertex : Vertex s → V :=
  Sum.elim M.label (fun p => M.path p.1 p.2.val)

lemma apply_point (e : Edge) (hi : i ≤ s) : M.vertex (point s e i) = M.path e i := by
  by_cases he : i = s
  · subst i; rw [finish, M.last]; rfl
  simp [point, vertex, show i < s by omega]

lemma distinct (a : Fin 3) :
    Set.InjOn (fun e => M.path e 0) (↑(exits a) : Set Edge) := by
  intro e he f hf h
  have h₁ := (mem_exits.mp he).trans (mem_exits.mp hf).symm
  have hr := M.run e
  change M.path e 0 = M.path f 0 at h
  rw [h] at hr
  have h₂ := M.inj (hr.only (M.run f))
  exact Subtype.ext (Prod.ext h₁ h₂)

lemma image_branch (a : Fin 3) :
    (graph s (.inl a)).image M.vertex = G (M.label a) := by
  have hk : (graph s (.inl a)).image M.vertex = (exits a).image (fun e => M.path e 0) := by
    change ((exits a).image fun e => point s e 0).image M.vertex = _
    rw [image_image]
    exact image_congr fun e _ => M.apply_point e (Nat.zero_le _)
  rw [hk]
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨e, he, hev⟩ := mem_image.mp hv
    subst v
    have := M.first e
    rwa [mem_exits.mp he] at this
  · rw [M.degree, card_image_of_injOn (M.distinct a), exits_card]

lemma image_graph (v : Vertex s) : (graph s v).image M.vertex = G (M.vertex v) := by
  rcases v with a|⟨e,u⟩
  · exact M.image_branch a
  change ({point s e (u.val+1)} : Finset _).image M.vertex = G (M.path e u.val)
  rw [image_singleton, M.apply_point _ u.isLt, M.step _ _ u.isLt]

lemma lift_walk {v : Vertex s} (hw : Walk G (M.vertex v) y i) : ∃ u, M.vertex u = y := by
  induction i generalizing v with
  | zero => exact ⟨v, hw.zero⟩
  | succ i ih =>
    obtain ⟨z, hz, hp⟩ := hw.first
    rw [← M.image_graph] at hz
    obtain ⟨u, _, hu⟩ := mem_image.mp hz
    subst z
    exact ih hp

include M in
lemma iso [Fintype V] (h : Ordinary G n) (hm : Fintype.card V = 6*s+3) :
    ∃ f : Vertex s ≃ V, ∀ u v, v ∈ graph s u ↔ f v ∈ G (f u) := by
  have he : Function.Bijective M.vertex := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, (order s).trans hm.symm⟩
    intro v
    obtain ⟨i, _, hw⟩ := h (M.vertex (.inl 0)) v
    exact M.lift_walk hw
  refine ⟨Equiv.ofBijective _ he, ?_⟩
  intro u v
  change v ∈ graph s u ↔ M.vertex v ∈ G (M.vertex u)
  rw [← M.image_graph]
  refine ⟨fun h' => mem_image_of_mem M.vertex h', ?_⟩
  intro hv
  obtain ⟨y, hy, hv⟩ := mem_image.mp hv
  rwa [he.1 hv] at hy

end Model

end OddDiameter.Triangle
