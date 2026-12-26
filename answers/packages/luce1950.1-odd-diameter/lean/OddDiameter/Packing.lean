module

public import OddDiameter.Marked

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {G : V → Finset V} {H : Finset V} {x y z : V} {n k T t : ℕ}

/-- S indexes disjoint runs by the last univalent vertex of each run.
The successor after the last vertex may be shared. -/
def Packing (G : V → Finset V) (k : ℕ) (S : Finset V) : Prop :=
  ∃ f : V → V,
    (∀ y ∈ S, (∃ w, G y = {w}) ∧ Run G (f y) y (k-1)) ∧
    ∀ y ∈ S, ∀ z ∈ S, ∀ i < k, ∀ j < k, ∀ v,
      Walk G (f y) v i → Walk G (f z) v j → y = z ∧ i = j

lemma Run.suffix (h : Run G x y t) (hw : Walk G x z n) (hn : n ≤ t) :
    Run G z y (t-n) := by
  induction n generalizing x t with
  | zero => rw [Nat.sub_zero, ← hw.zero]; exact h
  | succ n ih =>
    cases h with
    | stop => omega
    | step e hr =>
      obtain ⟨u, hu, hz⟩ := hw.first
      rw [e, mem_singleton] at hu
      subst u
      rw [Nat.add_sub_add_right]
      exact ih hr hz (by omega)

lemma Run.only (h : Run G x y t) (h' : Run G x z t) : y = z := by
  have he := h.remainder h'.walk le_rfl
  rw [Nat.sub_self] at he
  exact he.zero

lemma step_shell (hx : x ∈ shell G H 0) (hy : y ∈ shell G H t)
    (hr : Run G x y t) (hw : Walk G x z n) (hn : n ≤ t) :
    z ∈ shell G H n := by
  obtain ⟨u, hu, i, hi, hux⟩ := mem_ball.mp (mem_sdiff.mp hx).1
  refine mem_sdiff.mpr ⟨mem_ball.mpr ⟨u, hu, i+n, by omega, hux.append hw⟩, ?_⟩
  intro hz
  obtain ⟨v, hv, j, hj, hvz⟩ := mem_ball.mp hz
  exact (mem_sdiff.mp hy).2 (mem_ball.mpr ⟨v, hv, j+(t-n), by omega,
    hvz.append (hr.suffix hw hn).walk⟩)

lemma shell_unique (hx : x ∈ shell G H t) (hy : x ∈ shell G H n) : t = n := by
  obtain ⟨u, hu, i, hi, hw⟩ := mem_ball.mp (mem_sdiff.mp hx).1
  obtain ⟨v, hv, j, hj, hz⟩ := mem_ball.mp (mem_sdiff.mp hy).1
  have h₁ : n < i := by
    by_contra! he
    exact (mem_sdiff.mp hy).2 (mem_ball.mpr ⟨u, hu, i, he, hw⟩)
  have h₂ : t < j := by
    by_contra! he
    exact (mem_sdiff.mp hx).2 (mem_ball.mpr ⟨v, hv, j, he, hz⟩)
  omega

lemma tip_packing (h : Within G n) (H : Finset V) (k : ℕ) :
    Packing G k (tips G H (k-1)) := by
  let S := tips G H (k-1)
  have h₁ : ∀ y ∈ S, ¬ Branch G y ∧ ∃ u ∈ shell G H 0, Run G u y (k-1) := by
    intro y hy
    obtain ⟨hv, he⟩ := mem_sdiff.mp hy
    exact ⟨fun hb => he (mem_marked.mpr ⟨hv, .inl hb⟩),
      by_contra fun hn => he (mem_marked.mpr ⟨hv, .inr hn⟩)⟩
  have h₂ : ∀ y, ∃ u, y ∈ S → u ∈ shell G H 0 ∧ Run G u y (k-1) := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨u, hu, hr⟩ := (h₁ y hy).2
      exact ⟨u, fun _ => ⟨hu, hr⟩⟩
    · exact ⟨y, fun h => False.elim (hy h)⟩
  let f := fun y => Classical.choose (h₂ y)
  have hf : ∀ y ∈ S, f y ∈ shell G H 0 ∧ Run G (f y) y (k-1) :=
    fun y => Classical.choose_spec (h₂ y)
  refine ⟨f, fun y hy => ⟨h.singleton (h₁ _ hy).1, (hf _ hy).2⟩, ?_⟩
  intro y hy z hz i hi j hj v hw hw'
  obtain ⟨hfy, hry⟩ := hf y hy
  obtain ⟨hfz, hrz⟩ := hf z hz
  have hsy := step_shell hfy (mem_sdiff.mp hy).1 hry hw (by omega)
  have hsz := step_shell hfz (mem_sdiff.mp hz).1 hrz hw' (by omega)
  have he := shell_unique hsy hsz
  subst j
  exact ⟨(hry.suffix hw (by omega)).only (hrz.suffix hw' (by omega)), rfl⟩

lemma Packing.empty {S : Finset V} (hp : Packing G k S) (hk : 2 ≤ k)
    (hr : ¬ HasRun G k) : S.card = 0 := by
  obtain ⟨f, hf, _⟩ := hp
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨⟨w, hw⟩, he⟩ := hf y hy
  have ht := he.snoc hw
  rw [show k-1+1 = k by omega] at ht
  exact hr ⟨_, _, ht⟩

variable [Fintype V]

lemma packing_size {S : Finset V} (h : Within G n) (hp : Packing G k S) :
    k * S.card ≤ Fintype.card V := by
  obtain ⟨f, hf, ha⟩ := hp
  have hr : ∀ t : ℕ, ∀ y, ∃ v, Walk G (f y) v t := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨_, .stop _⟩
    | succ t ih =>
      intro y
      obtain ⟨u, hu⟩ := ih y
      obtain ⟨v, hv⟩ := card_pos.mp (h.positive u)
      exact ⟨v, hu.snoc hv⟩
  let g := fun p : ℕ × V => Classical.choose (hr p.1 p.2)
  have ht : Set.InjOn g ↑((range k) ×ˢ S) := by
    rintro ⟨i,y⟩ hy ⟨j,z⟩ hz he
    obtain ⟨hi, hy⟩ := mem_product.mp hy
    obtain ⟨hj, hz⟩ := mem_product.mp hz
    have hw : Walk G (f y) (g (i,y)) i := Classical.choose_spec (hr i y)
    have hw' : Walk G (f z) (g (j,z)) j := Classical.choose_spec (hr j z)
    rw [he] at hw
    obtain ⟨h₁, h₂⟩ := ha y hy z hz i (mem_range.mp hi) j (mem_range.mp hj) _ hw hw'
    exact Prod.ext h₂ h₁
  have hm := card_le_univ (((range k) ×ˢ S).image g)
  rwa [card_image_of_injOn ht, card_product, card_range] at hm

end OddDiameter
