module

public import FiberBound.VViews

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Label

open Virtual.Tree

variable {A H : Type}

def translate (x : FreeGroup A) (K : Finset (Site A H)) :=
  K.map (shift x).toEmbedding

@[simp] lemma translate_id (K : Finset (Site A H)) : translate 1 K = K := by
  ext v
  simp [translate]

lemma twice_translate (x y : FreeGroup A) (K : Finset (Site A H)) :
    translate y (translate x K) = translate (x*y) K := by
  unfold translate
  rw [map_map]
  congr 1
  exact Function.Embedding.ext fun v => shift_mul x y v

lemma free_action {K : Finset (Site A H)} (hk : K.Nonempty)
    {x : FreeGroup A} (h : translate x K = K) : x = 1 := by
  obtain ⟨v,hv⟩ := hk
  have hm (n : ℕ) : shift (x^n) v ∈ K := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      have h' : shift x (shift (x^n) v) ∈ translate x K := mem_map_of_mem _ ih
      rwa [h,shift_mul,← pow_succ] at h'
  obtain ⟨a,b,hab,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨_,hm n⟩ : K))
  have he : x^a = x^b :=
    mul_left_cancel (show v.1*x^a = v.1*x^b from congrArg Prod.fst (Subtype.mk.inj e))
  have aux (m n : ℕ) (hm : m < n) (he : x^m = x^n) : x = 1 := by
    have hp := he
    conv_rhs at hp => rw [← Nat.sub_add_cancel hm.le,pow_add]
    apply pow_left_injective (Nat.sub_pos_of_lt hm).ne'
    simp only [one_pow]
    exact mul_right_cancel (show x^(n-m)*x^m = 1*x^m by rw [hp.symm,one_mul])
  exact (lt_or_gt_of_ne hab).elim (fun h => aux _ _ h he) (fun h => aux _ _ h he.symm)

def canonical (K : Finset (Site A H)) :=
  Classical.epsilon (fun D => ∃ x, translate x K = D)

lemma canonical_shift (x : FreeGroup A) (K : Finset (Site A H)) :
    canonical (translate x K) = canonical K := by
  unfold canonical
  apply congrArg
  funext D
  apply propext
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨x*y,(twice_translate x y K).symm⟩
  · rintro ⟨y,rfl⟩
    exact ⟨x⁻¹*y,by rw [twice_translate,mul_inv_cancel_left]⟩

/-- The free action on nonempty finite sets yields an equivariant
anchor in the tree for each such set. -/
def pin (K : Finset (Site A H)) :=
  Classical.epsilon fun x => translate x⁻¹ K = canonical K

lemma pin_spec (K : Finset (Site A H)) : translate (pin K)⁻¹ K = canonical K := by
  have h : ∃ D, ∃ x, translate x K = D := ⟨_,1,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y, translate y K = canonical K := Classical.epsilon_spec h
  exact Classical.epsilon_spec (show ∃ x : FreeGroup A, translate x⁻¹ K = canonical K
    from ⟨y⁻¹,by rw [inv_inv,hy]⟩)

lemma pin_shift (x : FreeGroup A) {K : Finset (Site A H)} (hk : K.Nonempty) :
    pin (translate x K) = pin K * x := by
  have h := pin_spec (translate x K)
  rw [twice_translate,canonical_shift,← pin_spec K] at h
  have hh := congrArg (translate (pin K)) h
  rw [twice_translate,twice_translate,inv_mul_cancel,translate_id] at hh
  have he := free_action hk hh
  have hx : x * (pin (translate x K))⁻¹ = (pin K)⁻¹ :=
    eq_inv_of_mul_eq_one_left he
  exact (mul_inv_eq_one.mp (by rw [mul_assoc,hx,mul_inv_cancel] :
    (pin K * x) * (pin (translate x K))⁻¹ = 1)).symm


/-- Extend the partial matching of identifiers to a permutation. -/
lemma rename_parts {I : Type} [Fintype I] (m : I → I → Prop)
    (h : ∀ i j k l, m i j → m k l → (i = k ↔ j = l)) :
    ∃ π : Equiv.Perm I, ∀ i j, m i j → π i = j := by
  let U (i : I) := ∃ j, m i j
  let V (j : I) := ∃ i, m i j
  choose f hf using (show ∀ i : Subtype U, ∃ j, m i.val j from fun i => i.property)
  let g := fun i : Subtype U => (⟨f i, i.val, hf i⟩ : Subtype V)
  have bg : Function.Bijective g := by
    constructor
    · intro i k e
      exact Subtype.ext ((h _ _ _ _ (hf i) (hf k)).mpr (congrArg Subtype.val e))
    · rintro ⟨j,i,hi⟩
      let k : Subtype U := ⟨i,j,hi⟩
      exact ⟨k,Subtype.ext ((h _ _ _ _ (hf k) hi).mp rfl)⟩
  let e := Equiv.ofBijective g bg
  refine ⟨e.extendSubtype, fun i j hij => ?_⟩
  have hi : U i := ⟨j,hij⟩
  rw [Equiv.extendSubtype_apply_of_mem e i hi]
  exact (h _ _ _ _ (hf ⟨i,hi⟩) hij).mp rfl

end Label

end Virtual

end FiberBound
