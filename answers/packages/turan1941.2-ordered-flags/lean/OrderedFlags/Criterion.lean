module

public import OrderedFlags.Streams
public import OrderedFlags.Clique

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

variable {t n : ℕ}

omit [FiniteDimensional F V] in
private lemma count_bad (S : Finset (Fin n)) (hs : #S = t) :
    #(univ.filter fun f : Fin n → Flag F V => (flagGraph f).IsNIndepSet t S) ≤
      Nat.card {f : Fin t → Flag F V // Consistent f} * Fintype.card (Flag F V) ^ (n-t) := by
  let A := Flag F V
  let B := univ.filter fun f : Fin n → A => (flagGraph f).IsNIndepSet t S
  let e := S.orderEmbOfFin hs
  let g : ↥B → {f : Fin t → A // Consistent f} × (↥Sᶜ → A) := fun f =>
    (⟨f.val ∘ e, by
      intro i j hij h
      have he := e.strictMono hij
      exact (mem_filter.mp f.property).2.isIndepSet (S.orderEmbOfFin_mem hs i)
        (S.orderEmbOfFin_mem hs j) he.ne (.inl ⟨he,h⟩)⟩,fun i => f.val i.val)
  have hi : Function.Injective g := by
    intro f f' h
    apply Subtype.ext
    funext i
    by_cases his : i ∈ S
    · obtain ⟨j,rfl⟩ := (congrArg (fun T : Set (Fin n) => i ∈ T)
        (S.range_orderEmbOfFin hs)).mpr his
      exact congrFun (congrArg (fun z => z.1.val) h) j
    · exact congrFun (congrArg Prod.snd h) ⟨i,mem_compl.mpr his⟩
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl,
    Fintype.card_fin,hs] at h
  rw [Nat.card_eq_fintype_card]
  exact h

omit [FiniteDimensional F V] in
private lemma sample (hp : 0 < Fintype.card (Flag F V))
    (h : n.choose t * Nat.card {f : Fin t → Flag F V // Consistent f} <
      Fintype.card (Flag F V) ^ t) :
    ∃ f : Fin n → Flag F V, (flagGraph f).IndepSetFree t := by
  by_contra hn
  let E (S : Finset (Fin n)) :=
    univ.filter fun f : Fin n → Flag F V => (flagGraph f).IsNIndepSet t S
  let I := powersetCard t (univ : Finset (Fin n))
  have hc (f : Fin n → Flag F V) (_ : f ∈ univ) : ∃ S ∈ I, f ∈ E S := by
    have hb : ¬(flagGraph f).IndepSetFree t := fun h0 => hn ⟨f,h0⟩
    obtain ⟨S,hS⟩ := not_forall.mp hb
    have H := Classical.byContradiction hS
    exact ⟨S,mem_powersetCard_univ.mpr H.card_eq,mem_filter.mpr ⟨mem_univ _,H⟩⟩
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hp
  obtain ⟨S,hS,-⟩ := hc (fun _ => e) (mem_univ _)
  have ht : t ≤ n := by
    rw [← mem_powersetCard_univ.mp hS]
    exact (card_le_univ S).trans_eq (Fintype.card_fin _)
  have hc' := cover_sum hc (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fun,Fintype.card_fin] at hc'
  apply lt_irrefl (Fintype.card (Flag F V) ^ n)
  refine hc'.trans_lt ((sum_le_sum (fun s hs => count_bad s (mem_powersetCard_univ.mp hs))).trans_lt ?_)
  rw [sum_const,smul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,← mul_assoc]
  have hh := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (n := n-t) hp)
  rwa [← pow_add,Nat.add_sub_of_le ht] at hh

theorem finite_criterion {m : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (hm : q ≤ 2 ^ m)
    (h : n.choose t * ((2 ^ D * q ^ D) ^ (8 * q * m * D) *
      (8 * 2 ^ D * (D + 1)^2 * q ^ D)^t) <
      ((q ^ D - 1) * q ^ (D - 1)) ^ t) :
    Counterexample (D + 1) t n := by
  have hq2 : 2 ≤ q := hq ▸ Fintype.one_lt_card
  have hqD : 2 ≤ q ^ D := le_trans hq2 (Nat.le_self_pow (by omega : D ≠ 0) _)
  rw [← flag_count hq hD] at h
  have hp : 0 < Fintype.card (Flag F V) := by
    rw [flag_count hq hD]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega : 0 < q))
  obtain ⟨f,hf⟩ := sample hp
    ((Nat.mul_le_mul_left _ (stream_bound hq hD hD2 hm)).trans_lt h)
  refine ⟨(flagGraph f)ᶜ,?_,by simpa using hf⟩
  rw [SimpleGraph.indepSetFree_compl,← hD]
  exact clique_bound f

end
end OrderedFlags
