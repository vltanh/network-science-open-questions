module

public import FiberBound.LayerGraph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable {I M : Type} [Group M] (L : I → Finset Q)

variable [Fintype Q] [Fintype I] [Fintype M]

def weight (J : Finset Q) (f : I → ℝ) : ℝ := ∑ i, size L J i ^ 2 * f i

def total (J : Finset Q) := weight L J (fun _ => 1)

lemma regular {G : Type} [Group G] {J : Finset Q} {S : Finset G} {e : G ≃ Point L M}
    (he : cayley (edge L J) e S) :
    (Fintype.card (Equiv.Perm Q):ℝ) * S.card = (Fintype.card M-1:ℝ) * total L J := by
  have hdeg (v : Point L M) : ((neighbors L J v).card:ℝ) = S.card := by
    obtain ⟨g,rfl⟩ := e.surjective v
    have hf : (neighbors L J (e g)).filter (edge L J (e g)) = neighbors L J (e g) := by
      ext; simp
    have h := he.degree (neighbors L J (e g)) g
    rw [induced,hf] at h
    rw [h]
    have hh (s : G) (hs : s ∈ S) : e (g*s) ∈ neighbors L J (e g) := by
      simp [he.2.2.2,hs]
    exact (sum_congr (g := fun _ => (1:ℝ)) rfl
      (fun s hs => ite_eq_left (hh s hs))).trans (by simp)
  have hs (σ : Equiv.Perm Q) (_ : σ ∈ univ) :
      (S.card:ℝ) = ∑ i ∈ labels L J σ, (Fintype.card M-1:ℝ)*size L J i :=
    (hdeg (1,σ)).symm.trans (degree_card _ _ _)
  rw [← card_univ,← nsmul_eq_mul,← sum_const,sum_congr rfl hs,labels_sum,
    total,weight,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [entries,size]
  ring

lemma point_subgraph (J : Finset Q) (hj : J.Nonempty) (z : Q) (a : ℝ)
    (ha : a ∈ upperBounds (finiteScores (edge (M := M) L J))) :
    (Fintype.card M-1:ℝ) * ∑ i, (if z ∈ L i then size L J i ^ 2 else 0) ≤
      Incidence.width J * a := by
  obtain ⟨A,hA,ha'⟩ := block L M z
  let C := uses J univ z
  have hC : C.Nonempty := by
    have h : (0:ℝ) < C.card := (width_pos (card_pos.mpr hj)).trans_eq (count_all J z).symm
    exact card_pos.mp (by exact_mod_cast h)
  let K := A ×ˢ C
  have hk : K.Nonempty := hA.product hC
  have hslice (x : Atlas L M) (hx : x ∈ A) : Bag.slice K x = C := by
    ext; simp [K,hx]
  have hsupport : support L K = A := by
    ext x
    rw [mem_support]
    constructor
    · rintro ⟨σ,hσ⟩
      exact (mem_product.mp (Bag.mem_slice.mp hσ)).1
    · intro h; rwa [hslice _ h]
  have hentries (x : Atlas L M) (hx : x ∈ A) (i : I) (hi : z ∈ L i) :
      entries L J (Bag.slice K x) i = size L J i := by
    have hsub : eligible J (L i) ⊆ C :=
      fun σ h => (mem_uses _ _ _ _).mpr ⟨mem_univ _,((mem_eligible _ _ _).mp h) hi⟩
    rw [entries,hslice _ hx,inter_eq_right.mpr hsub]
    rfl
  have h0 := ha (show _ ∈ finiteScores (edge L J) from ⟨K,hk,rfl⟩)
  rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hk),degree_sum,hsupport] at h0
  have hm : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  apply le_of_mul_le_mul_left _ hm
  refine le_trans ?_ (h0.trans_eq ?_)
  · rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : z ∈ L i
    · simp only [hi,ite_true,hentries _ hx _ hi,hentries _ (ha' _ hx i hi _) _ hi,
        sum_const,nsmul_eq_mul,card_nonid,sq,le_rfl]
    · rw [ite_eq_right hi,mul_zero]
      exact sum_nonneg fun _ _ => mul_nonneg (entries_nonneg _ _ _ _) (entries_nonneg _ _ _ _)
  · have hh : (C.card:ℝ) = Incidence.width J := count_all _ _
    rw [show K = A ×ˢ C by rfl,card_product,Nat.cast_mul,hh]
    ring

lemma star_bound (J : Finset Q) (hj : J.Nonempty) (a : ℝ)
    (ha : a ∈ upperBounds (finiteScores (edge (M := M) L J))) :
    (Fintype.card M-1:ℝ) * weight L J (fun i => (L i).card) ≤
      Fintype.card (Equiv.Perm Q) * (J.card:ℝ) * a := by
  have he := sum_le_sum (s := univ) (fun z _ => point_subgraph L J hj z a ha)
  rw [← mul_sum,sum_comm,sum_const,nsmul_eq_mul,card_univ,← mul_assoc] at he
  have hw : Fintype.card Q * Incidence.width J = Fintype.card (Equiv.Perm Q) * (J.card:ℝ) := by
    rw [Incidence.width,mul_div_cancel₀]
    exact_mod_cast ((card_pos.mpr hj).trans_le (card_le_univ J)).ne'
  rw [hw] at he
  refine le_trans (le_of_eq ?_) he
  unfold weight
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp

end Layer

end FiberBound
