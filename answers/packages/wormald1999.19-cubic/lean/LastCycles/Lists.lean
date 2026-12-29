module

public import LastCycles.EmbeddingLaw
public import LastCycles.UniqueFlow

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

def validList (L : List ℕ) := ∀ l ∈ L, 3 ≤ l

lemma valid_cons : validList (l::L) ↔ 3 ≤ l ∧ validList L := by simp [validList]

lemma perimeter_oriented (hl : 3 ≤ l) : oriented (perimeter l) := by
  intro e h he
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,h⟩ := mem_image.mp he
  have hh : b = finRotate l a := congrArg Prod.fst h
  have hn : finRotate l b = a := congrArg Prod.snd h
  exact nxt_twice_ne hl ((0:Fin 1),a) (Prod.ext rfl (by rw [hh] at hn; exact hn))

lemma perimeter_size (l : ℕ) : #(perimeter l) = l := by
  rw [perimeter,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    card_univ,Fintype.card_fin]

lemma on_perimeter (p : Fin l ↪ V) (G : Graph V) :
    present (perimeter l) p G ↔ p ∈ roots l G := by
  constructor
  · exact fun h => mem_filter.mpr ⟨mem_univ _,fun a =>
      h _ (mem_image_of_mem _ (mem_univ a))⟩
  intro h e he
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  exact root_edge h a

def Nodes : List ℕ → Type
  | [] => Fin 0
  | l :: L => Fin l ⊕ Nodes L

noncomputable instance nodesFinite : (L : List ℕ) → Fintype (Nodes L)
  | [] => inferInstanceAs (Fintype (Fin 0))
  | l :: L => by
    have := nodesFinite L
    exact inferInstanceAs (Fintype (Fin l ⊕ Nodes L))

def rings : (L : List ℕ) → Finset (Nodes L × Nodes L)
  | [] => ∅
  | l :: L => direct (perimeter l) (rings L)

def rootFactor (l : ℕ) : ℝ := ((2:ℕ)*l:ℕ)

def plant (L : List ℕ) (G : Graph V) := placed (rings L) G / (L.map rootFactor).prod

def rateAt (d : ℕ) (S : ℝ) (l : ℕ) := cycleRate l (profile d) S

lemma factor_pos (hl : 3 ≤ l) : 0 < rootFactor l := by unfold rootFactor; positivity

lemma roots_factor_pos (hl : validList L) : 0 < (L.map rootFactor).prod := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_pos (factor_pos (valid_cons.mp hl).1) (ih (valid_cons.mp hl).2)

lemma rings_oriented (hl : validList L) : oriented (rings L) := by
  induction L with
  | nil => exact fun e h => (notMem_empty _ h).elim
  | cons l L ih =>
    exact direct_oriented (perimeter_oriented (valid_cons.mp hl).1) (ih (valid_cons.mp hl).2)

lemma rings_size (L : List ℕ) : Fintype.card (Nodes L) = #(rings L) := by
  induction L with
  | nil => exact Fintype.card_fin 0
  | cons l L ih =>
    change Fintype.card (Fin l ⊕ Nodes L) = #(direct (perimeter l) (rings L))
    rw [Fintype.card_sum,Fintype.card_fin,direct_size,perimeter_size,ih]

lemma rings_law (hd : 1 ≤ d) (hS : 0 ≤ S) (L : List ℕ) :
    profile d (rings L) (fun _ => 0) S / (L.map rootFactor).prod =
      (L.map (rateAt d S)).prod := by
  induction L with
  | nil =>
    rw [rings,profile_blank hd hS]
    simp
  | cons l L ih =>
    change profile d (direct (perimeter l) (rings L)) (fun _ => 0) S / _ = _
    rw [profile_join hd _ _ hS,List.map_cons,List.map_cons,List.prod_cons,
      List.prod_cons,mul_div_mul_comm,ih]
    rfl

lemma plant_limit (hd : 2 ≤ d) (hS : 0 ≤ S) (hl : validList L) :
    Tendsto (fun n : ℕ => prefixAvg d n S (plant L)) atTop
      (𝓝 (L.map (rateAt d S)).prod) := by
  rw [← rings_law (by omega : 1 ≤ d) hS]
  apply ((embedding_limit hd hS (rings_oriented hl) (rings_size L)).div_const
    (L.map rootFactor).prod).congr'
  refine .of_forall fun n => ?_
  dsimp only
  rw [div_eq_inv_mul,prefixAvg,prefixAvg,← runTo_scale]
  exact congrArg (fun P => runTo d P S (d*n/2) (emptyGraph : Graph (Fin n)) 0)
    (funext fun G => (div_eq_inv_mul _ _).symm)

end LastCycles
