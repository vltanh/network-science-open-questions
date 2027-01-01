module

public import Pendant.Tag

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma attachment_connected (H : Finset V) (hH : H.Nonempty) : (attachment H).Connected := by
  obtain ⟨h,hh⟩ := hH
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨some h, ?_⟩
  rintro (_|i)
  · exact SimpleGraph.Adj.reachable (by simp [attachment,hh])
  · by_cases hi : h = i
    · subst i
      exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by simp [attachment,hi])

omit [DecidableEq V] in
lemma extra_degree (H : Finset V) : (attachment H).degree none = H.card := by
  have h : (attachment H).neighborFinset none = H.map Function.Embedding.some := by
    ext (_|i) <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [attachment,mem_map]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,h,card_map]

lemma clique_degree (H : Finset V) (i : V) :
    ((attachment H).degree (some i) : ℝ) =
      (Fintype.card V - 1 : ℝ) + if i ∈ H then 1 else 0 := by
  have hp := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩)
  have h : (attachment H).neighborFinset (some i) =
      if i ∈ H then insertNone (univ.erase i) else (univ.erase i).map Function.Embedding.some := by
    ext (_|j) <;> rw [SimpleGraph.mem_neighborFinset] <;> by_cases hi : i ∈ H <;>
      simp [attachment,hi,mem_map,ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,h]
  by_cases hi : i ∈ H <;>
    simp [hi,card_erase_of_mem (mem_univ i), Nat.cast_sub hp]

lemma occupied_clique (H A : Finset V) :
    (∑ i ∈ A, ((attachment H).degree (some i) : ℝ)) =
      (A.card : ℝ) * (Fintype.card V - 1 : ℝ) + (A ∩ H).card := by
  simp only [clique_degree,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_mem,mul_one]

lemma attachment_vertex_cost (H : Finset V) (g : Option V → ℝ) (c : ℝ) :
    vertexCost (attachment H) g c = walkMass H (splitSites g) c := by
  rw [vertexCost,Fintype.sum_option,extra_degree]
  simp only [clique_degree,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
    Fintype.sum_ite_mem,← mul_sum,walkMass,splitSites]
  ring

lemma attachment_vertex_energy (H : Finset V) (g : Option V → ℝ) :
    vertexEnergy (attachment H) g = walkEnergy H (splitSites g) := by
  have h (i j : V) : (if (attachment H).Adj (some i) (some j)
      then (g (some i) - g (some j))^2 else 0) = (g (some i) - g (some j))^2 := by
    by_cases he : i = j <;> simp [he,attachment]
  have h' (i : V) : (g (some i) - g none)^2 = (g none - g (some i))^2 := by ring
  simp only [vertexEnergy,Fintype.sum_option,h,h',sum_add_distrib]
  simp [attachment,walkEnergy,splitSites]
  ring

private lemma option_partition (k : ℕ) (F : Finset (Option V) → ℝ) :
    (∑ A ∈ layer (Option V) (k+1), F A) =
      (∑ A ∈ layer V (k+1), F (A.map Function.Embedding.some)) +
      (∑ A ∈ layer V k, F A.insertNone) := by
  rw [← sum_filter_add_sum_filter_not _ (fun A => none ∈ A), add_comm]
  apply congrArg₂ (·+·)
  · apply sum_nbij' (fun A => A.eraseNone) (fun A => A.map Function.Embedding.some)
    · intro A hA
      obtain ⟨ha,h⟩ := mem_filter.mp hA
      exact mem_layer.mpr ((card_eraseNone_of_notMem h).trans (mem_layer.mp ha))
    · intro A hA
      simp [mem_layer,mem_layer.mp hA,mem_map]
    · intro A hA
      rw [map_some_eraseNone,erase_eq_of_notMem (mem_filter.mp hA).2]
    · intro A _
      rw [eraseNone_map_some]
    · intro A hA
      rw [map_some_eraseNone,erase_eq_of_notMem (mem_filter.mp hA).2]
  · apply sum_nbij' (fun A => A.eraseNone) (fun A => insertNone A)
    · intro A hA
      obtain ⟨ha,h⟩ := mem_filter.mp hA
      rw [mem_layer,card_eraseNone_of_mem h,mem_layer.mp ha,Nat.add_sub_cancel]
    · intro A hA
      simp [mem_layer,mem_layer.mp hA]
    · intro A hA
      rw [insertNone_eraseNone,insert_eq_of_mem (mem_filter.mp hA).2]
    · intro A _
      rw [eraseNone_insertNone]
    · intro A hA
      rw [insertNone_eraseNone,insert_eq_of_mem (mem_filter.mp hA).2]

lemma attachment_exclusion_cost (H : Finset V) (k : ℕ) (f : Finset (Option V) → ℝ) (c : ℝ) :
    exclusionCost (attachment H) (k+1) f c = sliceMass H k (splitLayers f) c := by
  rw [exclusionCost,option_partition]
  unfold sliceMass layerMass splitLayers
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro A hA
    rw [occupiedDegree,sum_map]
    change (∑ i ∈ A, ((attachment H).degree (some i) : ℝ)) * _ = _
    rw [occupied_clique H A,mem_layer.mp hA,Nat.cast_add,Nat.cast_one]
  · apply sum_congr rfl
    intro A hA
    simp only [occupiedDegree,sum_insertNone,extra_degree,occupied_clique,
      mem_layer.mp hA,add_assoc]

private lemma horizontal (k : ℕ) (f : Finset (Option V) → ℝ) (i j : V) :
    moveEnergy (k+1) f (some i) (some j) =
      moveEnergy (k+1) (splitLayers f).1 i j + moveEnergy k (splitLayers f).2 i j := by
  have h₁ (A : Finset V) :
      insert (some j) ((A.map Function.Embedding.some).erase (some i)) =
        (insert j (A.erase i)).map Function.Embedding.some := by
    ext (_|v) <;> simp [mem_map]
  have h₂ (A : Finset V) :
      insert (some j) (A.insertNone.erase (some i)) = (insert j (A.erase i)).insertNone := by
    ext (_|v) <;> simp
  simp only [moveEnergy,sum_filter]
  rw [option_partition]
  simp only [splitLayers,h₁,h₂,some_mem_insertNone]
  simp [mem_map]

private lemma vertical (k : ℕ) (f : Finset (Option V) → ℝ) (h : V) :
    moveEnergy (k+1) f none (some h) =
      ∑ A ∈ exits h k, ((splitLayers f).2 A - (splitLayers f).1 (insert h A))^2 := by
  have h₁ (A : Finset V) :
      insert (some h) (A.insertNone.erase none) = (insert h A).map Function.Embedding.some := by
    ext (_|v) <;> simp [mem_map]
  have h₂ : exits h k = (layer V k).filter (fun A => h ∉ A) := by
    ext A
    simp only [exits,mem_powersetCard,mem_filter,mem_layer]
    constructor
    · exact fun ⟨hx,hk⟩ => ⟨hk, fun ha => (notMem_erase _ _) (hx ha)⟩
    · rintro ⟨hk,ha⟩
      exact ⟨fun i hi => mem_erase.mpr ⟨fun e => ha (e ▸ hi), mem_univ _⟩,hk⟩
  rw [moveEnergy,sum_filter,option_partition,h₂,sum_filter]
  simp [splitLayers,h₁,mem_map]

private lemma internal_sum (k : ℕ) (g : Finset V → ℝ) :
    internal k g = (∑ i, ∑ j, moveEnergy k g i j) / 2 := by
  have h (i : V) : (∑ j, moveEnergy k g i j) =
      ∑ A ∈ layer V k, if i ∈ A then
        (∑ j ∈ Aᶜ, (g A - g (insert j (A.erase i)))^2) else 0 := by
    simp only [moveEnergy,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    by_cases hi : i ∈ A
    · simp only [hi,true_and,↓reduceIte,← mem_compl,Fintype.sum_ite_mem]
    · simp [hi]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [Fintype.sum_ite_mem]
  rfl

lemma attachment_exclusion_energy (H : Finset V) (k : ℕ) (f : Finset (Option V) → ℝ) :
    exclusionEnergy (attachment H) (k+1) f = sliceEnergy H k (splitLayers f) := by
  have h (i j : V) :
      (if (attachment H).Adj (some i) (some j) then moveEnergy (k+1) f (some i) (some j)
       else 0) = moveEnergy (k+1) (splitLayers f).1 i j + moveEnergy k (splitLayers f).2 i j := by
    by_cases he : i = j
    · subst i
      simp [moveEnergy_self]
    · simp [attachment,he,horizontal]
  have he (i : V) : moveEnergy (k+1) f (some i) none = moveEnergy (k+1) f none (some i) :=
    moveEnergy_symm _ _ _ _
  simp only [exclusionEnergy,Fintype.sum_option,h,he,sum_add_distrib]
  simp [attachment,sliceEnergy,internal_sum,vertical]
  ring

private lemma controls_iff {X Y : Type} (p : X → Y) (hp : Function.Surjective p)
    (v : X → ℝ → ℝ) (e : X → ℝ) (w : Y → ℝ → ℝ) (E : Y → ℝ) (a : ℝ)
    (hm : ∀ f c, v f c = w (p f) c) (he : ∀ f, e f = E (p f)) :
    Controls v e a ↔ Controls w E a := by
  constructor
  · intro h g
    obtain ⟨f,rfl⟩ := hp g
    simpa only [hm,he] using h f
  · intro h f
    simpa only [hm,he] using h (p f)

omit [Fintype V] [DecidableEq V] in
private lemma splitSites_surjective : Function.Surjective (splitSites (V := V)) := by
  intro f
  exact ⟨fun i => i.elim f.1 f.2, rfl⟩

omit [Fintype V] in
private lemma splitLayers_surjective : Function.Surjective (splitLayers (V := V)) := by
  intro f
  refine ⟨fun A => if none ∈ A then f.2 A.eraseNone else f.1 A.eraseNone, ?_⟩
  apply Prod.ext <;> funext A <;> simp [splitLayers,mem_map]

/-- Connected clique attachment and the exact free-center inequalities in its layers.
See `lem:attachment`. -/
theorem attachmentControls {V : Type} [Fintype V] [DecidableEq V] (H : Finset V)
    (hH : H.Nonempty) (k : ℕ) (a : ℝ) :
    (attachment H).Connected ∧
    (Controls (vertexCost (attachment H)) (vertexEnergy (attachment H)) a ↔
      Controls (walkMass H) (walkEnergy H) a) ∧
    (Controls (exclusionCost (attachment H) (k+1)) (exclusionEnergy (attachment H) (k+1)) a ↔
      Controls (sliceMass H k) (sliceEnergy H k) a) := by
  exact ⟨attachment_connected H hH,
    controls_iff _ splitSites_surjective _ _ _ _ a (attachment_vertex_cost H)
      (attachment_vertex_energy H),
    controls_iff _ splitLayers_surjective _ _ _ _ a (attachment_exclusion_cost H k)
      (attachment_exclusion_energy H k)⟩

/-- The simultaneous counterexample on connected simple graphs. See `cor:graph-failure`. -/
theorem graphFailure (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (r : ℕ), 2 ≤ r → r ≤ Fintype.card V →
        let G := attachment {h}
        G.Connected ∧ Controls (vertexCost G) (vertexEnergy G) (1/3) ∧
          ¬ Controls (exclusionCost G r) (exclusionEnergy G r) (c/(3*r)) := by
  obtain ⟨M,hM⟩ := noUniversal c hc
  refine ⟨M, ?_⟩
  intro V _ _ hm h r hr hn
  cases r with
  | zero => exact (by omega : False).elim
  | succ k =>
    obtain ⟨hwalk,hbad⟩ := hM V hm h k (by omega) (by omega)
    obtain ⟨hconn,hw,_⟩ := attachmentControls {h} (singleton_nonempty h) k (1/3)
    refine ⟨hconn,hw.mpr hwalk,?_⟩
    rw [show c/(3*((k+1 : ℕ) : ℝ)) = c*(1/3)/(k+1) from by
      rw [Nat.cast_add,Nat.cast_one,← div_div_eq_mul_div]; ring]
    exact fun he => hbad ((attachmentControls {h} (singleton_nonempty h) k _).2.2.mp he)

end Pendant
