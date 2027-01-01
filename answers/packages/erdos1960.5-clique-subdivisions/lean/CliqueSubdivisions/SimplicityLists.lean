module

public import CliqueSubdivisions.SimplicityEdges

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n m : ℕ} {A : Finset (Fin n)} {T : EdgeSet n}

def Orders (A : Finset (Fin n)) (T : EdgeSet n) (a : T → Bool → Fin A.card) :=
  ∀ e, ends e.val = {name A (a e false), name A (a e true)}

private lemma choose_order (h : Inside A T) : ∃ a : T → Bool → Fin A.card, Orders A T a := by
  have hx (e : T) : ∃ f : Bool → Fin A.card,
      ends e.val = {name A (f false), name A (f true)} := by
    obtain ⟨u,v,_,he⟩ := card_eq_two.mp (ends_card e.val)
    obtain ⟨i,hi⟩ := name_surj (h e.val e.property (show u ∈ ends e.val by rw [he]; simp))
    obtain ⟨j,hj⟩ := name_surj (h e.val e.property (show v ∈ ends e.val by rw [he]; simp))
    exact ⟨(fun b => if b then j else i),by simp [hi,hj,he]⟩
  choose a ha using hx
  exact ⟨a,ha⟩

private lemma order_inj {a : T → Bool → Fin A.card} (ha : Orders A T a) (e : T) :
    Function.Injective (a e) := by
  have hn : a e false ≠ a e true := by
    intro he
    have hc := ends_card e.val
    rw [ha e,he] at hc
    simp at hc
  intro b c
  cases b <;> cases c <;> simp [hn,hn.symm]

private abbrev Encoding (T : EdgeSet n) (m : ℕ) := (Fin m ≃ T) × (Fin m → Bool)

private def encode (a : T → Bool → Fin A.card) (c : Encoding T m) : Word A.card m :=
  fun i => a (c.1 i.1) (i.2 ^^ c.2 i.1)

private lemma encoded {a : T → Bool → Fin A.card} (ha : Orders A T a)
    (c : Encoding T m) : Lists A T (encode a c) c.1 := by
  rintro ⟨j,b⟩
  rw [ha]
  cases b <;> cases hb : c.2 j <;> simp [bundle,encode,turn,hb,pair_comm]

private lemma encode_inj {a : T → Bool → Fin A.card} (ha : Orders A T a) :
    Function.Injective (encode (m := m) a) := by
  intro c d he
  have h₁ : c.1 = d.1 := by
    apply Equiv.ext
    intro j
    apply Subtype.ext
    apply ends_inj
    exact (encoded ha c (j,false)).trans (by rw [he]; exact (encoded ha d (j,false)).symm)
  refine Prod.ext h₁ ?_
  funext j
  have hh := congrFun he (j,false)
  simp only [encode,Bool.false_xor,h₁] at hh
  exact order_inj ha _ hh

private lemma encode_surj {a : T → Bool → Fin A.card} (ha : Orders A T a)
    {w : Word A.card m} (hw : Realizes A T w) : ∃ c : Encoding T m, encode a c = w := by
  obtain ⟨e,he⟩ := hw
  have hx (j : Fin m) : ∃ b : Bool, ∀ t, a (e j) (t ^^ b) = w (j,t) := by
    have hh : name A (a (e j) false) ≠ name A (a (e j) true) :=
      (name_inj A).ne ((order_inj ha _).ne (by decide))
    have h := (ha (e j)).symm.trans (he (j,false))
    rcases pair_cases hh h with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact ⟨false,fun t => by cases t; exact name_inj A hl; exact name_inj A hr⟩
    exact ⟨true,fun t => by cases t; exact name_inj A hr; exact name_inj A hl⟩
  choose f hf using hx
  exact ⟨(e,f),funext fun i => hf i.1 i.2⟩

lemma legal_has_word (h : T ∈ legal A m) :
    ∃ w : Word A.card m, Realizes A T w ∧ Eligible w := by
  obtain ⟨hm,hT,_⟩ := (mem_filter.mp h).2
  obtain ⟨a,ha⟩ := choose_order hT
  let c : Encoding T m := ⟨Fintype.equivOfCardEq (by simp [hm]), fun _ => false⟩
  have hr : Realizes A T (encode a c) := ⟨c.1,encoded ha c⟩
  exact ⟨_,hr,(realized_eligible hr).mpr h⟩

lemma legal_extra (h : T ∈ legal A m) : 2*m = 2*A.card + extra A T := by
  obtain ⟨_,hw,he⟩ := legal_has_word h
  exact realized_extra hw he

lemma realization_card (h : T ∈ legal A m) :
    ((words A.card m).filter fun w => readEdges A w = T).card = m.factorial * 2^m := by
  obtain ⟨hm,hT,_⟩ := (mem_filter.mp h).2
  obtain ⟨a,ha⟩ := choose_order hT
  have hc : Fintype.card (Encoding T m) = m.factorial * 2^m := by
    let e : Fin m ≃ T := Fintype.equivOfCardEq (by simp [hm])
    unfold Encoding
    rw [Fintype.card_prod,Fintype.card_equiv e,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool]
  rw [← hc, ← card_univ]
  symm
  apply card_bij (fun c _ => encode a c)
  · intro c _
    have hr : Realizes A T (encode a c) := ⟨c.1,encoded ha c⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(realized_eligible hr).mpr h⟩,unique_edges hr⟩
  · intro _ _ _ _ he
    exact encode_inj ha he
  intro w hw
  obtain ⟨hw,hr⟩ := mem_filter.mp hw
  have he := (mem_filter.mp hw).2
  have hreal : Realizes A T w := hr ▸ read_realizes he.1
  obtain ⟨c,hc'⟩ := encode_surj ha hreal
  exact ⟨c,mem_univ _,hc'⟩

lemma list_sum (A : Finset (Fin n)) (m : ℕ) (f : (ℕ → ℕ) → ℝ) :
    (∑ w ∈ words A.card m, f (wordCounts w)) =
      ((m.factorial : ℝ) * 2^m) * ∑ T ∈ legal A m, f (edgeCounts A T) := by
  have hr (w : Word A.card m) (hw : w ∈ words A.card m) : Realizes A (readEdges A w) w :=
    read_realizes (mem_filter.mp hw).2.1
  have ht (w : Word A.card m) (hw : w ∈ words A.card m) : readEdges A w ∈ legal A m :=
    (realized_eligible (hr w hw)).mp (mem_filter.mp hw).2
  rw [← sum_fiberwise_of_maps_to ht, mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [sum_congr rfl (g := fun _ => f (edgeCounts A T)) (fun w hw => by
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    rw [realized_counts (hr w hw),h]),sum_const,nsmul_eq_mul,realization_card hT]
  push_cast
  rfl

lemma total_words (A : Finset (Fin n)) (m : ℕ) :
    ((words A.card m).card : ℝ) =
      ((m.factorial : ℝ) * 2^m) * (legal A m).card := by
  simpa using list_sum A m (fun _ => 1)

end

end CliqueSubdivisions.Simplicity
