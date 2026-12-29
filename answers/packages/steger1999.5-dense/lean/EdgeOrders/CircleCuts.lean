module

public import EdgeOrders.Circle

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Circle

variable {m d : ℕ} {S : Finset (Fin m)} {b c : Fin m}

private theorem exhaust (hs : S.card < d) (hb : d/2 < b.val) (hc : c.val+d/2 < m)
    (hbc : b.val ≤ c.val)
    (hleft : ∀ v : Fin m, b.val-d/2 ≤ v.val → v.val < b.val → v ∈ S)
    (hright : ∀ v : Fin m, c.val < v.val → v.val ≤ c.val+d/2 → v ∈ S) :
    d%2 = 1 ∧ ∀ v, v ∈ S ↔
      (b.val-d/2 ≤ v.val ∧ v.val < b.val) ∨ (c.val < v.val ∧ v.val ≤ c.val+d/2) := by
  let L : Finset (Fin m) := Ico ⟨b.val-d/2,by omega⟩ b
  let R : Finset (Fin m) := Ioc c ⟨c.val+d/2,hc⟩
  have hl (v : Fin m) : v ∈ L ↔ b.val-d/2 ≤ v.val ∧ v.val < b.val := by
    simp only [L,mem_Ico,Fin.le_def,Fin.lt_def]
  have hr (v : Fin m) : v ∈ R ↔ c.val < v.val ∧ v.val ≤ c.val+d/2 := by
    simp only [R,mem_Ioc,Fin.le_def,Fin.lt_def]
  have hi : L ∪ R ⊆ S := by
    intro v hv
    rw [mem_union,hl,hr] at hv
    exact hv.elim (fun h => hleft v h.1 h.2) (fun h => hright v h.1 h.2)
  have hd : Disjoint L R := disjoint_left.mpr fun v h₁ h₂ => by
    rw [hl] at h₁
    rw [hr] at h₂
    omega
  have hn : (L ∪ R).card = 2*(d/2) := by
    rw [card_union_of_disjoint hd]
    simp only [L,R,Fin.card_Ico,Fin.card_Ioc]
    omega
  have ht := card_le_card hi
  have he : L ∪ R = S := eq_of_subset_of_card_le hi (by omega)
  exact ⟨by omega,fun v => by rw [← he,mem_union,hl,hr]⟩

/-- A surviving interval between two deleted strips contains a vertex
with its antipode in the opposite surviving interval. -/
private theorem across (hp : m%2=0) (ho : d%2=1)
    (hb : d/2 < b.val) (hc : c.val+d/2 < m) (hbc : b.val ≤ c.val) :
    ∃ u v : Fin m, b.val ≤ u.val ∧ u.val ≤ c.val ∧
      (v.val < b.val-d/2 ∨ c.val+d/2 < v.val) ∧ relation d u v := by
  let s := min (c.val-b.val) (m/2-d/2-1)
  let u : Fin m := ⟨b.val+s,by unfold s; omega⟩
  have hu : u.val = b.val+s := rfl
  by_cases h : u.val+m/2 < m
  · let v : Fin m := ⟨u.val+m/2,h⟩
    have hv : v.val = u.val+m/2 := rfl
    unfold s at hu
    refine ⟨u,v,by omega,by omega,.inr (by omega),?_⟩
    exact forward _ (by omega) (.inr (.inr ⟨ho,by omega⟩))
  let v : Fin m := ⟨u.val-m/2,by omega⟩
  have hv : v.val = u.val-m/2 := rfl
  unfold s at hu
  refine ⟨u,v,by omega,by omega,.inl (by omega),?_⟩
  let : NeZero m := ⟨by omega⟩
  apply symmetric
  exact forward _ (by omega) (.inr (.inr ⟨ho,by omega⟩))

private theorem interval (hd : 2 ≤ d) (f : Fin m → Bool)
    (hf : ∀ u, u ∉ S → ∀ v, v ∉ S → relation d u v → f u = f v)
    (hs : ∀ v : Fin m, b.val ≤ v.val → v.val ≤ c.val → v ∉ S)
    (u : Fin m) (h₁ : b.val ≤ u.val) (h₂ : u.val ≤ c.val) :
    f b = f u := by
  suffices ∀ i, b.val ≤ i → ∀ v : Fin m, v.val = i → i ≤ c.val → f b = f v from
    this u.val h₁ u rfl h₂
  intro i hi
  induction i,hi using Nat.le_induction with
  | base =>
    intro v hv _
    rw [Fin.ext hv]
  | succ i hi ih =>
    intro v hv h'
    let w : Fin m := ⟨i,by omega⟩
    have hw : w.val = i := rfl
    exact (ih w hw (by omega)).trans (hf _ (hs w (by omega) (by omega)) _
      (hs v (by omega) (by omega)) (forward _ (by omega) (.inl (by omega))))

variable [NeZero m]

private theorem anchored (hd : 2 ≤ d) (hp : d%2=1 → m%2=0)
    (hs : S.card < d) (f : Fin m → Bool)
    (hf : ∀ u, u ∉ S → ∀ v, v ∉ S → relation d u v → f u = f v)
    (h₀ : 0 ∉ S) (w : Fin m) (hw : w ∉ S) : f 0 = f w := by
  by_contra h
  let B := univ.filter (fun v => v ∉ S ∧ f 0 ≠ f v)
  have hb : B.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,hw,h⟩⟩
  let b := B.min' hb
  let c := B.max' hb
  have h₁ : b ∈ B := B.min'_mem hb
  have h₂ : c ∈ B := B.max'_mem hb
  have h₃ (v : Fin m) (hv : v ∈ B) : b.val ≤ v.val ∧ v.val ≤ c.val :=
    ⟨Fin.le_def.mp (B.min'_le _ hv), Fin.le_def.mp (B.le_max' _ hv)⟩
  have hbc := (h₃ b h₁).2
  have outside (v : Fin m) (hv : v ∈ B) : d/2 < v.val ∧ v.val+d/2 < m := by
    obtain ⟨hv,ht⟩ := (mem_filter.mp hv).2
    have hn : v ≠ 0 := fun he => ht (by rw [he])
    have hl : v.val ≠ 0 := fun he => hn (Fin.ext he)
    have hh : ¬step d v := fun hh => ht (hf _ h₀ _ hv (by simpa [relation] using hh))
    unfold step at hh
    omega
  obtain ⟨hb',_⟩ := outside b h₁
  obtain ⟨_,hc'⟩ := outside c h₂
  have hleft (v : Fin m) (hl : b.val-d/2 ≤ v.val) (hr : v.val < b.val) : v ∈ S := by
    by_contra hv
    obtain ⟨hu,hb⟩ := (mem_filter.mp h₁).2
    have he := hf v hv b hu (forward d hr (.inl (by omega)))
    have ht : v ∈ B := mem_filter.mpr ⟨mem_univ _,hv,by rw [he]; exact hb⟩
    exact (not_le.mpr hr) (h₃ v ht).1
  have hright (v : Fin m) (hl : c.val < v.val) (hr : v.val ≤ c.val+d/2) : v ∈ S := by
    by_contra hv
    obtain ⟨hu,hc⟩ := (mem_filter.mp h₂).2
    have he := hf c hu v hv (forward d hl (.inl (by omega)))
    have ht : v ∈ B := mem_filter.mpr ⟨mem_univ _,hv,by rw [← he]; exact hc⟩
    exact (not_le.mpr hl) (h₃ v ht).2
  obtain ⟨ho,hs'⟩ := exhaust hs hb' hc' hbc hleft hright
  obtain ⟨u,v,hu,hu',hv,he⟩ := across (hp ho) ho hb' hc' hbc
  have hin (a : Fin m) (hl : b.val ≤ a.val) (hr : a.val ≤ c.val) : a ∉ S := by
    rw [hs']
    omega
  have hv' : v ∉ S := by rw [hs']; omega
  have he' := (interval hd f hf hin u hu hu').trans (hf _ (hin _ hu hu') _ hv' he)
  have hm : v ∈ B := mem_filter.mpr ⟨mem_univ _,hv',by
    rw [← he']; exact (mem_filter.mp h₁).2.2⟩
  have := h₃ v hm
  omega

/-- Two separated colours on a circle would require two complete strips
of deletions and, in odd degree, a surviving antipodal crossing. -/
theorem ring_solid (hd : 2 ≤ d) (hp : d%2=1 → m%2=0) :
    solid (relation (m:=m) d) d := by
  intro S hs f hf u hu v hv
  let T := univ.filter (fun a => u+a ∈ S)
  let g (a : Fin m) := f (u+a)
  have ht : T.card < d :=
    lt_of_le_of_lt (card_le_card_of_injOn (fun a => u+a) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => add_left_cancel h)) hs
  have hT (a : Fin m) : a ∈ T ↔ u+a ∈ S := by simp [T]
  have hg : ∀ a, a ∉ T → ∀ b, b ∉ T → relation d a b → g a = g b := by
    intro a ha b hb h
    exact hf _ (fun he => ha ((hT a).mpr he)) _ (fun he => hb ((hT b).mpr he))
      (by simpa [relation] using h)
  have h₁ : 0 ∉ T := by simpa [hT] using hu
  have h₂ : v-u ∉ T := by simpa [hT] using hv
  simpa [g] using anchored hd hp ht g hg h₁ (v-u) h₂

end Circle

end EdgeOrders
