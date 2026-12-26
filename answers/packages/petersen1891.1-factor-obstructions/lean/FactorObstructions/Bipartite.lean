module

public import FactorObstructions.Certificate

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d : ℝ}

/-- Every nonempty proper vertex set has an edge to its complement. -/
def Connected (G : Graph V E) := ∀ S : Finset V, S.Nonempty → G.cut S = ∅ → S = univ

/-- A bipartition with all vertices of degree smaller than d in a single part. -/
def OneSided (G : Graph V E) (d : ℝ) :=
  ∃ S, (∀ e, G.crosses S e) ∧ ∀ v, v ∉ S → ((G.star v).card : ℝ) = d

lemma Connected.binary (h : G.Connected) (p : V → ℝ)
    (hp : ∀ e, 1 = p (G.left e) + p (G.right e)) (h₀ : ∃ v, p v = 0) :
    ∀ v, p v = 0 ∨ p v = 1 := by
  let Z := univ.filter fun v => p v = 0 ∨ p v = 1
  have hZ (v) : v ∈ Z ↔ p v = 0 ∨ p v = 1 := by simp [Z]
  obtain ⟨u,hu⟩ := h₀
  have hc : G.cut Z = ∅ := by
    ext e
    simp only [mem_cut,crosses,hZ,notMem_empty,iff_false,not_not]
    constructor <;> rintro (h₁|h₁)
    · right; linarith [hp e]
    · left; linarith [hp e]
    · right; linarith [hp e]
    left; linarith [hp e]
  have he := h Z ⟨u,(hZ _).mpr (.inl hu)⟩ hc
  exact fun v => (hZ v).mp (he.symm ▸ mem_univ v)

lemma OneSided.certificate (h : G.OneSided d) (gl : G.Loopless) (hn : G.NoPairs) :
    ∃ p, G.Certificate d (fun _ => 1) p := by
  obtain ⟨S,hS,hfull⟩ := h
  let p (v : V) : ℝ := if v ∈ S then 0 else 1
  have he (v) : G.paid d p v = p v := by
    by_cases hv : v ∈ S
    · simp [paid,p,hv]
    simp [paid,mem_full,hfull v hv]
  refine ⟨p,(hn.certificate gl).mpr ⟨fun v => by unfold p; split <;> simp,?_⟩⟩
  intro e
  have hc := hS e
  unfold crosses at hc
  simp only [he,p]
  by_cases hl : G.left e ∈ S <;> simp [hl] at hc <;> simp [hl,hc]

/-- In the absence of two-edge cuts, a connected piece with a degree deficit
attains the uniform bound precisely for a bipartition with one full part. -/
theorem bipartite_iff (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (hc : G.Connected) (hn : G.NoPairs)
    (hv : ∃ v, ((G.star v).card : ℝ) < d) :
    G.BaselineOptimal d (fun _ => 1) ↔ G.OneSided d := by
  rw [optimal_iff_certificate gl hg hd h₄]
  refine ⟨?_,fun h => h.certificate gl hn⟩
  rintro ⟨p,hp⟩
  obtain ⟨v,hv⟩ := hv
  have hz : G.paid d p v = 0 := by simp [paid,mem_full,hv.ne]
  have he := ((hn.certificate gl).mp hp).2
  have hb := hc.binary _ he ⟨v,hz⟩
  refine ⟨univ.filter (fun v => G.paid d p v = 0),?_,?_⟩
  · intro e
    have hh : 1 = G.paid d p (G.left e) + G.paid d p (G.right e) := he e
    simp only [crosses,mem_filter,mem_univ,true_and]
    rcases hb (G.left e) with hl|hl <;> rcases hb (G.right e) with hr|hr <;>
      simp [hl,hr] <;> linarith
  intro u hu
  by_contra h
  exact hu (by simp [paid,mem_full,h])

end FactorObstructions.Graph
