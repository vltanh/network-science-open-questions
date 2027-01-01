module

public import CliqueSubdivisions.ArrivalProfiles
public import CliqueSubdivisions.Insertion

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {m n : ℕ} {D : Fin (m+1) → ℕ} {t : Fin (m+1) → ℝ}
  {S : Fin (m+1) → EdgeSet n} {i j : Fin (m+1)} {A : Finset (Fin n)}

def track (D : Fin (m+1) → ℕ) (S : Fin (m+1) → EdgeSet n) (j i : Fin (m+1)) :=
  insertTrack (D j) i (active S j) (avoid D S j) (clash S j)

/-- An event evaluated after increasing the counts from observation i onward. -/
def prior (D : Fin (m+1) → ℕ) (j : Fin (m+1)) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (i : Fin (m+1)) (z : Fin (m+1) → ℕ) :=
  z j = b ∧ E (truncate D (D j) z + jumpAt D i)

def marked (n : ℕ) (D : Fin (m+1) → ℕ) (j : Fin (m+1)) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (S : Fin (m+1) → EdgeSet (n+1)) :=
  counts D S j = b+1 ∧ E (truncate D (D j) (counts D S)) ∧
    Fin.last n ∈ qualified (host (S j)) (D j)

lemma track_unique {k : Fin (m+1)} (hi : track D S j i A) (hk : track D S j k A) : i = k :=
  le_antisymm ((hi k).1.mp ((hk k).1.mpr le_rfl)) ((hk i).1.mp ((hi i).1.mpr le_rfl))

lemma bad_in_cyclic (T : EdgeSet n) : badContact T ⊆ cyc T := by
  intro v hv
  obtain ⟨r,hr,hc⟩ := (mem_filter.mp hv).2
  exact (Cyclic.cyc_iff T v).mpr ⟨r,(mem_filter.mp hr).1,hc⟩

lemma track_effect (hD : ∀ l, 4 ≤ D l) (hi : i ∈ group D j) (ha : track D S j i A)
    (l : Fin (m+1)) (hl : l ≤ j) :
    (Fin.last n ∈ qualified (host (attachVertex (S l) A)) (D l) ↔
      D i = D l ∧ i ≤ l) ∧
    counts D (fun k => attachVertex (S k) A) l = counts D S l + jumpAt D i l := by
  have hij := (mem_filter.mp hi).2
  obtain ⟨hcnt,hdis,hpair⟩ := ha l
  simp only [avoid,active,clash,min_eq_left hl] at hcnt hdis hpair
  have hbad : Disjoint A (badContact (S l)) := by
    split at hdis
    · exact hdis
    · exact Disjoint.mono_right (bad_in_cyclic _) hdis
  obtain ⟨h1,h2⟩ := contact_supply (S l) A (D l) (hD l)
    (fun _ hx => disjoint_left.mp hbad hx) (fun _ hx _ hy hxy => hpair hx hy hxy)
  have he : D l ≤ (A ∩ cyc (S l)).card ↔ D i = D l ∧ i ≤ l := by
    by_cases he : D l = D j
    · simp only [he,hij,true_and]
      exact hcnt
    rw [ite_eq_right he] at hdis
    rw [disjoint_iff_inter_eq_empty.mp hdis,card_empty]
    have := hD l
    omega
  refine ⟨h1.trans he,?_⟩
  simp only [counts,jumpAt,h2,he]

lemma mark_of_track (h : Schedule D t) (hj : Last D j) (hi : i ∈ group D j)
    (ha : track D S j i A) {b : ℕ} {E : (Fin (m+1) → ℕ) → Prop}
    (hp : prior D j b E i (counts D S)) :
    marked n D j b E (fun k => attachVertex (S k) A) := by
  have hji := (mem_filter.mp hi).2
  have hij := hj i hji
  have he := track_effect h.valid hi ha
  refine ⟨?_,?_,(he j le_rfl).1.mpr ⟨hji,hij⟩⟩
  · rw [(he j le_rfl).2,hp.1]
    simp [jumpAt, hji,hij]
  have hh : truncate D (D j) (counts D (fun k => attachVertex (S k) A)) =
      truncate D (D j) (counts D S) + jumpAt D i := by
    ext l
    by_cases hl : l ≤ j
    · simp only [truncate,h.order hl,↓reduceIte,Pi.add_apply,(he l hl).2]
    have hlt : D j < D l := lt_of_le_of_ne (h.order (le_of_not_ge hl))
      (fun eq => hl (hj l eq.symm))
    simp [truncate, hlt.not_ge, jumpAt,hji,hlt.ne]
  rw [hh]
  exact hp.2

end Arrival
end CliqueSubdivisions
