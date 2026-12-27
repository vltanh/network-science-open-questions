module

public import BalancedExchange.LinkedPairs

@[expose] public section
open Finset
namespace BalancedExchange

variable {m p t h : ℕ}

def bandIndex (hm : 0 < m) (t : ℕ) (a : Fin p) : Fin m :=
  ⟨(t*p + a.val) % m, Nat.mod_lt _ hm⟩

def band (hm : 0 < m) (p t : ℕ) : Finset (Fin m) :=
  univ.image (bandIndex (p := p) hm t)

theorem modular_unique {u a b : ℕ} (ha : a < m) (hb : b < m)
    (eq : (u+a) % m = (u+b) % m) : a = b := by
  rw [Nat.add_mod_eq_sub, Nat.add_mod_eq_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at eq
  have small : u % m < m := Nat.mod_lt _ (by omega)
  split_ifs at eq <;> omega

theorem band_inj {hm : 0 < m} (cap : 2*p ≤ m) (t : ℕ) :
    Function.Injective (bandIndex (p := p) hm t) := by
  intro a b eq
  apply Fin.ext
  exact modular_unique (u := t*p) (m := m) (by omega) (by omega) (congrArg Fin.val eq)

theorem band_size {hm : 0 < m} (cap : 2*p ≤ m) (t : ℕ) :
    #(band hm p t) = p := by
  rw [band, card_image_of_injective _ (band_inj cap _), card_fin]

theorem band_disjoint {hm : 0 < m} (cap : 2*p ≤ m) (t : ℕ) :
    Disjoint (band hm p t) (band hm p (t+1)) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨a, _, rfl⟩ := mem_image.mp hi
  obtain ⟨b, _, eq⟩ := mem_image.mp hj
  have h : ((t+1)*p + b.val) % m = (t*p + a.val) % m := congrArg Fin.val eq
  rw [Nat.succ_mul, Nat.add_assoc] at h
  have := modular_unique (by omega) (by omega) h
  omega

def initialIndex (m h p : ℕ) (a : Fin (min m (h*p))) : Fin m := ⟨a.val, by omega⟩

theorem band_cover {hm : 0 < m} (hp : 0 < p) (a : Fin (min m (h*p))) :
    ∃ t < h, initialIndex m h p a ∈ band hm p t := by
  refine ⟨a.val / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega), ?_⟩
  refine mem_image.mpr ⟨⟨a.val % p, Nat.mod_lt _ hp⟩, mem_univ _, ?_⟩
  apply Fin.ext
  dsimp only [initialIndex, bandIndex]
  rw [Nat.mul_comm, Nat.div_add_mod, Nat.mod_eq_of_lt (by omega)]

end BalancedExchange
