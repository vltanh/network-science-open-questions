module

public import StrongCubic.Diagonal

public section
open Finset Function
open StrongCubic
open scoped Classical

namespace StrongCubicChallenge

theorem cancellation {V : Vertices} (f : Pairing V) (h : V.Nonempty) :
    ∑ U ∈ V.powerset, charge (Closed f) U = 0 := by
  exact StrongCubic.cancellation f h

theorem marked {V : Vertices} (f : Pairing V) :
    -(V.card : ℤ) * charge (Closed f) V =
    ∑ U ∈ V.powerset,
      if Source (Closed f) U then (U.card : ℤ) * charge (Closed f) (V \ U) else 0 := by
  exact StrongCubic.marked f

theorem extendSum {V U : Vertices} (h : U ⊆ V) :
    (∑ f : Pairing V, charge (Closed f) U) =
      signed U * extCount (splits V) (merges V) (splits U) (merges U) := by
  exact StrongCubic.extendSum h

theorem blockSum {V U : Vertices} (h : U ⊆ V) :
    (∑ f : Pairing V, if Source (Closed f) U then charge (Closed f) (V \ U) else 0) =
      strong U * signed (V \ U) := by
  exact StrongCubic.blockSum h

theorem sourceRow (V : Vertices) (h : V.Nonempty) :
    (∑ U ∈ V.powerset, signed U *
      extCount (splits V) (merges V) (splits U) (merges U)) = 0 := by
  exact StrongCubic.sourceRow V h

theorem blockRow (V : Vertices) :
    -(V.card : ℤ) * signed V =
    ∑ U ∈ V.powerset, (U.card : ℤ) * strong U * signed (V \ U) := by
  exact StrongCubic.blockRow V

theorem groupLabels (V : Vertices) (g : ℕ → ℕ → ℤ) :
    (∑ U ∈ V.powerset, g (splits U) (merges U)) =
      ∑ u ∈ range (splits V+1), ∑ v ∈ range (merges V+1),
        ways (splits V) (merges V) u v * g u v := by
  exact StrongCubic.groupLabels V g

theorem signedCounts (V : Vertices) : signed V = table (splits V) (merges V) := by
  exact StrongCubic.signedCounts V

theorem strongCounts (V : Vertices) : strong V = count (splits V) (merges V) := by
  exact StrongCubic.strongCounts V

theorem cubic (V : Vertices) {r : ℕ} (hu : splits V = r) (hv : merges V = r) :
    count r r = ((Finset.univ.filter
      (fun f : ↥(heads V) ≃ ↥(tails V) => Source (Closed f.toEmbedding) V)).card : ℤ) := by
  exact StrongCubic.cubic V hu hv

theorem diagonal (V : Vertices) {r : ℕ} (hu : splits V = r) (hv : merges V = r) :
    -(r : ℤ) * table r r =
      ∑ u ∈ range (r+1), ways r r u u * u * count u u * table (r-u) (r-u) := by
  exact StrongCubic.diagonal V hu hv

end StrongCubicChallenge
