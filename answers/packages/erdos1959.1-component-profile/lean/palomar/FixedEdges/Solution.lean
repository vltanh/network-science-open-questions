module

public import FixedEdges.Product

public section

open SimpleGraph FixedEdges

namespace FixedEdgesChallenge

open SimpleGraph FixedEdges Filter Topology Real Finset
open scoped Classical

section

variable {I : Type} {k e : I → ℕ} {n : ℕ} {G : SimpleGraph (Fin n)}

theorem count_of_profile (h : profile k e G) :
    Nat.card G.ConnectedComponent = Nat.card I := by
  exact FixedEdges.count_of_profile h

theorem largest_of_profile (h : profile k e G) (b : ℕ) :
    bounded b G ↔ ∀ i, k i ≤ b := by
  exact FixedEdges.largest_of_profile h b

variable [Fintype I]

theorem totals (h : profile k e G) :
    (∑ i, k i) = n ∧ (∑ i, e i) = G.edgeSet.ncard := by
  exact FixedEdges.totals h

theorem surplus (h : profile k e G) :
    G.edgeSet.ncard + Nat.card G.ConnectedComponent =
      n + ∑ i, (e i + 1 - k i) := by
  exact FixedEdges.surplus h

end

section

variable {I : Type} [Fintype I] {n m : ℕ}

theorem profile_count (k e : I → ℕ) (hk : ∀ i, 0 < k i)
    (hn : ∑ i, k i = n) (hm : ∑ i, e i = m) :
    ((graphs n m).filter (profile k e)).card *
        (repeats k e * ∏ i, Nat.factorial (k i)) =
      Nat.factorial n * ∏ i, connectedCount (k i) (e i) := by
  exact FixedEdges.profile_count k e hk hn hm

end

section

variable {n m : ℕ}

theorem graph_count (n m : ℕ) :
    (graphs n m).card = (n.choose 2).choose m := by
  exact FixedEdges.graph_count n m

theorem profile_law {I : Type} [Fintype I] (k e : I → ℕ) (hk : ∀ i, 0 < k i)
    (hn : ∑ i, k i = n) (hm : ∑ i, e i = m) :
    prob n m (profile k e) =
      ((Nat.factorial n * ∏ i, connectedCount (k i) (e i) : ℕ) : ℝ) /
      (((n.choose 2).choose m * (repeats k e * ∏ i, Nat.factorial (k i)) : ℕ) : ℝ) := by
  exact FixedEdges.profile_law k e hk hn hm

end

section

variable {n m : ℕ}

theorem contains_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) (s : Finset (Sym2 (Fin n))) :
    prob n m (fun G => s ⊆ G.edgeFinset) ≤ ((m : ℝ) / n.choose 2) ^ s.card := by
  exact FixedEdges.contains_bound hn hm s

end

section

variable {n m : ℕ}

theorem cycle_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) {b : ℝ}
    (hb : b = n * ((m : ℝ) / n.choose 2)) (hlt : b < 1) :
    prob n m (fun G => ¬G.IsAcyclic) ≤ b^3 / (1-b) := by
  exact FixedEdges.cycle_bound hn hm hb hlt

theorem count_error (hn : 2 ≤ n) (hm : m ≤ n.choose 2) {b : ℝ}
    (hb : b = n * ((m : ℝ) / n.choose 2)) (hlt : b < 1) :
    prob n m (fun G => Nat.card G.ConnectedComponent ≠ n-m) ≤ b^3 / (1-b) := by
  exact FixedEdges.count_error hn hm hb hlt

theorem sparse_count (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n.choose 2)
    (h : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => prob n (m n) (fun G => Nat.card G.ConnectedComponent ≠ n-m n))
      atTop (𝓝 0) := by
  exact FixedEdges.sparse_count m hm h

end

section

variable {n m : ℕ}

theorem matching_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    prob n m (fun G => ¬bounded 2 G) ≤
      4 * ((m : ℝ)^2 / n) / (1 - 1 / (n : ℝ))^2 := by
  exact FixedEdges.matching_bound hn hm

theorem sparse_order (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n.choose 2)
    (h : Tendsto (fun n => (m n : ℝ)^2 / n) atTop (𝓝 0)) :
    Tendsto (fun n => prob n (m n) (fun G => ¬ bounded 2 G)) atTop (𝓝 0) := by
  exact FixedEdges.sparse_order m hm h

end

section

variable {n m : ℕ} {w : SimpleGraph (Fin n) → ℝ}

theorem comparison (hw : ∀ G ∈ graphs n m, 0 ≤ w G) (P : SimpleGraph (Fin n) → Prop) :
    |tilted n m w P - prob n m P| ≤
      (∑ G ∈ graphs n m, |1 - w G|) / (graphs n m).card := by
  exact FixedEdges.comparison hw P

theorem omitted (good : SimpleGraph (Fin n) → Prop) (δ : ℝ) (hd : 0 ≤ δ)
    (hw : ∀ G ∈ graphs n m, 0 ≤ w G)
    (hr : ∀ G ∈ graphs n m, good G → |1 - w G| ≤ δ)
    (ho : ∀ G ∈ graphs n m, ¬good G → w G = 0)
    (P : SimpleGraph (Fin n) → Prop) :
    |tilted n m w P - prob n m P| ≤ δ + prob n m (fun G => ¬ good G) := by
  exact FixedEdges.omitted good δ hd hw hr ho P

theorem uniform_law (m : ℕ → ℕ)
    (w : ∀ n, SimpleGraph (Fin n) → ℝ)
    (good : ∀ n, SimpleGraph (Fin n) → Prop) (δ : ℕ → ℝ) (hd : ∀ n, 0 ≤ δ n)
    (hw : ∀ n G, G ∈ graphs n (m n) → 0 ≤ w n G)
    (hr : ∀ n G, G ∈ graphs n (m n) → good n G → |1 - w n G| ≤ δ n)
    (ho : ∀ n G, G ∈ graphs n (m n) → ¬good n G → w n G = 0)
    (he : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n => prob n (m n) (fun G => ¬ good n G)) atTop (𝓝 0))
    (P : ∀ n, SimpleGraph (Fin n) → Prop) :
    Tendsto (fun n => |tilted n (m n) (w n) (P n) - prob n (m n) (P n)|) atTop (𝓝 0) := by
  exact FixedEdges.uniform_law m w good δ hd hw hr ho he ht P

end

section

variable {q d : ℝ}

theorem saddle_signs (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    0 < 1+q-2*d*q ∧ d*q < 1 ∧ 2 < d*(1+q) := by
  exact FixedEdges.saddle_signs hq hq' hr

theorem saddle_root (hd : 1 < d) :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧ log q = -d*(1-q) := by
  exact FixedEdges.saddle_root hd

end

section

variable {q d : ℝ}

theorem center (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    exponent d (1-q) (d/2*(1-q^2)) q = 0 := by
  exact FixedEdges.center hd hq hq' hr

theorem stationary (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    let a := d*(1+q)
    let f := (1/2 : ℝ)*log ((1-q)/(1+q))
    log (q/(1-q)) + a - d*q - rate a q + a*f = 0 ∧
    log (q^2/((1-q)*(1+q))) + 2*log ((1-q)/q) - 2*f = 0 := by
  exact FixedEdges.stationary hq hq' hr

theorem inverse_entries (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    j₁₁ d q = normalizer d q * v₂₂ d q ∧
    j₁₂ d q = -normalizer d q * v₁₂ d q ∧
    j₂₂ d q = normalizer d q * v₁₁ d q := by
  exact FixedEdges.inverse_entries hd hq hq' hr

theorem determinant (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    0 < normalizer d q ∧
    j₁₁ d q * j₂₂ d q - (j₁₂ d q)^2 = normalizer d q := by
  exact FixedEdges.determinant hd hq hq' hr

theorem definite (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q))
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < j₁₁ d q * x^2 + 2*j₁₂ d q*x*y + j₂₂ d q * y^2 := by
  exact FixedEdges.definite hd hq hq' hr x y hne

theorem prefactor (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    let a := d*(1+q)
    let t := d*q
    let y := d/2*(1-q^2)
    let h := fun z : ℝ => z/2 + z^2/4
    (2*a*q+a^2*q)/(2*(1+q)) + h d - h a - h t = 0 ∧
    (d/2)/((1-q)*q*y*(d/2-y)) * (1+q-a*q)^2/((1+q)^2-2*a*q) = normalizer d q := by
  exact FixedEdges.prefactor hd hq hq' hr

end

section

variable {n K H : ℕ} {α δ : ℝ} {r : ℕ × ℕ → ℝ} {G : SimpleGraph (Fin n)}

theorem weight_of_profile {I : Type} [Fintype I] {k e : I → ℕ}
    (hp : profile k e G) (h : retained K H G) (r : ℕ × ℕ → ℝ) :
    weight K H r G = ∏ i, r (k i,e i) := by
  exact FixedEdges.weight_of_profile hp h r

theorem retained_error (h : retained K H G) (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (hr : controlled K H r α δ) :
    |1 - weight K H r G| ≤ exp (α*H + δ) - 1 := by
  exact FixedEdges.retained_error h ha hd hr

theorem cutoff_error (ha : 0 ≤ α) (hd : 0 ≤ δ) (hr : controlled K H r α δ)
    (P : SimpleGraph (Fin n) → Prop) (m : ℕ) :
    |tilted n m (weight K H r) P - prob n m P| ≤
      exp (α*H + δ) - 1 + prob n m (fun G => ¬retained K H G) := by
  exact FixedEdges.cutoff_error ha hd hr P m

theorem cutoff_limit (m K H : ℕ → ℕ) (r : ℕ → ℕ × ℕ → ℝ) (α δ : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ α n) (hd : ∀ n, 0 ≤ δ n)
    (hr : ∀ n, controlled (K n) (H n) (r n) (α n) (δ n))
    (he : Tendsto (fun n => α n * H n + δ n) atTop (𝓝 0))
    (ho : Tendsto (fun n => prob n (m n) (fun G => ¬retained (K n) (H n) G)) atTop (𝓝 0))
    (P : ∀ n, SimpleGraph (Fin n) → Prop) :
    Tendsto (fun n => |tilted n (m n) (weight (K n) (H n) (r n)) (P n) -
      prob n (m n) (P n)|) atTop (𝓝 0) := by
  exact FixedEdges.cutoff_limit m K H r α δ ha hd hr he ho P

end

end FixedEdgesChallenge
