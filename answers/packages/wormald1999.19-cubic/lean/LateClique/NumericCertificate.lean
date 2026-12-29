module

public import LateClique.NumericLimit

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace LateClique.Cubic

/-- Integer coefficients for the adjoint barriers, in class order.
The common full polynomial is 14224896000 times the window product.
Only the constant terms depend on the direction of the comparison. -/
def cert (up : Bool) : Row Poly :=
  ⟨(if up then 8068749466421099590 else 8068747515912872730) ::
      [120219172009501572,671892557909832,1669406382000,
       1555848000],
    (if up then 1374360182971330012297 else 1374360181230167919640) ::
      [25856188083223891254,194589763520634972,
       732278055508776,1377944190000,
       1037232000],
    (if up then 453229982200638978117667 else 453229982199307879563077) ::
      [10293753291886604952090,97414376226119753220,
       491672996178116760,1395909702437040,
       2113693596000,1333584000],
    (if up then 302186229780389690716531 else 302186229779445183252360) ::
      [6863120586144073986000,64947566070552841200,
       327799471212259200,930639312489600,
       1409153760000,889056000],
    (if up then 232885578480179938488884392 else 232885578480179294263647592) ::
      [6195750585637693210369785,70642388665408466123280,
       447467210591045455440,1700611838340851520,
       3877906316760000,4912627104000,
       2667168000],
    (if up then 155324230798943596966078860 else 155324230798943386697434436) ::
      [4132026017922012390915000,47109362259580107404400,
       298384331961911176800,1133948060505388800,
       2585584042876800,3275282304000,
       1778112000],
    (if up then 79940324679289893135861542880 else 79940324679289892183983854082) ::
      [2437267258176138198258448000,32509696413413723253019200,
       247787324988192738806400,1180374304338238766400,
       3598610605169126400,6856847067168000,7465699584000,
       3556224000],
    (41195931202788113137088102400000) ::
      [1415886167939566866233241600000,21627869960460186465186816000,
       192712494080906555148288000,1103861000682273141504000,
       4215232894306275072000,10730783429420544000,
       17561018184192000,16764039936000,
       7112448000],
    (21257100500638666378737460838400000) ::
      [812989125062392729250528870400000,13991753235476589948502880256000,
       142695386866668155386890240000,955017264513866051312640000,
       4382782174826584220160000,13967550038193550848000,
       30523052241884160000,43772280975360000,
       37198103040000,14224896000]⟩

lemma degree_check (up : Bool) : short (cert up) := by
  intro e a h
  cases h <;> cases up <;> decide +kernel

lemma top_check (up b : Bool) : test b 6 4 (cert up).full [] = true := by
  cases up <;> cases b <;> decide +kernel

lemma coefficient_check (up : Bool) : comparison up (cert up) := by
  intro e a h
  cases h <;> cases up <;> decide +kernel

lemma lower_tally : 74310320052973 * (start (cert false)).full <
    16 * 10^12 * tally (back false 256 (start (cert false))) := by
  decide +kernel

lemma upper_tally : 16 * 10^12 * tally (back true 256 (start (cert true))) <
    74310320052978 * (start (cert true)).full := by
  decide +kernel

lemma lower_ratio {L : ℝ} {m t : ℕ} (h : 74310320052973 * m < 16 * 10^12 * t)
    (ha : 24 * (t:ℝ) ≤ m * (2^4 * L)) : 74310320052973 / 10^12 < 32/3 * L := by
  have h' : (74310320052973:ℝ) * m < 16 * 10^12 * t := by exact_mod_cast h
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg m)
  linarith

lemma upper_ratio {L : ℝ} {m t : ℕ} (h : 16 * 10^12 * t < 74310320052978 * m)
    (ha : m * (2^4 * L) ≤ 24 * (t:ℝ)) : 32/3 * L < 74310320052978 / 10^12 := by
  have h' : (16:ℝ) * 10^12 * t < 74310320052978 * m := by exact_mod_cast h
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg m)
  linarith

lemma enclosure {L : ℝ}
    (hL : Tendsto (fun j : ℕ => (j:ℝ)^4 * tailProb E E j) atTop (𝓝 L)) :
    74310320052973 / 10^12 < 32/3 * L ∧ 32/3 * L < 74310320052978 / 10^12 := by
  have h (up : Bool) :=
    certificate_bound hL (degree_check up) (top_check up) (coefficient_check up)
  exact ⟨lower_ratio lower_tally (h false),upper_ratio upper_tally (h true)⟩

end LateClique.Cubic
