import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Challenge file: Gieseking's constant and Catalan's constant are transcendental

Repository: https://github.com/Guilhermefds/gieseking-transcendence

This file imports only Mathlib. It contains, verbatim and under the same names and namespaces, the definitions
used in the statements of the three main theorems (`SerieDoTres.chi3`, `SerieDoTres.L3`, `SerieDoTres.G`,
copied from `lean/Gieseking/Transcendente.lean`, and `Catalan.chi4`, `Catalan.K`, copied from
`lean/Gieseking/Corolarios.lean`), and the three statements themselves with `sorry`. The `sorry`s are on purpose:
this is the question sheet. The comparator (https://github.com/leanprover/comparator), configured by
`comparator.json`, checks that the theorems proved in the project (`Solution.lean`, which imports
`Gieseking.Corolarios`) have exactly these statements, that their proofs use no axioms besides propext,
Quot.sound and Classical.choice, and that the Lean kernel accepts every declaration they depend on.

What the statements say:
* `chi3 n` is 1 if n ≡ 1 (mod 3), −1 if n ≡ 2 (mod 3) and 0 if 3 divides n: the character χ₋₃, with real values.
* `L3` is `∑' n, chi3 n / n ^ 2`, that is, L(2, χ₋₃) = 1 − 1/2² + 1/4² − 1/5² + 1/7² − ⋯ = 0.7813024128…
  (`∑'` is Mathlib's `tsum`; the series converges absolutely, so `∑'` is its sum; the term n = 0 is 0).
* `G` is (3√3/4)·L3 = 1.0149416064…, Gieseking's constant. That G = Cl₂(π/3) is not part of this challenge;
  it is proved as `G_e_Clausen` in https://github.com/Guilhermefds/gieseking-lean.
* `chi4 n` is 1 if n ≡ 1 (mod 4), −1 if n ≡ 3 (mod 4) and 0 if n is even: the character χ₋₄, with real values.
* `Catalan.K` is `∑' n, chi4 n / n ^ 2` = 1 − 1/3² + 1/5² − 1/7² + ⋯ = 0.9159655941…, Catalan's constant.
* `Transcendental ℤ x` means that x is not a root of any nonzero polynomial with integer coefficients.
* `AlgebraicIndependent ℚ ![L3, Catalan.K]` means that P(L3, K) ≠ 0 for every nonzero polynomial P in two
  variables with rational coefficients.

The three theorems are corollaries of the theorem `DirichletOverOne.assembled` of OpenAI's Lean library
(https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1). The solution environment
contains the part of that library that the proofs use, and the comparator replays all of it in the kernel.
What the comparator cannot check is that these Lean definitions mean what the text above says.
-/

namespace SerieDoTres

/-- A regra do 3. -/
def chi3 (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- A série que ninguém sabia classificar: L(2, χ₋₃). -/
noncomputable def L3 : ℝ := ∑' n : ℕ, chi3 n / (n : ℝ) ^ 2

/-- A constante de Gieseking. -/
noncomputable def G : ℝ := 3 * √3 / 4 * L3

end SerieDoTres

namespace Catalan

/-- A regra do 4: soma no resto 1, subtrai no resto 3, pula os pares. -/
def chi4 (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- A constante de Catalan, L(2, χ₋₄) = 1 − 1/9 + 1/25 − 1/49 + ⋯ -/
noncomputable def K : ℝ := ∑' n : ℕ, chi4 n / (n : ℝ) ^ 2

end Catalan

namespace Gieseking

open SerieDoTres

/-- Gieseking's constant is transcendental. -/
theorem G_transcendental : Transcendental ℤ G := sorry

/-- Catalan's constant is transcendental. -/
theorem Catalan_transcendental : Transcendental ℤ Catalan.K := sorry

/-- L(2, χ₋₃) and Catalan's constant are algebraically independent over ℚ. -/
theorem L3_Catalan_independentes : AlgebraicIndependent ℚ ![L3, Catalan.K] := sorry

end Gieseking
