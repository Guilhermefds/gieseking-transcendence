import OAIG.Montagem
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Algebraic.Integral

/-!
# A constante de Gieseking é transcendental (laboratório, 12/12/2026)

Objetivo do autor (12/12/2026): provar que G é transcendental, usando da biblioteca da OpenAI só o que for preciso.

**De quem é cada parte.**
- O teorema geral é da OpenAI (github.com/openai/math, commit 0a7d702, 12/12/2026): `DirichletOverOne.assembled`
  diz que todos os L(n, χ) com n ≥ 2, χ primitivo e χ(−1) = (−1)^(n−1) são algebricamente independentes sobre o corpo
  dos períodos de 1-motivos. Ele não está em nenhum paper deles nem nos desafios do Comparator, e eles nunca o
  aplicaram ao G.
- Deste arquivo, do laboratório: ver que o G cai na família (o caráter χ₋₃ módulo 3 é primitivo e ímpar, e o valor
  dele em 2 é a nossa série `L3`) e escrever o corolário.
- As definições de `chi3`, `L3` e `G` e o lema `G_transcendental_iff` são cópia, sem mudança, de
  `lean/plano/Plano/SerieDoTres.lean` (7/12/2026). Lá, `G_e_Clausen` liga esse G a Cl₂(π/3), o volume da variedade
  de Gieseking.

**O que se usa da OpenAI:** só a cadeia que prova `DirichletOverOne.assembled`, extraída por
`lean/g-transcendente/extrair.py` (3.274 arquivos deles e o arquivo de montagem `OAIG/Montagem.lean`). Por fora,
só o Mathlib.
-/

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate

namespace SerieDoTres

/-- A regra do 3. -/
def chi3 (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- A série que ninguém sabia classificar: L(2, χ₋₃). -/
noncomputable def L3 : ℝ := ∑' n : ℕ, chi3 n / (n : ℝ) ^ 2

/-- A constante de Gieseking. -/
noncomputable def G : ℝ := 3 * √3 / 4 * L3

lemma abs_chi3 (n : ℕ) : |chi3 n| ≤ 1 := by
  unfold chi3; split_ifs <;> simp

/-- A série converge (pelos termos, que não passam de 1/n²). -/
theorem L3_converge : Summable fun n : ℕ => chi3 n / (n : ℝ) ^ 2 := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  gcongr
  exact abs_chi3 n

lemma sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma fator_algebrico : IsAlgebraic ℤ (3 * √3 / 4 : ℝ) := by
  have h3 : IsAlgebraic ℤ (3 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 3
  have h4 : IsAlgebraic ℤ (4 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 4
  have hs : IsAlgebraic ℤ (√3 : ℝ) := IsAlgebraic.of_pow two_pos (by rw [sqrt3_sq]; exact h3)
  rw [div_eq_mul_inv]
  exact (h3.mul hs).mul h4.inv

/-- **G é transcendental se e só se a série do 3 é.** -/
theorem G_transcendental_iff : Transcendental ℤ G ↔ Transcendental ℤ L3 := by
  constructor
  · intro hG hL
    exact hG (fator_algebrico.mul hL)
  · intro hL hG
    apply hL
    have h0 : (3 * √3 / 4 : ℝ) ≠ 0 := by positivity
    have e : L3 = (3 * √3 / 4)⁻¹ * G := by rw [G, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    rw [e]
    exact fator_algebrico.inv.mul hG

end SerieDoTres

namespace Gieseking

open SerieDoTres

/-! ## O caráter χ₋₃ módulo 3 -/

/-- χ₋₃ como caráter de Dirichlet módulo 3: 1 no resto 1, −1 no resto 2, 0 nos múltiplos de 3. -/
def χ₃ : DirichletCharacter ℂ 3 where
  toFun a := if a = 1 then 1 else if a = 2 then -1 else 0
  map_one' := by simp
  map_mul' a b := by
    have h : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h a with rfl | rfl | rfl <;> rcases h b with rfl | rfl | rfl <;> simp (config := { decide := true })
  map_nonunit' a ha := by
    have h : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h a with rfl | rfl | rfl
    · simp (config := { decide := true })
    · exact absurd isUnit_one ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨(2 : ZMod 3), by decide⟩) ha

lemma χ₃_apply (a : ZMod 3) : χ₃ a = if a = 1 then 1 else if a = 2 then -1 else 0 := rfl

/-- Nos naturais, χ₃ é a regra do 3 do laboratório. -/
lemma χ₃_nat (m : ℕ) : χ₃ (m : ZMod 3) = (chi3 m : ℂ) := by
  rw [← ZMod.natCast_mod m 3, χ₃_apply]
  unfold chi3
  have h : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases m % 3 <;> simp (config := { decide := true })

lemma χ₃_ne_one : χ₃ ≠ 1 := by
  intro h
  have h2 := congrArg (fun χ : DirichletCharacter ℂ 3 => χ 2) h
  have hu : IsUnit (2 : ZMod 3) := isUnit_iff_exists_inv.mpr ⟨(2 : ZMod 3), by decide⟩
  simp only [χ₃_apply, MulChar.one_apply hu] at h2
  norm_num [show (2 : ZMod 3) ≠ 1 by decide] at h2

/-- χ₃ é primitivo: o condutor divide 3, que é primo, e não é 1 porque χ₃ não é o caráter trivial. -/
lemma χ₃_primitivo : χ₃.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases Nat.prime_three.eq_one_or_self_of_dvd _ χ₃.conductor_dvd_level with h | h
  · have : NeZero 3 := ⟨by norm_num⟩
    exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h) χ₃_ne_one
  · exact h

/-- χ₃ é ímpar: χ₃(−1) = −1 = (−1)^(2−1). -/
lemma χ₃_paridade : χ₃ (-1) = (-1) ^ (2 - 1) := by
  have h : (-1 : ZMod 3) = 2 := by decide
  rw [h, χ₃_apply]
  norm_num [show (2 : ZMod 3) ≠ 1 by decide]

/-! ## O G na família da OpenAI -/

/-- O par (n = 2, χ₋₃) na família `DLIndex` da OpenAI. -/
def indiceDoG : DLIndex where
  n := 2
  N := 3
  χ := χ₃
  two_le := le_rfl
  positive := by norm_num
  prim := χ₃_primitivo
  parity := χ₃_paridade

/-- O valor do índice é a nossa série: `LSeries χ₋₃ 2 = L3`. -/
lemma valor_do_indice : indiceDoG.val = (L3 : ℂ) := by
  have h1 : HasSum (fun m : ℕ => χ₃ (m : ZMod 3) / (m : ℂ) ^ 2) indiceDoG.val := indiceDoG.hasSum
  have e : (fun m : ℕ => χ₃ (m : ZMod 3) / (m : ℂ) ^ 2) = fun m => ((chi3 m / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
    funext m
    rw [χ₃_nat]
    push_cast
    ring
  rw [e] at h1
  have h2 : HasSum (fun m : ℕ => ((chi3 m / (m : ℝ) ^ 2 : ℝ) : ℂ)) (L3 : ℂ) :=
    (Complex.hasSum_ofReal).mpr L3_converge.hasSum
  exact h1.unique h2

/-! ## O teorema -/

/-- A série do 3, vista em ℂ, é transcendental: é o caso (2, χ₋₃) do teorema da OpenAI. -/
theorem L3_transcendental_em_C : Transcendental ℤ (L3 : ℂ) := by
  have h := (DirichletOver.all DirichletOverOne.assembled).transcendental indiceDoG
  rw [valor_do_indice] at h
  exact h.restrictScalars Int.cast_injective

/-- **A série do 3, L(2, χ₋₃), é transcendental.** -/
theorem L3_transcendental : Transcendental ℤ L3 := by
  have h : Transcendental ℤ (algebraMap ℝ ℂ L3) := L3_transcendental_em_C
  exact (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h

/-- **A constante de Gieseking é transcendental.** -/
theorem G_transcendental : Transcendental ℤ G :=
  G_transcendental_iff.mpr L3_transcendental

end Gieseking

#print axioms Gieseking.G_transcendental
