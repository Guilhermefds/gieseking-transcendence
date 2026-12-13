import Gieseking.Transcendente

/-!
# Os corolários vizinhos: a constante de Catalan e a independência das duas séries (laboratório, 13/12/2026)

Feito em 13/12/2026 para a nota (preprint) do autor.
O preprint só afirma o que está formalizado; a Catalan está na mesma família do teorema da OpenAI que dá o G
(n = 2 e o caráter χ₋₄ módulo 4, primitivo e ímpar), então ela entra aqui.

**De quem é cada parte.** O teorema geral é da OpenAI (`DirichletOverOne.assembled`, github.com/openai/math, commit
0a7d702). Deste arquivo, do laboratório: o caráter χ₋₄, o índice da Catalan e os corolários.

**O que se prova.**
- `Catalan_transcendental`: a constante de Catalan, K = Σ χ₋₄(n)/n² = 0,9159…, é transcendental.
- `L3_Catalan_independentes`: L(2, χ₋₃) e K são algebricamente independentes sobre ℚ.

Os dois saem de versões condicionais (seção `Condicional`): basta que os valores L(n, χ) sejam algebricamente
independentes sobre **algum** corpo F entre os algébricos e ℂ. O que F1 é, na biblioteca da OpenAI, não importa para
estes corolários.
-/

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate

namespace Catalan

/-- A regra do 4: soma no resto 1, subtrai no resto 3, pula os pares. -/
def chi4 (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- A constante de Catalan, L(2, χ₋₄) = 1 − 1/9 + 1/25 − 1/49 + ⋯ -/
noncomputable def K : ℝ := ∑' n : ℕ, chi4 n / (n : ℝ) ^ 2

lemma abs_chi4 (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4; split_ifs <;> simp

theorem K_converge : Summable fun n : ℕ => chi4 n / (n : ℝ) ^ 2 := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  gcongr
  exact abs_chi4 n

end Catalan

namespace Gieseking

open SerieDoTres

/-! ## O caráter χ₋₄ módulo 4 -/

/-- χ₋₄ como caráter de Dirichlet módulo 4: 1 no resto 1, −1 no resto 3, 0 nos pares. -/
def χ₄ : DirichletCharacter ℂ 4 where
  toFun a := if a = 1 then 1 else if a = 3 then -1 else 0
  map_one' := by simp
  map_mul' a b := by
    have h : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h a with rfl | rfl | rfl | rfl <;> rcases h b with rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true })
  map_nonunit' a ha := by
    have h : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h a with rfl | rfl | rfl | rfl
    · simp (config := { decide := true })
    · exact absurd isUnit_one ha
    · simp (config := { decide := true })
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 4), by decide⟩) ha

lemma χ₄_apply (a : ZMod 4) : χ₄ a = if a = 1 then 1 else if a = 3 then -1 else 0 := rfl

/-- Nos naturais, χ₄ é a regra do 4. -/
lemma χ₄_nat (m : ℕ) : χ₄ (m : ZMod 4) = (Catalan.chi4 m : ℂ) := by
  rw [← ZMod.natCast_mod m 4, χ₄_apply]
  unfold Catalan.chi4
  have h : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases m % 4 <;> simp (config := { decide := true })

lemma χ₄_tres : χ₄ 3 = -1 := by
  rw [χ₄_apply]
  norm_num [show (3 : ZMod 4) ≠ 1 by decide]

lemma χ₄_ne_one : χ₄ ≠ 1 := by
  intro h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 => χ 3) h
  have hu : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 4), by decide⟩
  simp only [χ₄_tres, MulChar.one_apply hu] at h3
  norm_num at h3

/-- χ₄ é primitivo: o condutor divide 4; não é 1 (χ₄ não é trivial) nem 2 (um caráter módulo 2 não separa
os restos 1 e 3, e χ₄ separa). -/
lemma χ₄_primitivo : χ₄.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hd : χ₄.conductor ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨χ₄.conductor_dvd_level, by norm_num⟩
  have e : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [e] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with h | h | h
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h) χ₄_ne_one
  · exfalso
    have hf := χ₄.factorsThrough_conductor
    rw [h] at hf
    obtain ⟨h24, χ₀, hχ⟩ := hf
    have hc : IsCoprime (3 : ℤ) ((4 : ℕ) : ℤ) := ⟨-1, 1, by norm_num⟩
    have h3 := congrArg (fun ψ : DirichletCharacter ℂ 4 => ψ ((3 : ℤ) : ZMod 4)) hχ
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ h24 hc] at h3
    have e4 : ((3 : ℤ) : ZMod 4) = 3 := by decide
    have e2 : ((3 : ℤ) : ZMod 2) = 1 := by decide
    rw [e4, e2, χ₄_tres, map_one] at h3
    norm_num at h3
  · exact h

/-- χ₄ é ímpar: χ₄(−1) = −1 = (−1)^(2−1). -/
lemma χ₄_paridade : χ₄ (-1) = (-1) ^ (2 - 1) := by
  have h : (-1 : ZMod 4) = 3 := by decide
  rw [h, χ₄_tres]
  norm_num

/-! ## A Catalan na família da OpenAI -/

/-- O par (n = 2, χ₋₄) na família `DLIndex`. -/
def indiceDaCatalan : DLIndex where
  n := 2
  N := 4
  χ := χ₄
  two_le := le_rfl
  positive := by norm_num
  prim := χ₄_primitivo
  parity := χ₄_paridade

/-- O valor do índice é a constante de Catalan. -/
lemma valor_da_catalan : indiceDaCatalan.val = (Catalan.K : ℂ) := by
  have h1 : HasSum (fun m : ℕ => χ₄ (m : ZMod 4) / (m : ℂ) ^ 2) indiceDaCatalan.val :=
    indiceDaCatalan.hasSum
  have e : (fun m : ℕ => χ₄ (m : ZMod 4) / (m : ℂ) ^ 2) =
      fun m => ((Catalan.chi4 m / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
    funext m
    rw [χ₄_nat]
    push_cast
    ring
  rw [e] at h1
  have h2 : HasSum (fun m : ℕ => ((Catalan.chi4 m / (m : ℝ) ^ 2 : ℝ) : ℂ)) (Catalan.K : ℂ) :=
    (Complex.hasSum_ofReal).mpr Catalan.K_converge.hasSum
  exact h1.unique h2

/-- Os dois índices, do G e da Catalan, lado a lado. -/
def doisIndices : Fin 2 → DLIndex := ![indiceDoG, indiceDaCatalan]

lemma doisIndices_injetivo : Function.Injective doisIndices := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrArg DLIndex.N h) (by simp [doisIndices, indiceDoG, indiceDaCatalan])
  · exact absurd (congrArg DLIndex.N h) (by simp [doisIndices, indiceDoG, indiceDaCatalan])
  · rfl

/-! ## As versões condicionais: valem para qualquer corpo F entre os algébricos e ℂ -/

section Condicional

variable (F : IntermediateField qbar ℂ) (hF : AlgebraicIndependent F DLIndex.val)
include hF

theorem K_transcendental_de : Transcendental ℤ Catalan.K := by
  have h := hF.transcendental indiceDaCatalan
  rw [valor_da_catalan] at h
  have h' : Transcendental ℤ (algebraMap ℝ ℂ Catalan.K) := h.restrictScalars Int.cast_injective
  exact (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h'

theorem L3_K_independentes_de : AlgebraicIndependent ℚ ![L3, Catalan.K] := by
  have h := (hF.comp doisIndices doisIndices_injetivo).restrictScalars (algebraMap ℚ F).injective
  let f : ℝ →ₐ[ℚ] ℂ := (Complex.ofRealAm).restrictScalars ℚ
  refine AlgebraicIndependent.of_comp f ?_
  have e : (f ∘ ![L3, Catalan.K]) = DLIndex.val ∘ doisIndices := by
    funext i
    fin_cases i
    · simp [f, doisIndices, valor_do_indice]
    · simp [f, doisIndices, valor_da_catalan]
  rw [e]
  exact h

end Condicional

/-! ## Os corolários, pelo teorema da OpenAI -/

/-- **A constante de Catalan é transcendental.** -/
theorem Catalan_transcendental : Transcendental ℤ Catalan.K :=
  K_transcendental_de _ (DirichletOver.all DirichletOverOne.assembled)

/-- **L(2, χ₋₃) e a constante de Catalan são algebricamente independentes sobre ℚ.** -/
theorem L3_Catalan_independentes : AlgebraicIndependent ℚ ![L3, Catalan.K] :=
  L3_K_independentes_de _ (DirichletOver.all DirichletOverOne.assembled)

end Gieseking

#print axioms Gieseking.Catalan_transcendental
#print axioms Gieseking.L3_Catalan_independentes
