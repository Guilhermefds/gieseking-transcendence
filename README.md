# Strong evidence that Gieseking's constant is transcendental (Lean 4)

Guilherme Ferreira da Silva, plano de inflexão (independent), 13 December 2026.

## Status: not an established theorem

This repository does **not** claim that the transcendence of Gieseking's constant is proved in the usual mathematical sense. It contains a machine-checked Lean 4 derivation of that statement from a theorem in OpenAI's Lean library. That theorem has a formal proof that compiles. But no human-readable proof of it has been published, and no mathematician has checked it. What follows is **strong evidence** that Gieseking's constant is transcendental. It is not a result accepted by the mathematical community.

Gieseking's constant is G = Cl₂(π/3) = (3√3/4) L(2, χ₋₃) = 1.0149416064…, the volume of the regular ideal tetrahedron in hyperbolic space and of the Gieseking manifold.

## The evidence

- **A formal proof of the underlying theorem exists.** OpenAI's Lean library ([github.com/openai/math](https://github.com/openai/math), commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, 12 December 2026) contains the theorem `DirichletOverOne.assembled`. It says that the Dirichlet L-values L(n, χ), for n ≥ 2 and χ primitive with χ(−1) = (−1)^(n−1), are algebraically independent over a field F₁ with ℚ̄ ⊆ F₁ ⊆ ℂ. L(2, χ₋₃) is one of these values. OpenAI's library does not mention Gieseking's constant.
- **That proof compiles outside OpenAI, in three independent builds:**
  - this repository: a rented Google Cloud machine, with only the part of the library the proof needs;
  - Carlo Perassi ([openai-schanuel-build-check](https://github.com/carlok/openai-schanuel-build-check));
  - Andrew Sutherland, MIT ([math.mit.edu/~drew/schanuel](https://math.mit.edu/~drew/schanuel)). This is the strongest check. He rechecked OpenAI's Schanuel challenges with several independent kernels, on a set of modules that contains every OpenAI module used here.
- **Our three corollaries depend only on the three standard axioms** of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no other axiom.
- **The statements use only Mathlib definitions and explicit series.** To read them, one does not need OpenAI's definitions.

## What could still be wrong

- **The mathematics of OpenAI's theorem has not been reviewed by anyone outside OpenAI.** A formal proof that compiles is strong evidence, not a substitute for that review.
- A formal proof is only as reliable as Lean's kernel and toolchain. Independent kernels, such as those in Sutherland's check, make an undetected kernel error unlikely, but not impossible.
- Our build checks that the released source of this part of the library is complete, compiles, and depends only on the standard axioms. It is not an independent proof of OpenAI's theorem.

## The output of `#print axioms` (`logs/final.log`)

```
'Gieseking.G_transcendental' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gieseking.Catalan_transcendental' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gieseking.L3_Catalan_independentes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The build used Lean v4.34.1 (the toolchain of OpenAI's library) and the official Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (the version OpenAI's library pins). None of the patches in OpenAI's `lean/patches` folder was applied: the proof needs only Mathlib.

## What the Lean files derive from OpenAI's theorem

| Lean theorem | statement | file |
|---|---|---|
| `Gieseking.G_transcendental` | `Transcendental ℤ G`, where `G = 3 * √3 / 4 * ∑' n, chi3 n / n ^ 2` | `lean/Gieseking/Transcendente.lean` |
| `Gieseking.Catalan_transcendental` | `Transcendental ℤ Catalan.K`, where `K = ∑' n, chi4 n / n ^ 2` | `lean/Gieseking/Corolarios.lean` |
| `Gieseking.L3_Catalan_independentes` | `AlgebraicIndependent ℚ ![L3, Catalan.K]` | `lean/Gieseking/Corolarios.lean` |

`chi3 n` is 1, −1, 0 for n ≡ 1, 2, 0 (mod 3). `chi4 n` is 1 for n ≡ 1 (mod 4), −1 for n ≡ 3 (mod 4), and 0 for n even. The file `Corolarios.lean` also proves conditional versions (`K_transcendental_de`, `L3_K_independentes_de`). They assume only that the Dirichlet L-values are algebraically independent over *some* intermediate field between the algebraic numbers and ℂ. The identity Cl₂(π/3) = (3√3/4) L(2, χ₋₃) is formalized as `G_e_Clausen` in [gieseking-lean](https://github.com/Guilhermefds/gieseking-lean).

Catalan's constant is OpenAI's case, not ours. Their library already names it (`DLIndex.catalan`, in `MixedTate/Dirichlet/Index.lean`). Its theorem `DirichletBounds.assembled` (`Proofs/JointPeriods.lean`) gives a transcendence measure for Catalan's constant and for every value of the family. Our `Catalan_transcendental` derives the transcendence of K by the same route as for G.

## Contents

- `lean/`: the Lean project.
  - `Gieseking/Transcendente.lean` and `Gieseking/Corolarios.lean`: our files.
  - `OAIG/Montagem.lean`: 23 "assembled" theorems of OpenAI's library, copied verbatim from `Proofs/CommonPeriodFields.lean` and `Proofs/PeriodsAndApproximation.lean`. Those two files import far more than this proof needs. The file is generated by `scripts/extrair.py`.
  - `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`.
- `scripts/`:
  - `extrair.py`: from a checkout of openai/math, copies only the modules the proof imports (3,274 modules) and writes the Lean project.
  - `rodar-linux.sh`: installs Lean (elan), clones openai/math at the pinned commit (sparse), extracts, downloads the Mathlib cache and builds.
  - `retomar-linux.sh`: resumes the build with fewer parallel jobs (2, then 1), so that the largest modules get the memory they need.
- `data/fecho.txt`: the 3,274 extracted modules. `data/cadeia.txt`: the 291 assembled theorems on the way to `DirichletOverOne.assembled`.
- `logs/`:
  - `build.log`: the build of the whole chain (13 December 2026), including the passes with fewer parallel jobs. It ends with `Build completed successfully (8597 jobs)`.
  - `final.log`: after that build, the two files of this repository were changed only in their header comments and rebuilt. This is that rebuild, with the three axiom lines above, for exactly the files published here.
  - `corolarios.log`: the first build of `Corolarios.lean`.
- `SHA256SUMS.txt`: hashes of every file.
- File names and comments in the code are in Portuguese, the working language of the project.

## How to rebuild

You need a Linux machine with **more than 128 GB of memory**. One module, `OAI/NumberTheory/Transcendence/Deep/Absolute/PPOmegaAction.lean`, needed about 150 GB with two parallel jobs (sampled). Perassi measured a peak of 177 GB on the same module.

```
cp lean/Gieseking/Transcendente.lean lean/Gieseking/Corolarios.lean scripts/
cd scripts
nohup bash rodar-linux.sh > rodar.log 2>&1 &       # up to 12 parallel jobs
# if a module runs out of memory, resume with fewer parallel jobs:
nohup bash retomar-linux.sh > retomar.log 2>&1 &
```

The log goes to `~/lean-g/build.log`. It ends with `saida=0` and the three `#print axioms` lines.

## Licences

Our code is under the MIT licence (`LICENSE`). `lean/OAIG/Montagem.lean` contains code from OpenAI's library, under its Apache License 2.0 (`LICENSE-OpenAI`). Every other module of OpenAI's library is downloaded by the scripts from github.com/openai/math at the pinned commit.

## Use of AI tools

The goal, the transcendence of Gieseking's constant, is the author's. AI agents (Claude, Anthropic, through Claude Code) worked under the author's direction. They noticed that OpenAI's theorem contains the case of Gieseking's constant. They wrote the corollaries, the Lean proofs and the extraction and build scripts, and they ran the build. The general theorem and its formal proof are OpenAI's. No human specialist has checked this work yet.
