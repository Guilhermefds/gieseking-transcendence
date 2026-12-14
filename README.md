# Strong evidence that Gieseking's constant is transcendental (Lean 4)

Guilherme Ferreira da Silva, plano de inflexão (independent), 13 December 2026.

The note that accompanies this repository, *The transcendence of Gieseking's constant in OpenAI's Lean library: a formal corollary and an extraction*, is on Zenodo (14 December 2026): [doi:10.5281/zenodo.25165688](https://doi.org/10.5281/zenodo.25165688).

## Status: not an established theorem

This repository does **not** claim that the transcendence of Gieseking's constant is proved in the usual mathematical sense. It contains a machine-checked Lean 4 derivation of that statement from a theorem in OpenAI's Lean library. That theorem has a formal proof that compiles. But no human-readable proof of it has been published, and, to our knowledge, no mathematician outside OpenAI has checked it. What follows is **strong evidence** that Gieseking's constant is transcendental. It is not a result accepted by the mathematical community.

Gieseking's constant is G = Cl₂(π/3) = (3√3/4) L(2, χ₋₃) = 1.0149416064…, the volume of the regular ideal tetrahedron in hyperbolic space and of the Gieseking manifold.

## The evidence

- **A formal proof of the underlying theorem exists.** OpenAI's Lean library ([github.com/openai/math](https://github.com/openai/math), commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, 12 December 2026) contains the theorem `DirichletOverOne.assembled`. It says that the Dirichlet L-values L(n, χ), for n ≥ 2 and χ primitive with χ(−1) = (−1)^(n−1), are algebraically independent over a field F₁ with ℚ̄ ⊆ F₁ ⊆ ℂ. L(2, χ₋₃) is one of these values. OpenAI's library does not mention Gieseking's constant.
- **That proof compiles outside OpenAI, in three builds by different people, on different machines and with their own scripts (the same Lean toolchain and Mathlib):**
  - this repository: a rented Google Cloud machine, with only the part of the library the proof needs;
  - Carlo Perassi ([openai-schanuel-build-check](https://github.com/carlok/openai-schanuel-build-check));
  - Andrew Sutherland, MIT ([math.mit.edu/~drew/schanuel](https://math.mit.edu/~drew/schanuel)). This is the strongest check. His build of 5,993 modules contains every OpenAI module used here, and he reports that a replay of all their declarations with lean4lean, a second implementation of Lean's kernel, passed. His checks with several kernels concern OpenAI's Schanuel challenges, whose proofs do not use the theorem we use.
- **Our three corollaries depend only on the three standard axioms** of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no other axiom.
- **The statements use only Mathlib definitions and explicit series.** To read them, one does not need OpenAI's definitions.

## What could still be wrong

- **To our knowledge, the mathematics of OpenAI's theorem has not been reviewed by anyone outside OpenAI.** A formal proof that compiles is strong evidence, not a substitute for that review.
- A formal proof is only as reliable as Lean's kernel and toolchain. A second kernel, lean4lean, passed on Sutherland's build of this part, as he reports; this makes an undetected kernel error unlikely, but not impossible. Our own build was checked only by Lean's kernel.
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

## The Comparator challenge (`comparator/`)

`comparator/Challenge.lean` imports only Mathlib. It states the three theorems with `sorry` and copies verbatim the definitions they use. `comparator/Solution.lean` imports our files, and `comparator/comparator.json` lists the three theorems and the permitted axioms (`propext`, `Quot.sound`, `Classical.choice`). The [Comparator](https://github.com/leanprover/comparator) checks that the proved theorems have exactly these statements, and replays in the kernel the declarations they depend on. Our first run started on 13 December 2026, on one core, with the standalone comparator for Lean v4.34.1. It had not finished after about 19 hours, when the machine was stopped. The run will be repeated, and its result will be added here.

## Contents

- `lean/`: the Lean project.
  - `Gieseking/Transcendente.lean` and `Gieseking/Corolarios.lean`: our files.
  - `OAIG/Montagem.lean`: 23 "assembled" theorems of OpenAI's library, copied verbatim from `Proofs/CommonPeriodFields.lean` and `Proofs/PeriodsAndApproximation.lean`. Those two files would import 390 further modules that this proof does not need. The file is generated by `scripts/extrair.py`.
  - `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`.
- `scripts/`:
  - `extrair.py`: from a checkout of openai/math, copies only the modules the proof imports (3,274 modules) and writes the Lean project.
  - `rodar-linux.sh`: installs Lean (elan), clones openai/math at the pinned commit (sparse), extracts, downloads the Mathlib cache and builds.
  - `retomar-linux.sh`: resumes the build with `LEAN_NUM_THREADS=2`, then 1, so that the largest modules get the memory they need.
- `data/fecho.txt`: the 3,274 extracted modules. `data/blobs.txt`: the git blob SHA-1 of each of them at the pinned commit, as `git ls-tree` gives it; `git hash-object` on a file downloaded from GitHub gives the same SHA-1. `data/cadeia.txt`: the 291 assembled theorems on the way to `DirichletOverOne.assembled`.
- `logs/`:
  - `build.log`: the build of the whole chain (13 December 2026), including the resumed passes with `LEAN_NUM_THREADS=2`. Its last lines are `Build completed successfully (8597 jobs).`, `saida=0` and the end time.
  - `final.log`: after that build, the two files of this repository were changed only in their header comments and rebuilt. This is that rebuild, with the three axiom lines above, for exactly the files published here.
  - `corolarios.log`: the first build of `Corolarios.lean`.
  - `memoria.txt`: ten readings of `ps` of the resident memory of the Lean process that compiled `PPOmegaAction.lean` (see "How to rebuild").
- `SHA256SUMS.txt`: hashes of every file.
- File names and comments in the code are in Portuguese, the working language of the project.

## How to rebuild

You need a Linux machine with **more than 128 GiB of memory** (1 GiB = 2^30 bytes; we used 256 GiB). One module, `OAI/NumberTheory/Transcendence/Deep/Absolute/PPOmegaAction.lean`, compiled alone with `LEAN_NUM_THREADS=2`, reached 147.7 GiB of resident memory at the highest of ten readings with `ps` (`logs/memoria.txt`; the readings are sparse, so the true peak may be higher). With `LEAN_NUM_THREADS=4`, Perassi recorded, once a minute, a peak of 177 GB, about 165 GiB, for the container in which he compiled the same module alone. With Lake, a lower `LEAN_NUM_THREADS` also means fewer modules compiling at once.

```
cp lean/Gieseking/Transcendente.lean lean/Gieseking/Corolarios.lean scripts/
cd scripts
nohup bash rodar-linux.sh > rodar.log 2>&1 &       # first pass, LEAN_NUM_THREADS=12 (or the number of cores, if fewer)
# if a module runs out of memory, resume with LEAN_NUM_THREADS=2, then 1:
nohup bash retomar-linux.sh > retomar.log 2>&1 &
```

The log goes to `~/lean-g/build.log`. It contains the output of `#print axioms` for the three theorems, followed by a line `saida=0` (the exit code) and the end time; if the build is resumed, each pass that ends adds its own `saida=` line.

## How to cite

Guilherme Ferreira da Silva, *The transcendence of Gieseking's constant in OpenAI's Lean library: a formal corollary and an extraction*, preprint, version 1, Zenodo, 2026, [doi:10.5281/zenodo.25165688](https://doi.org/10.5281/zenodo.25165688). Besides the note, the Zenodo record holds a package, `g-transcendente-v1.zip`. Each Lean file, script, data file and log in it that has a file of the same name here is identical to that file.

## Licences

Our code is under the MIT licence (`LICENSE`). `lean/OAIG/Montagem.lean` contains code from OpenAI's library, under its Apache License 2.0 (`LICENSE-OpenAI`). Every other module of OpenAI's library is downloaded by the scripts from github.com/openai/math at the pinned commit.

## Use of AI tools

The goal, the transcendence of Gieseking's constant, is the author's. AI agents (Claude Opus 5.5, Anthropic, used through Claude Code) worked under the author's direction. They noticed that OpenAI's theorem contains the case of Gieseking's constant. They wrote the corollaries, the Lean proofs and the extraction and build scripts, and they ran the build. They also wrote the first drafts of this README and of the note; the note's section "Use of AI tools" gives the full account. The general theorem and its formal proof are OpenAI's. No human specialist has checked this work yet.
