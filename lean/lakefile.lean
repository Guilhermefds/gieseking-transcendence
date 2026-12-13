import Lake
open Lake DSL

-- Só o que o G precisa da biblioteca da OpenAI (openai/math @ 0a7d702), mais o nosso teorema.
package «oai-g» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI where
  globs := #[`OAI.+]

lean_lib OAIG where
  globs := #[`OAIG.+]

@[default_target] lean_lib Gieseking where
  globs := #[`Gieseking.+]
