#!/usr/bin/env bash
# Na máquina alugada (Debian ou Ubuntu; root, ou usuário comum com sudo): compila a prova de que o G é transcendental.
# Precisa, na mesma pasta: extrair.py, Transcendente.lean e (se houver) Corolarios.lean. Uso:
#   nohup bash rodar-linux.sh > rodar.log 2>&1 &
# O log da compilação fica em ~/lean-g/build.log; no fim, a linha dos axiomas.
set -uo pipefail

AQUI="$(cd "$(dirname "$0")" && pwd)"
TRAB="${TRABALHO:-$HOME/lean-g}"
COMMIT="0a7d702ba75db81ba09de7600adeefcd637588c1"   # openai/math, 12/12/2026
NUC="$(nproc)"
FIOS="${FIOS:-$(( NUC < 12 ? NUC : 12 ))}"           # LEAN_NUM_THREADS até 12: com o Lake, até 12 módulos ao mesmo tempo; um deles, o PPOmegaAction, passa de 128 GiB (veja o README)
export DEBIAN_FRONTEND=noninteractive

echo "== $(date '+%d/%m %H:%M') preparando: $NUC núcleos, $(free -g | awk '/Mem/ {print $2}') GB, $FIOS ao mesmo tempo"
SUDO=""; [ "$(id -u)" -ne 0 ] && SUDO="sudo"        # na máquina do Google o usuário não é o root
for prog in git python3 curl; do
  command -v "$prog" >/dev/null || { $SUDO apt-get update -q && $SUDO apt-get install -y -q git python3 curl; break; }
done
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"

echo "== $(date '+%H:%M') a biblioteca da OpenAI, no commit $COMMIT"
mkdir -p "$TRAB"
CLONE="$TRAB/openai-math"
[ -d "$CLONE/.git" ] || git clone -q --filter=blob:none --no-checkout https://github.com/openai/math.git "$CLONE"
git -C "$CLONE" sparse-checkout set lean/OAI/NumberTheory/Transcendence lean/OAI/NumberTheory/Approximation
git -C "$CLONE" checkout -q "$COMMIT" || { echo "PAROU: o checkout falhou"; exit 1; }

echo "== $(date '+%H:%M') extraindo só a cadeia da prova"
python3 "$AQUI/extrair.py" "$CLONE" "$TRAB/oai-g" || { echo "PAROU: a extração falhou"; exit 1; }

cd "$TRAB/oai-g"
echo "== $(date '+%H:%M') o Mathlib já compilado"
lake update 2>&1 | tail -3
lake exe cache get 2>&1 | tail -3

echo "== $(date '+%H:%M') compilando"
date '+inicio %d/%m %H:%M' > "$TRAB/build.log"
LEAN_NUM_THREADS="$FIOS" lake build Gieseking.Transcendente Gieseking.Corolarios >> "$TRAB/build.log" 2>&1
echo "saida=$?" >> "$TRAB/build.log"
date '+fim %d/%m %H:%M' >> "$TRAB/build.log"
echo "== $(date '+%H:%M') fim"
grep -E 'depends on axioms|error|saida=' "$TRAB/build.log" | head -20
