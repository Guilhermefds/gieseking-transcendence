#!/usr/bin/env bash
# Na máquina alugada: espera a compilação em curso acabar e compila de novo o que faltou,
# com menos fios (LEAN_NUM_THREADS: 2, depois 1), para o módulo que passa de 128 GiB (veja o README).
# Uso: setsid nohup bash retomar-linux.sh > retomar.log 2>&1 < /dev/null &
set -uo pipefail
TRAB="${TRABALHO:-$HOME/lean-g}"
export PATH="$HOME/.elan/bin:$PATH"
while pgrep -f rodar-linux.sh >/dev/null || pgrep -x lake >/dev/null; do sleep 30; done
cd "$TRAB/oai-g"
for FIOS in ${TENTATIVAS:-2 1}; do
  date "+retomada %d/%m %H:%M com $FIOS ao mesmo tempo" >> "$TRAB/build.log"
  LEAN_NUM_THREADS="$FIOS" lake build Gieseking.Transcendente Gieseking.Corolarios >> "$TRAB/build.log" 2>&1
  s=$?
  echo "saida=$s" >> "$TRAB/build.log"
  date '+fim %d/%m %H:%M' >> "$TRAB/build.log"
  [ "$s" -eq 0 ] && break
done
