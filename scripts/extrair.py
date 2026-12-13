"""Extrai da biblioteca de Lean da OpenAI (openai/math) só o que prova o teorema dos valores L
(`DirichletOverOne.assembled`), e monta um projeto de Lean com isso e com o nosso teorema do G por cima.

Uso, na raiz do repositório (Git Bash):

    .venv/Scripts/python -X utf8 lean/g-transcendente/extrair.py CLONE DESTINO

CLONE é uma cópia de github.com/openai/math no commit fixado abaixo (basta a pasta lean/OAI/NumberTheory);
DESTINO é a pasta do projeto, fora do OneDrive (por exemplo ~/lean/oai-g).

Como decide o que levar, só por texto (sem compilar nada):
1. Lê os `theorem OAI....X.assembled` de nível de topo em todo o OAI. São os teoremas montados, cada um
   `@X.assemblyStep (@Y.assembled) ...`, e segue a cadeia a partir do alvo.
2. Os passos usados nos corpos (tudo que não é `.assembled`) são achados num índice das declarações do OAI;
   os módulos que os declaram são as raízes.
3. O fecho de imports dessas raízes é o que se copia. Os teoremas montados da cadeia cujos módulos ficaram fora
   do fecho são copiados, na ordem certa, para `OAIG/Montagem.lean`.
4. Escreve o lakefile (só o Mathlib, no commit deles), o lean-toolchain e a lista do que foi copiado.
O nosso teorema (`Gieseking/Transcendente.lean`) vem desta pasta do repositório.
"""
import json
import re
import shutil
import sys
from collections import Counter
from pathlib import Path

COMMIT_OPENAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"   # 12/12/2026, 17h28 UTC
TOOLCHAIN = "leanprover/lean4:v4.34.1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"          # o do lake-manifest.json deles
ALVO = "OAI.NumberTheory.Transcendence.MixedTate.DirichletOverOne.assembled"
AQUI = Path(__file__).resolve().parent

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|protected|noncomputable|unsafe|partial|nonrec|scoped)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+([^\s:({\[]+)")


def main() -> int:
    clone, destino = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).expanduser().resolve()
    raiz = clone / "lean" if (clone / "lean" / "OAI").exists() else clone
    def modulo(f: Path) -> str:
        return ".".join(f.relative_to(raiz).with_suffix("").parts)
    def arquivo(m: str) -> Path:
        return (raiz / Path(*m.split("."))).with_suffix(".lean")

    # índice das declarações, imports e teoremas montados
    indice, imports, corpo, mod_de = {}, {}, {}, {}
    for f in raiz.glob("OAI/**/*.lean"):
        mod, pilha = modulo(f), []
        t = f.read_text(encoding="utf-8", errors="replace")
        imports[mod] = re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", t, flags=re.M)
        for ln in t.splitlines():
            m = re.match(r"^namespace\s+(\S+)", ln)
            if m:
                pilha.append(m.group(1)); continue
            m = re.match(r"^end\s+(\S+)", ln)
            if m and pilha and pilha[-1] == m.group(1):
                pilha.pop(); continue
            m = DECL.match(ln)
            if m and not ln.lstrip().startswith("private") and not (m.group(1) == "instance" and m.group(2).startswith(":")):
                nome = m.group(2)
                cheio = nome[7:] if nome.startswith("_root_.") else ".".join(pilha + [nome])
                indice.setdefault(re.sub(r"\.\{.*", "", cheio), mod)
        if ".assembled" in t:
            for p in re.split(r"(?m)^(?=(?:public )?theorem OAI\.)", t):
                m = re.match(r"(?:public )?theorem (OAI\.\S+?\.assembled)(?:\.\{[^}]*\})?\s*:", p)
                if m:
                    corpo[m.group(1)], mod_de[m.group(1)] = p.rstrip() + "\n", mod
    print(f"{len(imports)} módulos, {len(indice)} declarações, {len(corpo)} teoremas montados")

    # a cadeia a partir do alvo
    cadeia, fila = [], [ALVO]
    while fila:
        n = fila.pop()
        if n in cadeia:
            continue
        if n not in corpo:
            sys.exit(f"sem corpo: {n}")
        cadeia.append(n)
        fila += [r for r in re.findall(r"(OAI\.[\w.']+?\.assembled)\b", corpo[n]) if r != n]
    passos = {re.sub(r"\.\{.*", "", r) for n in cadeia for r in re.findall(r"@?(OAI\.[\w.']+)", corpo[n])}
    passos = {r for r in passos if not r.endswith(".assembled")}
    raizes = set()
    for r in passos:
        dono = indice.get(r) or indice.get(r.rsplit(".", 1)[0])
        if not dono:
            sys.exit(f"sem dono: {r}")
        raizes.add(dono)

    def fecho(rs):
        vis, pilha = set(), list(rs)
        while pilha:
            m = pilha.pop()
            if m in vis or m not in imports:
                continue
            vis.add(m); pilha += imports[m]
        return vis
    C = fecho(raizes)
    copiar = [n for n in cadeia if mod_de[n] not in C]
    # ordem: as dependências antes
    pos: dict[str, int] = {}
    def visita(n):
        if n in pos or n not in copiar:
            return
        for r in re.findall(r"(OAI\.[\w.']+?\.assembled)\b", corpo[n]):
            if r != n:
                visita(r)
        pos[n] = len(pos)
    for n in copiar:
        visita(n)
    copiar.sort(key=pos.get)
    fora = sorted({i for m in C for i in imports[m] if i not in imports and not i.startswith(("Mathlib", "Lean", "Init", "Std"))})
    if fora:
        sys.exit(f"imports que não são nem do OAI nem do Mathlib: {fora}")
    tam = sum(arquivo(m).stat().st_size for m in C)
    print(f"cadeia: {len(cadeia)} teoremas montados; passos em {len(raizes)} módulos; "
          f"fecho: {len(C)} arquivos ({tam / 1e6:.1f} MB); a copiar para a montagem: {len(copiar)} "
          f"{dict(Counter(mod_de[n].rsplit('.', 1)[1] for n in copiar))}")

    # o projeto
    destino.mkdir(parents=True, exist_ok=True)
    for m in sorted(C):
        alvo = destino / arquivo(m).relative_to(raiz)
        alvo.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(arquivo(m), alvo)
    shutil.copyfile(raiz / "LICENSE", destino / "LICENSE-OpenAI") if (raiz / "LICENSE").exists() else None
    raizes_montagem = sorted({mod_de[r] for n in copiar for r in re.findall(r"(OAI\.[\w.']+?\.assembled)\b", corpo[n])
                              if r not in copiar} | raizes)
    (destino / "OAIG").mkdir(exist_ok=True)
    (destino / "OAIG" / "Montagem.lean").write_text(
        "module\n\n" + "".join(f"public import {m}\n" for m in raizes_montagem) +
        f"\n/-! # Montagem\n\nOs {len(copiar)} teoremas montados da cadeia até `DirichletOverOne.assembled` que, na biblioteca "
        f"da OpenAI (commit {COMMIT_OPENAI[:7]}), moram em arquivos de montagem que puxariam muito mais do que o G precisa\n"
        "(`Proofs/CommonPeriodFields.lean` e `Proofs/PeriodsAndApproximation.lean`). Copiados sem mudança; gerado por "
        "`lean/g-transcendente/extrair.py`. -/\n\npublic section\n\n" + "\n".join(corpo[n] for n in copiar),
        encoding="utf-8", newline="\n")
    (destino / "Gieseking").mkdir(exist_ok=True)
    for nome in ("Transcendente.lean", "Corolarios.lean"):   # o G; a Catalan e a independência (13/12)
        nosso = AQUI / nome
        if nosso.exists():
            shutil.copyfile(nosso, destino / "Gieseking" / nome)
    (destino / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8", newline="\n")
    (destino / "lakefile.lean").write_text(f'''import Lake
open Lake DSL

-- Só o que o G precisa da biblioteca da OpenAI (openai/math @ {COMMIT_OPENAI[:7]}), mais o nosso teorema.
package «oai-g» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "{MATHLIB}"

lean_lib OAI where
  globs := #[`OAI.+]

lean_lib OAIG where
  globs := #[`OAIG.+]

@[default_target] lean_lib Gieseking where
  globs := #[`Gieseking.+]
''', encoding="utf-8", newline="\n")
    (destino / "fecho.txt").write_text("\n".join(sorted(C)) + "\n", encoding="utf-8", newline="\n")
    (destino / "cadeia.txt").write_text("\n".join(cadeia) + "\n", encoding="utf-8", newline="\n")
    print(f"projeto em {destino}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
