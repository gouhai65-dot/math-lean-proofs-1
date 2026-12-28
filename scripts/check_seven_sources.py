"""Reconcile two independent build records with frozen Lean sources. No code from the inputs is run."""
from argparse import ArgumentParser
from hashlib import sha1, sha256
from pathlib import Path
import json
import re

OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
SECOND = "173cc6dcbe62c13e4202412795857f39599769fc"
PREFIX = "OAI.NumberTheory.Transcendence."
SCH = PREFIX + "Schanuel"
JP = PREFIX + "Proofs.JointPeriods"
NS = PREFIX + "MixedTate.Elliptic."
ROOTS = ("FreshAll.lean", "modules.txt", "build.log", "scan.txt", "fresh-lean4lean.log", "axioms.log")
MANIFESTS = ("built-blobs.txt", "oai-oleans.sha256")
TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"|\b(?:admit|sorry|sorryAx|axiom|native_decide|unsafe|implemented_by|ofReduceBool|skipKernelTC|run_tac|run_cmd)\b')
IMP = re.compile(r"^(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([^\s]+)", re.M)


def check(test, context):
    if not test:
        raise ValueError(str(context))


def digest(data):
    return sha256(data).hexdigest()


def comments(raw, name):
    # Inspect explicit tokens. For block comments Lean only treats nested delimiters specially.
    locations = []
    at = 0
    while match := TOKEN.search(raw, at):
        word = match.group()
        at = match.end()
        if word == "/-":
            depth = 1
            for delim in re.compile(r"/-|-/" ).finditer(raw, at):
                depth += 1 if delim.group() == "/-" else -1
                if depth == 0:
                    at = delim.end()
                    break
            check(depth == 0, name)
        elif word.startswith('"'):
            continue
        elif not word.startswith("--"):
            raise ValueError((name, raw.count("\n", 0, at)+1, word))
        for hit in re.finditer(r"\badmit\b", raw[match.start():at]):
            locations.append([name, raw.count("\n", 0, match.start()+hit.start())+1])
    check(len(locations) == len(re.findall(r"\badmit\b", raw)), name)
    return locations


def closure(graph, start):
    todo, found = list(start), set()
    while todo:
        x = todo.pop()
        if x in found:
            continue
        found.add(x)
        todo.extend(graph[x])
    return found


def examine(lean, mit, second):
    data = {n: (mit / n).read_bytes() for n in ROOTS}
    data.update({n: (second / n).read_bytes() for n in MANIFESTS})
    text = {k:v.decode("utf-8") for k,v in data.items()}
    mods = text["modules.txt"].splitlines()
    check(len(mods) == len(set(mods)) == 5993, "MIT list")
    log = text["build.log"]
    check(set(re.findall(r" Built (OAI\.[\w.]+) ", log)) == set(mods), "MIT build")
    check("Build completed successfully" in log and "sorry" not in log, "build status")
    fresh = text["fresh-lean4lean.log"]
    check("checked 1060487 declarations" in fresh and "exit=0" in fresh and
          "lean4lean-v434-dupskip --fresh FreshAll" in fresh, "fresh replay")
    check("Combined.assembled" not in text["axioms.log"], "check coverage again")
    carlo = {p:h for h,p in (l.split() for l in text["built-blobs.txt"].splitlines())}
    oleans = {p:h for h,p in (l.split() for l in text["oai-oleans.sha256"].splitlines())}
    check(len(carlo) == len(oleans) == 5984, "second build")
    hashes, blobs, graph, hits, snippets = {}, {}, {}, [], {}
    for m in sorted(mods):
        check(re.fullmatch(r"OAI(?:\.[A-Za-z0-9_]+)+", m), m)
        rel = m.replace(".", "/") + ".lean"
        path = lean / rel
        check(path.resolve().is_relative_to(lean.resolve()), m)
        raw = path.read_bytes()
        hashes[rel] = digest(raw)
        blobs[rel] = sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        s = raw.decode("utf-8")
        hits.extend(comments(s, m))
        graph[m] = {x for x in IMP.findall(s) if x.startswith("OAI.")}
        if m in {JP, PREFIX+"Basic", NS+"CombinedSpec", NS+"J", NS+"Capstone", NS+"Independence",
                 PREFIX+"Proofs.MixedTateExponentials"}:
            snippets[m] = s
    check(len(hits) == 29, "comment count")
    check(closure(graph, IMP.findall(text["FreshAll.lean"])) == set(mods), "whole closure")
    sch = closure(graph, [SCH])
    deps = closure(graph, [JP])
    check(JP in graph[SCH+".Proof"] and SCH+".Proof" in graph[SCH] and deps <= sch, "import chain")
    check({m.replace(".", "/")+".lean" for m in sch} == set(carlo), "Schanuel closure")
    check(all(blobs[p] == h for p,h in carlo.items()), "independent input hashes")
    obj = ".lake/build/lib/lean/" + JP.replace(".", "/") + ".olean"
    check(oleans[obj] == "90d2b94e21ec2182db0daaa17ade09c1e907a09ac83e2bed47581eb9ea4ca28c", obj)
    check("theorem "+NS+"Combined.assembled :\n    "+NS+"Combined :=" in snippets[JP], "type")
    check("AlgebraicIndependent qbar (Sum.elim baseValues (triples τ))" in snippets[NS+"CombinedSpec"], "target")
    check("E₄ τ ^ 3 / ModularForm.discriminant τ" in snippets[NS+"J"], "normalization")
    return dict(scope="Static source and log comparison only. No local upstream kernel replay or targeted axiom check.",
                openai_math=OAI, independent_build=SECOND, mit="https://math.mit.edu/~drew/schanuel/logs/",
                evidence_sha256={k:digest(v) for k,v in data.items()},
                sources_sha256=digest("".join(f"{h}  {p}\n" for p,h in sorted(hashes.items())).encode()),
                selected_blobs={m:blobs[m.replace(".", "/")+".lean"] for m in snippets},
                joint_periods_recorded_olean=oleans[obj], mit_modules=len(mods), second_modules=len(sch),
                joint_periods_import_closure=len(deps), reported_replay_declarations=1060487,
                comment_occurrences=hits)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("lean", type=Path)
    p.add_argument("mit", type=Path)
    p.add_argument("manifests", type=Path)
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    report = examine(args.lean, args.mit, args.manifests)
    if args.compare:
        check(report == json.loads(args.compare.read_bytes()), "report differs")
        print("Verified both build records and the static scan.")
    else:
        print(json.dumps(report, ensure_ascii=True, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
