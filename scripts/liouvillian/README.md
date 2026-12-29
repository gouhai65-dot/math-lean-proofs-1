# Closing the numerical input in Lean 4.34.1

The regular library in this release uses Lean 4.37.1 and keeps the numerical Schanuel inequality as an explicit argument. This separate replay uses Lean 4.34.1. Its first proof in [Unconditional.lean](Unconditional.lean) is the direct term

```lean
theorem numerical : Liouvillian.SC :=
  OAI.NumberTheory.Transcendence.schanuel
```

This checks the types in the same environment, including the empty tuple, rational base field, complex exponential, finite linear independence, and cardinal transcendence degree. The remaining wrappers apply the result to this repository's library. Other hypotheses in each signature still apply. In particular the matrix statements use an explicit table, and the schedule lower bound concerns the specified model of systems. The analytic and geometric sections of the article have separate paper proofs.

## Inputs and provenance

* [OpenAI source and theorem statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean). The 5,984 reachable project sources in the original import graph are checked against their Git blob IDs. The local audit also compared them with [Carlo Perassi's manifest](https://github.com/carlok/openai-schanuel-build-check/blob/173cc6dcbe62c13e4202412795857f39599769fc/manifests/built-blobs.txt).
* [Import split by roy7](https://gist.github.com/roy7/65a2ec6d840f743c10b32a18c5b9f1df). The patch was made for a different revision. The four excluded paths listed in [inputs.json](inputs.json) lie outside the original dependency graph of this theorem. Both the exact patch digest and the resulting 1,654-source import graph are pinned. The actual build uses the smaller graph. The public statement file is byte-identical to the original.
* After extraction, 1,635 reachable files are unchanged. Six files change imports or spacing only. Thirteen new core modules retain ordered lines from their original sources after removing import headers, empty lines and the split annotations, restoring two shortened `open` commands and removing one local instance name. [prepare.py](prepare.py) checks this text comparison. Changing imports can affect elaboration. The check certifies provenance of the lines, without asserting identity of all elaborated terms.
* [convert.py](convert.py) reverses the per-module namespace split of the 4.37.1 edition and adapts eight library spellings or argument conventions. It produces a single 4.34.1 project importing the two developments. The source tree in this release contains no copy of the OpenAI library, patch or compiled objects.
* [Andrew Sutherland's verification report](https://math.mit.edu/~drew/schanuel/) describes separate checks of the original work. Its 19 December 2026 update records a successful whole-closure Lean4Lean check and a supplementary single-process fresh Lean kernel replay which ran out of memory. Those checks have a different scope from this build.

## Reproduce

Use Git, Python 3.11 or later and Lean with Lake. Supply the 4.34.1 toolchain, for example through elan. Work outside this repository in a fresh directory. Set `REPO` to the absolute path of this release. The commands below assume a POSIX shell and use ordinary network access for the pinned inputs only. A platform with a populated matching dependency cache can do the elaboration and audit offline. Keep the destination separate from other Lake projects.

```sh
set -eu
HERE="$REPO/scripts/liouvillian"
PIN=0a7d702ba75db81ba09de7600adeefcd637588c1
git init original
git -C original remote add origin https://github.com/openai/math.git
git -C original fetch --depth=1 --no-tags origin "$PIN"
git -C original -c core.autocrlf=false checkout FETCH_HEAD -- lean
curl -fL -o split.patch https://gist.githubusercontent.com/roy7/65a2ec6d840f743c10b32a18c5b9f1df/raw/c381f3e1dddd52f5226d961ee0339c6a9c3d8dde/schanuel-import-split.patch
python3 -B "$HERE/prepare.py" --source original --patch split.patch --dest replay
python3 -B "$HERE/convert.py" "$REPO/lean" replay/lean
(
  cd replay/lean
  export LEAN_NUM_THREADS=3
  lake exe cache get
  lake build OAI.NumberTheory.Transcendence.Schanuel
  lake build Unconditional
)
python3 -B "$HERE/audit_replay.py" replay/lean "$REPO/lean" --log axioms.log
```

To request the independent blob check, also pass `--independent /path/to/built-blobs.txt` to `prepare.py`. The script reads the checked-out sources, requires their exact LF bytes and uses a new output directory. It re-creates the audited line endings of the patched files. The public recipe uses the pinned Lake manifest. Our Windows build placed the build output outside the source tree and referred to a local checkout of the same pinned Mathlib. Use the standard Git dependencies from the manifest when reproducing elsewhere. Avoid a dependency update which would change the pinned inputs.

## Interpretation of the audit

The replay compares the effective project source closure, the generated sources, the declaration list and the output of `#print axioms` with [replay.json](replay.json). Each reported dependency must be one of `propext`, `Classical.choice` and `Quot.sound`. The audit assumes the Lean binary, the Lake environment and the pinned Mathlib build. Start with a fresh build to avoid relying on stale artifacts. The source token screen is a supplementary check. It cannot certify the behavior of arbitrary Lean programs. The local source and kernel checks do not constitute a review of the full human-readable proof of the numerical inequality or of the entire preprint.

The ordinary repository workflow runs the modular 4.37.1 edition. This optional replay is deliberately separate because it requires a second toolchain, external source trees and a much larger build.
