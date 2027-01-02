# Checking a proposed publication

Use Python 3.11 or newer with the packages in [pdf-requirements.txt](../pdf-requirements.txt).
Run the commands in a trusted checkout from its root. Put a private JSON file named
`privacy.json` in the directory printed by `git rev-parse --git-common-dir`.
An alternative is `--config` with a path outside the working tree. Keep these rules
out of commits, build artifacts, logs and public CI variables.

Supply at least one nonempty literal in the array `deny` or a regular expression
in the array `patterns`. For example, a test configuration can contain
`{"deny":["private-test-marker"],"patterns":["example[.]invalid/test"]}`.
Replace the test data with local identifiers, spellings in each language,
address variants and relevant account or credential patterns. Use short, bounded
regular expressions. The comparison folds case, normalizes Unicode and collapses
whitespace. The checker reports fingerprints and counts without printing matches.

    python -B scripts/publication/check_privacy.py --staged
    python -B scripts/publication/check_privacy.py --history HEAD
    python -B scripts/publication/check_privacy.py --all-refs
    python -B scripts/publication/check_privacy.py build/release.zip

The first command checks the Git index and the pending author and committer
identities. Run it before committing. Check the resulting commit before pushing.
Use repeated `--history` arguments for specific revisions or ranges.
Use `--all-refs` in a fresh full mirror for the reachable history of public refs.
A local working clone may also contain private branches. Check each final archive
and the exact submission files separately. An exit code of 1 blocks the material.
An exit code of 2 means the check did not finish.

The scan reads Git objects, filenames, text, PDF pages, document information,
metadata streams, link annotations, PDF attachments, ZIP files and compressed or
plain tar archives. It does not extract archives to disk. Encrypted files, excluded
session files, unsupported archive types and exceeded size limits require review.
The checker cannot infer identities, recognize faces or reliably read text in
images. Inspect the rendered pages, public account, web pages, release links and
submission preview separately. A clean scan does not cover external copies or
unreachable objects.
