# Audit of the released preprints

On 2 January 2027 the only remote branch was main, at `6c433043aa4189730e6dbe8ab882ff23a36442a9`, version 0.15.0. The audit started from a clean clone and uses a separate branch. The original papers and verification materials retain their release history and [terms](../NOTICE.md).

## Evidence

- [Source ledger](sources.json) lists the 17 baseline commits, 382 paths and Git objects, and the test entry points. [Release evidence](releases.json) records 15 GitHub publication dates, asset names and digests. Each tag is resolved to a commit. A commit date by itself cannot establish public priority.
- [Statement index](INVENTORY.md) and [machine-readable entries](INVENTORY.json) use section and theorem numbers frozen at the release. Run `python -B scripts/publication/inventory.py` with the full Git history. The earliest exact wording may postdate an equivalent earlier version. Proof locations cover adjacent proofs and explicit references in proof headings. Longer arguments and unnumbered claims require the surrounding text.
- All 30 original PDFs (735 pages) were rebuilt with Tectonic and pinned inputs. File hashes, page counts, named targets, links, font lists and actions matched the release. The 343 numbered environments in each language include examples and remarks. This figure does not count mathematically independent results.
- All 381 original checksums, five certificate generation and verification pairs, the finite arc search and 88 tests passed. The [Lean report](FORMALIZATION.md) distinguishes 2,146 checked declarations from the written theorems. [Reproduction instructions](../docs/reproduce.md) give the pinned versions.
- The [comparison note](PRIORITY.md) treats the overlapping exponential-graph results and a reference correction. The audit used AI for source comparison, mathematical review, programming and verification. It makes no claim of independent human peer review.

The audit index is in English. The bilingual files in the historical release remain as deposited in the repository.
