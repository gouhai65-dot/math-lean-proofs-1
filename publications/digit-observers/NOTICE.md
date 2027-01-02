# Rights and attribution

Arithmetic and Fractals is a neutral project name. The project initiator guided the choice of research topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical content and manuscripts, including the proofs, and carried out the literature searches, programming, formalization, verification, translation and typesetting.

The original material is made publicly readable for inspection and citation. Rights are reserved where applicable. No additional open-source or open-content licence is granted here. Public access does not change the terms governing third-party material. This notice does not limit rights already held under applicable law or platform terms.

## External components

- Lean and Mathlib are obtained from their upstream repositories. Their source trees and binary caches are not distributed in the source archive. See the [Lean repository](https://github.com/leanprover/lean4) and [Mathlib repository](https://github.com/leanprover-community/mathlib4) for their own licence texts.
- The Chinese PDFs embed subsets of Noto Serif CJK SC, distributed upstream under the [SIL Open Font License 1.1](https://github.com/notofonts/noto-cjk/blob/9b0f1436e455d902de067a2501422e5dc71ad16b/Serif/LICENSE). The build checks the font and licence file hashes. It fetches the originals from the Noto project. No separate font files are redistributed.
- Latin Modern, Computer Modern and AMS typefaces appear as embedded subsets in the typeset documents. Their distribution terms are available from [Latin Modern](https://ctan.org/pkg/lm) and [AMS fonts](https://ctan.org/pkg/amsfonts). Other build tools and libraries are obtained separately.
- The [optional numerical replay](../../scripts/liouvillian/README.md) obtains the OpenAI theorem and roy7's import split separately. The archive includes comparison scripts, source identifiers, checksums and the local connecting proofs. It omits the external proof library, patch and compiled objects.
- Research references are cited in each article. Linked third-party publications are not included in the source archive.
