# All polynomial relations among number field regulators

**Private research manuscript 1.1, 12 December 2026.** Willy Nilsson directed the project. ChatGPT/Codex did the technical research, Lean formalization, checks and writing. OpenAI and Mathlib are credited in the manuscript and proof notice. Claude provided a source critique of the initial version. No public release, submission or human mathematical verification is implied.

Read [the reply and precise import map](Response.md) for what changed, the exact upstream declarations, and the distinction between the polynomial identities and their converses.

## Start here

Read [the paper](Manuscript/source.pdf), [the scope audit](Audit.md) and [the decision note](Decision.md). [The source](Manuscript/source.tex) is editable. The [referee request](Review.md) is intended for a separate, skeptical reader.

The result gives an exact way to decide whether regulators of several fields satisfy any polynomial relation. For each field, count how many of its embeddings a symmetry fixes. Average with the count after complex conjugation and subtract one. The rank of the resulting rows gives the number of algebraically independent regulators. After one rational rescaling for each field, every polynomial relation follows from equal sums of rows. The manuscript also treats zeta residues, prime logarithms and a specified determinant over each p-adic field.

A useful example involves four totally real fields. The regulator of a biquadratic field is a rational multiple of the product of those of its three quadratic subfields. Every three of these four numbers are algebraically independent. The identity itself is classical. Ruling out any further independent polynomial relation illustrates the converse.

## Reproduce from a fresh private extraction

Use Linux with a Bash shell, Python 3.12, Git, sha256sum, and Lean and Lake through elan. A first run requires the exact published packages and Mathlib cache. Allow disk room for the toolchain, dependencies, and several GB of compilation products. Review the scripts before running them. No credentials, push or external assessment are needed. Network access is for downloading public dependencies. The pinned upstream proof sources used here are already present.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B Checks/check.py | diff -u Evidence/groups.txt -
cd Proof
bash replay.sh 2>&1 | tee ../my-replay.txt
```

Set `set -o pipefail` first if relying on the shell status of the final pipeline. On a matching prepopulated package cache, `bash replay.sh --cached` skips the download. The recorded clean project started with the exact dependencies and Mathlib objects cached, no local or OpenAI build products. The script compiles the complete target, checks the exact axiom lists and calls `lake env leanchecker --fresh -v RegulatorTarget`. The integrity manifest covers all inputs, including the scripts. A fresh extraction also keeps site-specific caches out of the sources.

The record includes [the actual types and axiom lists](Evidence/targets.txt), [the replay log](Evidence/replay.txt) and [an independent finite-group test](Checks/check.py). The finite calculation uses Python’s standard library. The 3,572 ordered pairs include repeats, isomorphic actions and conjugate stabilizers. The count measures test coverage.

Compile the paper in its own folder with `xelatex -halt-on-error source.tex` twice, using a current TeX Live installation with the usual mathematics and hyperref packages. Toolchain differences can change PDF metadata or line breaks. The source digest identifies the manuscript.

## File integrity and scope

The entry point prints definitions, checks the exact types of the principal results and reports dependencies for every named local theorem and four important upstream declarations. The project includes the proofs. No local axiom has been added. Inspect the types before quoting any result. For bibliographic, terminology and priority limitations see the audit. No term in this archive asserts the novelty or appropriateness of a claim for a venue.
