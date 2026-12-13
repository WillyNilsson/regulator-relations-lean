# Lean module headers and Regulator replay cost

**13 December 2026 — source inspection only. Recommendation: preserve the current checked inputs.** Converting the local files to modern Lean modules is a plausible later improvement to source elaboration, but it does not remove the large import environments used by the installed stock kernel checker. No proof file, configuration or checker was changed, and no competing build or benchmark was started for this assessment.

## Installed implementation

All source references below are from the installed Lean **4.34.1** tree:

`/workspace/scratch/9cedad61dc0d/runtime/elan434/toolchains/leanprover--lean4---v4.34.1/src/lean/`

- **`Lean/Elab/Import.lean`, `processHeaderCore` (line 150):** ordinary compilation selects `.exported` import information for a file headed `module`, and `.private` for a legacy file. `HeaderSyntax.imports` (line 38) also makes legacy imports implicitly exported.
- **`Lean/Environment.lean`, `importModulesCore` (line 2107):** its default `globalLevel` is `.private`. The source comment at line 2121 says that this mode imports all transitively referenced modules and ignores module annotations. The assignment at line 2182 makes `importAll` true whenever that global level is `.private`.
- **`LeanChecker.lean`, `replayFromImports` (lines 11 onward):** the ordinary checker reads the target's exported, server and private data parts, then calls `importModulesCore mod.imports` at line 27 **without overriding that private default**. The subsequent `finalizeImport ... (isModule := true)` does not undo the already selected import closure.
- **`LeanChecker.lean`, `replayFromFresh` (line 36):** the fresh checker calls `Lean.withImportModules`. That helper in `Lean/Environment.lean` (line 2457) calls `importModules` without overriding its private import level. It then replays the imported constants in an empty kernel environment.
- **`LeanChecker.lean`, ordinary task loop (line 108):** a multi-module invocation starts a task for each discovered module. Modern headers do not change this concurrency behavior. The current explicit serialized commands therefore address a real resource concern.

Consequently, neither ordinary nor fresh stock replay gains a smaller transitive private import closure merely by adding `module` to the target or its dependencies. This is an implementation finding, not a measured runtime estimate.

## What a later source conversion could achieve

All **859 vendored OAI files** already have a modern `module` header. The **14 local files** in the current build do not. All nine direct Mathlib imports appearing in the local sources also have modern headers. For example, `MixedTate/NumericalPeriods.lean` publicly imports its API dependencies but privately imports the large `Proofs/ExponentialAndLogarithmIndependence` proof. Modern local clients could avoid loading that private proof environment during ordinary elaboration.

A source-graph count illustrates the opportunity: with all existing local import edges retained as public edges, the OAI portion visible while elaborating `Closed` would follow 38 public modules rather than its 857-module full OAI closure; the corresponding numbers for `Transport` are 113 and 859. These counts exclude Mathlib, tactic/runtime IR, file sizes and elaboration work. They are **not** predictions of memory or elapsed time, and cold source builds would still need to build the underlying proof dependencies.

The conversion is not safely limited to a single late module. `Lean/Environment.lean` line 2119 rejects a modern module that directly imports a legacy one. The local dependency chain would need conversion from its roots. Existing public theorem names and signatures could be retained through public declarations/sections, but ordinary `public def` bodies are hidden from modern importers by default. Definitions unfolded downstream would need `@[expose]`, as documented and implemented in `Lean/Elab/MutualDef.lean` (lines 20 and 1344). Mathlib itself uses `@[expose] public section` for this pattern. Missing public imports, hidden upstream helpers, definition opacity and tactic imports could require additional adjustments.

A future isolated conversion should compare declaration names and types, retain the exact axiom audit and full source inventory, and rerun the existing stock replay gates. It should not alter the checker or describe signature-only imports as a fresh proof replay. No such conversion is justified during the current final verification: it would invalidate the local source hashes and require a new build while leaving the checker bottleneck in place.
