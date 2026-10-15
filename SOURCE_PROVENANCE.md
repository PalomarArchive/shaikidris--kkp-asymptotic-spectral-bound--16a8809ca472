# Source provenance

This repository contains the substantive proof development. Its authoritative
snapshot is the immutable commit selected for verification, which must equal
clean local HEAD and the pushed canonical remote-tracking commit at handoff.
No historical commit below denotes the completed proof in this repository.

The development was extracted from the checked `spectral-graph-kkp/research117`
worktree. `SOURCE_HASHES.json` records the exact 58-module proof closure before
extraction. Every copied proof module retains that hash; compatibility required
no proof-source changes. The public Challenge and Solution are separate,
faithful surfaces over that proof. Challenge is absent from the Solution cone.

| Role | Repository | Commit |
|---|---|---|
| Historical research baseline, before the completed proof | Local spectral-graph-kkp | `de3306d62afc37cb82a01debb47aab905413f832` |
| Reused BN proof source | ShengtongZhang-alt/BN | `5f4741254398424b730c9a893220a51e1cd829c5` |
| Mathlib of the checked research worktree | leanprover-community/mathlib4 | `dd56d02cb7a58fa066c4a2c7fddec3cbb59ae8df` |
| Coherent Mathlib dependency of this package | leanprover-community/mathlib4 | `c55e6e786f49471c72fbddbec5415808896aec1e` |
| Lean release, including bundled checkers | leanprover/lean4 | `470d5ce1400764999581fd26d5d72b00d990b0f4` (`v4.35.0-rc3`) |
| Audited rehearsal verifier and renderer | PalomarRegistry/PalomarSubmission | `d4e41c1d5b0d114c4859e6e5831dc6d3ad1d0d44` |

The BN source's copyright, authorship and Apache-2.0 notices are retained.
The local general clique-removal proof credits the regularity and
triangle-removal estimates of Yaël Dillies and Bhavik Mehta that it adapts.
The complete Mathlib dependency snapshot is locked without overriding an
inherited package revision.

The source conjecture, mathematical scope and reused work are recorded in
`formalization.yaml`. This is an AI-assisted formalization; credit and
responsibility remain with the listed human author and maintainer.
