# Source provenance

This repository contains the substantive proof development. Its authoritative
snapshot is the immutable commit selected for verification, which must equal
clean local HEAD and the pushed canonical remote-tracking commit at handoff.
The historical revisions below have the roles named in the table; the current
submission SHA is recorded separately from its tracked source.

The mathematical source is the section "The uniform asymptotic theorem" and
its proof through "Completion and uniformity" in the private manuscript
[*Asymptotic rank two spectral bounds and a color critical counterexample*](https://chatgpt.com/space/page_53853a02ae28819196935cd71f513605),
supplied as the informal proof source for this formalization. It gives the
uniform epsilon–M bound with the maximum-degree penalty, covers disconnected
graphs and derives eventual ordered-eigenvalue agreement. This private source
cannot be independently confirmed from the repository. The `formalizes`
relationship records that provenance account; the KKP conjecture supplies
context. No novelty or priority claim is made.

The proof modules implement clique removal, weighted deletion, the spectral
lift, hub separation and uniform assembly. `SOURCE_HASHES.json` records the
exact bytes of the 58-module core used by the public Solution. The separate
Challenge displays the compared statements and is absent from the Solution
proof cone.

| Role | Repository | Commit |
|---|---|---|
| Supporting BN Lean proof source by Shengtong Zhang | ShengtongZhang-alt/BN | `5f4741254398424b730c9a893220a51e1cd829c5` |
| Coherent Mathlib dependency of this package | leanprover-community/mathlib4 | `c55e6e786f49471c72fbddbec5415808896aec1e` |
| Lean release, including bundled checkers | leanprover/lean4 | `470d5ce1400764999581fd26d5d72b00d990b0f4` (`v4.35.0-rc3`) |
| Audited rehearsal verifier and renderer | PalomarRegistry/PalomarSubmission | `d4e41c1d5b0d114c4859e6e5831dc6d3ad1d0d44` |
| Prior fully rehearsed package (run 38731867570) | shaikidris/kkp-asymptotic-spectral-bound | `909bc916bbd57b19bf96e8b34ce3917c8fcba68a` |

The BN source's copyright, authorship and Apache-2.0 notices are retained.
The local general clique-removal proof credits the regularity and
triangle-removal estimates of Yaël Dillies and Bhavik Mehta that it adapts.
The complete Mathlib dependency snapshot is locked without overriding an
inherited package revision.

The source conjecture, mathematical scope and reused work are recorded in
`formalization.yaml`. This is an AI-assisted formalization; credit and
responsibility remain with the listed human author and maintainer.
