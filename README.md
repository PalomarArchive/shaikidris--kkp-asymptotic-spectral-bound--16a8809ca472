# A sharp asymptotic spectral bound for forbidden subgraphs

Fix a finite graph F with chromatic number r+1≥3 and put κ=1−1/r. For every
ε>0 there is M such that every finite simple F-free graph G with m≥M satisfies

\[
F_2(A_G)\le 2\kappa m-(2\kappa-1)\Delta(G)+\varepsilon m.
\]

F₂ is the sum of the squares of the two largest positive adjacency eigenvalues,
with absent terms padded by zero. Copies need not be induced, and G may be
disconnected. A companion theorem proves eventual agreement with the squares
of the first two algebraically ordered adjacency eigenvalues.

For this agreement, take the edge threshold above `choose (card F) 2`. An
F-free complete graph has fewer than `card F` vertices, so this threshold
forces G to be noncomplete and guarantees at least two vertices. A nonedge
gives a zero 2×2 principal adjacency submatrix. The imported BN nonedge
interlacing theorem `BN.lambda2_nonneg` then gives λ₂(G)≥0. Since λ₁(G)≥λ₂(G),
both positive parts can be removed, and F₂(A_G)=λ₁(G)²+λ₂(G)². The proof in
`OrderedAgreement.lean` uses this equality to transfer the uniform asymptotic
bound to the ordered formulation.

The compared declarations are `KKP117.strengthened_asymptotic` and
`KKP117.strengthened_ordered_asymptotic`. Neither assumes clique removal, a Gram
inequality, or an asymptotic estimate. The proof establishes general clique
removal from regularity and transversal counting, derives weighted deletion,
uses the checked BN rank-two Gram theorem, and proves spectral hub separation
and the uniform assembly with the sharp maximum-degree coefficient.

`Challenge.lean` imports Mathlib only and displays the full spectral definition.
`Solution.lean` supplies the proofs from the development in this repository.
`comparator.json` selects both theorems and `KKP117.positiveTwoEnergy`.
The two deliberate Challenge holes are outside the Solution proof cone.

[Mathlib definition excerpts](MATHLIB_DEFINITIONS.md) reproduce the imported
notions used in the statements, with immediate definitions, exact source
locations and attribution. The source links below use the Mathlib revision
pinned in `lake-manifest.json`:

| Symbol | Pinned definition source |
|---|---|
| `eigenvalues₀` | [Hermitian eigenvalues and decreasing order](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Analysis/Matrix/Spectrum.lean#L58-L64) |
| `F.Free G` | [Absence of a copy](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L371-L372), with [copies defined as injective homomorphisms](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L83-L87) |
| `chromaticNumber` | [Minimum number of colors](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean#L208-L212) |
| `edgeFinset` | [Finite set of unordered edges](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L58-L64) |
| `maxDegree` | [Maximum vertex degree, zero for the empty graph](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L493-L497) |

```sh
lake build Challenge Solution SubmissionAudit
lake comparator --config comparator.json
```

The project uses Lean 4.35.0-rc3 and the complete canonical Mathlib rc3 lock.
Native builds, transitive axiom audits and exported proof checks with Lean,
NanoDa and con-ron have passed. Public CI runs the pinned Palomar preparation,
full mechanical verifier and exact Challenge renderer. Their reports are
separate evidence; this repository makes no claim of Palomar registration or
human expert review.

The rehearsal explicitly selects the verifier's approved `palomar-standard-v1`
profile on GitHub-hosted `ubuntu-24.04`. The pinned verifier keeps its protected
build, Comparator, three kernels, resource limits and source audits. The guard
binds the selected profile and runner labels before verification and rendering.

The mathematical source is the section "The uniform asymptotic theorem" in the
private manuscript
[*Asymptotic rank two spectral bounds and a color critical counterexample*](https://chatgpt.com/space/page_53853a02ae28819196935cd71f513605),
supplied as the informal proof source for the Lean development. This private
source cannot be independently confirmed from the repository. The KKP paper
poses the conjecture; the reused BN and Mathlib developments supply supporting
Lean results. No novelty or priority claim is made.

See `SOURCE_PROVENANCE.md` for attribution and `RELEASE_CONTRACT.md` for scope.
