# Mathlib definitions used by the selected statements

The excerpts below come verbatim from the Mathlib revision locked in
`lake-manifest.json`: `c55e6e786f49471c72fbddbec5415808896aec1e`.
They cover the imported spectral and graph notions in `Challenge.lean`.
Each block links its original file and inclusive line range. Enclosing
namespaces and implicit variable declarations are omitted; `G` and `H` are
simple graphs, `hA` witnesses that `A` is Hermitian, and `hT` witnesses that
`T` is self-adjoint. Source notices and the license are recorded below.

## Graphs and adjacency eigenvalues

[Mathlib/Combinatorics/SimpleGraph/Basic.lean, lines 89–99](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L89-L99)

```lean
/-- A simple graph is an irreflexive symmetric relation `Adj` on a vertex type `V`.
The relation describes which pairs of vertices are adjacent.
There is exactly one edge for every pair of adjacent vertices;
see `SimpleGraph.edgeSet` for the corresponding edge set.
-/
@[ext, aesop safe constructors (rule_sets := [SimpleGraph]), wikidata Q141488]
structure SimpleGraph (V : Type u) where
  /-- The adjacency relation of a simple graph. -/
  Adj : V → V → Prop
  symm : Std.Symm Adj := by aesop_graph
  loopless : Std.Irrefl Adj := by aesop_graph
```

[Mathlib/Combinatorics/SimpleGraph/AdjMatrix.lean, lines 235–239](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/AdjMatrix.lean#L235-L239)

```lean
variable (α) in
/-- `adjMatrix G α` is the matrix `A` such that `A i j = (1 : α)` if `i` and `j` are
  adjacent in the simple graph `G`, and otherwise `A i j = 0`. -/
def adjMatrix [Zero α] [One α] : Matrix V V α :=
  of fun i j => if G.Adj i j then (1 : α) else 0
```

[Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean, lines 56–58](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean#L56-L58)

```lean
omit [Fintype V] in
theorem isHermitian_adjMatrix [NonAssocSemiring R] [StarRing R] : (G.adjMatrix R).IsHermitian :=
  G.isAdjMatrix_adjMatrix R |>.isHermitian
```

`Matrix.IsHermitian.eigenvalues₀` indexes real eigenvalues by `Fin (card V)`.
`Antitone` means that increasing the index cannot increase the value, so
indices zero and one, when present, are the largest and second-largest eigenvalues.

[Mathlib/Analysis/Matrix/Spectrum.lean, lines 58–64](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Analysis/Matrix/Spectrum.lean#L58-L64)

```lean
/-- The eigenvalues of a Hermitian matrix, indexed by `Fin (Fintype.card n)` where `n` is the index
type of the matrix. -/
noncomputable def eigenvalues₀ : Fin (Fintype.card n) → ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace

lemma eigenvalues₀_antitone : Antitone hA.eigenvalues₀ :=
  LinearMap.IsSymmetric.eigenvalues_antitone ..
```

The underlying self-adjoint operator definition sorts the eigenvalues in
decreasing order; its checked eigenvalue property is also shown.

[Mathlib/Analysis/InnerProductSpace/Spectrum.lean, lines 277–281](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Analysis/InnerProductSpace/Spectrum.lean#L277-L281)

```lean
/-- The eigenvalues for a self-adjoint operator `T` on a
finite-dimensional inner product space `E`, sorted in decreasing order -/
noncomputable irreducible_def eigenvalues (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) :
    Fin n → ℝ :=
  (hT.unsortedEigenvalues hn) ∘ Tuple.sort (hT.unsortedEigenvalues hn) ∘ @Fin.revPerm n
```

[Mathlib/Analysis/InnerProductSpace/Spectrum.lean, lines 320–322](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Analysis/InnerProductSpace/Spectrum.lean#L320-L322)

```lean
theorem hasEigenvalue_eigenvalues (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    HasEigenvalue T (hT.eigenvalues hn i) :=
  Module.End.hasEigenvalue_of_hasEigenvector (hT.hasEigenvector_eigenvectorBasis hn i)
```

## Forbidden copies: `F.Free G`

A homomorphism preserves adjacency. A `Copy` additionally requires
injectivity; it does not require preservation of nonadjacency. Thus these
copies need not be induced.

[Mathlib/Combinatorics/SimpleGraph/Maps.lean, lines 290–294](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Maps.lean#L290-L294)

```lean
/-- A graph homomorphism is a map on vertex sets that respects adjacency relations.

The notation `G →g G'` represents the type of graph homomorphisms. -/
abbrev Hom :=
  RelHom G.Adj G'.Adj
```

[Mathlib/Combinatorics/SimpleGraph/Copy.lean, lines 83–87](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L83-L87)

```lean
/-- The type of copies as a subtype of *injective* homomorphisms. -/
structure Copy (H : SimpleGraph W) (G : SimpleGraph V) where
  /-- A copy gives rise to a homomorphism. -/
  toHom : H →g G
  injective' : Injective toHom
```

[Mathlib/Combinatorics/SimpleGraph/Copy.lean, lines 236–241](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L236-L241)

```lean
/-- The relation `IsContained H G`, `H ⊑ G` says that `G` contains a copy of `H`.

This is equivalent to the existence of an isomorphism from `H` to a subgraph of `G`. -/
abbrev IsContained (H : SimpleGraph W) (G : SimpleGraph V) := Nonempty (Copy H G)

@[inherit_doc] scoped infixl:50 " ⊑ " => SimpleGraph.IsContained
```

[Mathlib/Combinatorics/SimpleGraph/Copy.lean, lines 371–372](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L371-L372)

```lean
/-- `H.Free G` means that `G` does not contain a copy of `H`. -/
abbrev Free (H : SimpleGraph W) (G : SimpleGraph V) := ¬H ⊑ G
```

## Chromatic number

A proper coloring is a homomorphism to a complete graph: adjacent vertices
receive distinct colors. `Colorable n` permits at most `n` colors, and
`chromaticNumber` takes the infimum in the extended naturals `ℕ∞`.

[Mathlib/Combinatorics/SimpleGraph/Basic.lean, lines 330–332](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L330-L332)

```lean
/-- The complete graph on a type `V` is the simple graph with all pairs of distinct vertices. -/
@[wikidata Q45715]
abbrev completeGraph (V : Type u) : SimpleGraph V := ⊤
```

[Mathlib/Combinatorics/SimpleGraph/Basic.lean, lines 337–339](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L337-L339)

```lean
@[simp]
theorem top_adj (v w : V) : (⊤ : SimpleGraph V).Adj v w ↔ v ≠ w :=
  Iff.rfl
```

[Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean, lines 71–74](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean#L71-L74)

```lean
/-- An `α`-coloring of a simple graph `G` is a homomorphism of `G` into the complete graph on `α`.
This is also known as a proper coloring.
-/
abbrev Coloring (α : Type v) := G →g completeGraph α
```

[Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean, lines 161–163](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean#L161-L163)

```lean
variable (G) in
/-- Whether a graph can be colored by at most `n` colors. -/
def Colorable (n : ℕ) : Prop := Nonempty (G.Coloring (Fin n))
```

[Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean, lines 207–212](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean#L207-L212)

```lean
variable (G) in
/-- The chromatic number of a graph is the minimal number of colors needed to color it.
This is `⊤` (infinity) iff `G` isn't colorable with finitely many colors.

If `G` is colorable, then `ENat.toNat G.chromaticNumber` is the `ℕ`-valued chromatic number. -/
noncomputable def chromaticNumber : ℕ∞ := ⨅ n ∈ Set.ofPred G.Colorable, (n : ℕ∞)
```

## Edge count: `G.edgeFinset.card`

Edges are unordered adjacent vertex pairs (`Sym2 V`); `edgeFinset` is their
finite set, whose cardinality is the edge count.

[Mathlib/Combinatorics/SimpleGraph/Basic.lean, lines 468–487](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L468-L487)

```lean

/-- The edges of G consist of the unordered pairs of vertices related by
`G.Adj`. This is the order embedding; for the edge set of a particular graph, see
`SimpleGraph.edgeSet`.

The way `edgeSet` is defined is such that `mem_edgeSet` is proved by `Iff.rfl`.
(That is, `s(v, w) ∈ G.edgeSet` is definitionally equal to `G.Adj v w`.)
-/
-- Porting note: We need a separate definition so that dot notation works.
def edgeSetEmbedding (V : Type*) : SimpleGraph V ↪o Set (Sym2 V) :=
  OrderEmbedding.ofMapLEIff (fun G => Sym2.fromRel G.symm) fun _ _ =>
    ⟨fun h a b => @h s(a, b), fun h e => Sym2.ind @h e⟩

/-- `G.edgeSet` is the edge set for `G`.
This is an abbreviation for `edgeSetEmbedding G` that permits dot notation. -/
abbrev edgeSet (G : SimpleGraph V) : Set (Sym2 V) := edgeSetEmbedding V G

@[simp]
theorem mem_edgeSet : s(v, w) ∈ G.edgeSet ↔ G.Adj v w :=
  Iff.rfl
```

[Mathlib/Combinatorics/SimpleGraph/Finite.lean, lines 58–60](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L58-L60)

```lean
/-- The `edgeSet` of the graph as a `Finset`. -/
def edgeFinset : Finset (Sym2 V) :=
  Set.toFinset G.edgeSet
```

## Maximum degree

The degree counts adjacent vertices. `maxDegree` takes the maximum over
vertices, with value zero when there are no vertices.

[Mathlib/Combinatorics/SimpleGraph/Basic.lean, lines 455–456](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L455-L456)

```lean
/-- `G.neighborSet v` is the set of vertices adjacent to `v` in `G`. -/
def neighborSet (v : V) : Set V := {w | G.Adj v w}
```

[Mathlib/Combinatorics/SimpleGraph/Finite.lean, lines 167–170](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L167-L170)

```lean
/-- `G.neighborFinset v` is the `Finset` version of `G.neighborSet v` in case `G` is
locally finite at `v`. -/
def neighborFinset : Finset V :=
  (G.neighborSet v).toFinset
```

[Mathlib/Combinatorics/SimpleGraph/Finite.lean, lines 241–242](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L241-L242)

```lean
/-- `G.degree v` is the number of vertices adjacent to `v`. -/
def degree : ℕ := #(G.neighborFinset v)
```

[Mathlib/Combinatorics/SimpleGraph/Finite.lean, lines 493–497](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L493-L497)

```lean
/-- The maximum degree of all vertices (and `0` if there are no vertices).
The key properties of this are given in `exists_maximal_degree_vertex`, `degree_le_maxDegree`
and `maxDegree_le_of_forall_degree_le`. -/
def maxDegree [DecidableRel G.Adj] : ℕ :=
  WithBot.unbotD 0 (univ.image fun v => G.degree v).max
```

## License and source attribution

Mathlib is released under the [Apache License, Version 2.0](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/LICENSE),
also supplied as this repository's [LICENSE](LICENSE). The original copyright
and author notices are retained below. Excerpt text is unmodified.

Released under Apache 2.0 license as described in the file LICENSE.

| Source file | Copyright notice | Author notice |
|---|---|---|
| [Combinatorics/SimpleGraph/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L1-L5) | Copyright (c) 2020 Aaron Anderson, Jalex Stark, Kyle Miller. All rights reserved. | Authors: Aaron Anderson, Jalex Stark, Kyle Miller, Alena Gusakov, Hunter Monroe |
| [Combinatorics/SimpleGraph/AdjMatrix.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/AdjMatrix.lean#L1-L5) | Copyright (c) 2020 Aaron Anderson. All rights reserved. | Authors: Aaron Anderson, Jalex Stark, Kyle Miller, Lu-Ming Zhang |
| [Combinatorics/SimpleGraph/LapMatrix.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean#L1-L5) | Copyright (c) 2023 Adrian Wüthrich. All rights reserved. | Authors: Adrian Wüthrich |
| [Analysis/Matrix/Spectrum.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Analysis/Matrix/Spectrum.lean#L1-L5) | Copyright (c) 2022 Alexander Bentkamp. All rights reserved. | Authors: Alexander Bentkamp |
| [Analysis/InnerProductSpace/Spectrum.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Analysis/InnerProductSpace/Spectrum.lean#L1-L5) | Copyright (c) 2021 Heather Macbeth. All rights reserved. | Authors: Heather Macbeth |
| [Combinatorics/SimpleGraph/Maps.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Maps.lean#L1-L5) | Copyright (c) 2021 Hunter Monroe. All rights reserved. | Authors: Hunter Monroe, Kyle Miller |
| [Combinatorics/SimpleGraph/Copy.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L1-L5) | Copyright (c) 2023 Yaël Dillies, Mitchell Horner. All rights reserved. | Authors: Yaël Dillies, Mitchell Horner |
| [Combinatorics/SimpleGraph/Coloring/Vertex.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean#L1-L5) | Copyright (c) 2021 Arthur Paulino. All rights reserved. | Authors: Arthur Paulino, Kyle Miller |
| [Combinatorics/SimpleGraph/Finite.lean](https://github.com/leanprover-community/mathlib4/blob/c55e6e786f49471c72fbddbec5415808896aec1e/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L1-L5) | Copyright (c) 2020 Aaron Anderson, Jalex Stark, Kyle Miller. All rights reserved. | Authors: Aaron Anderson, Jalex Stark, Kyle Miller, Alena Gusakov |
