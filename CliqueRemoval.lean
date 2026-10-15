/-
Copyright (c) 2026 Shaik Idris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shaik Idris

The reduced-edge covering and equipartition estimates below adapt the corresponding
Mathlib triangle-removal arguments of Yaël Dillies and Bhavik Mehta.
-/
module

public import CliqueRemovalInterface
public import CliqueCounting
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Tactic

@[expose] public section

namespace KKPAsymptotic
open Finset Fintype Nat SzemerediRegularity
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The uniform product law counts labelled homomorphisms, including all source labels. -/
theorem homDensity_uniform_eq (k : ℕ) :
    homDensity (⊤ : SimpleGraph (Fin k)) G (fun _ => 1 / (Fintype.card V : ℝ)) =
      ((Finset.univ.filter (AdjacencyPreserving (⊤ : SimpleGraph (Fin k)) G)).card : ℝ) *
        (1 / (Fintype.card V : ℝ)) ^ k := by
  simp only [homDensity, assignmentMass, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Finset.sum_filter]
  simp

omit [DecidableEq V] in
/-- The ordered uniform deletion cost is the normalized number of deleted ordered pairs. -/
theorem orderedDeletion_uniform_eq (H : SimpleGraph V) :
    (∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then
      (1 / (Fintype.card V : ℝ)) ^ 2 else 0) =
    (((Finset.univ ×ˢ Finset.univ).filter (fun xy : V × V =>
      G.Adj xy.1 xy.2 ∧ ¬H.Adj xy.1 xy.2)).card : ℝ) *
        (1 / (Fintype.card V : ℝ)) ^ 2 := by
  calc
    _ = ∑ xy ∈ (Finset.univ ×ˢ Finset.univ),
        if G.Adj xy.1 xy.2 ∧ ¬H.Adj xy.1 xy.2 then
          (1 / (Fintype.card V : ℝ)) ^ 2 else 0 :=
      (Finset.sum_product _ _ _).symm
    _ = _ := ?_
  rw [← Finset.sum_filter]
  simp

variable {G} {P : Finpartition (univ : Finset V)} {ρ d : ℝ}

/-- Cover every discarded ordered edge by an irregular pair, a diagonal part, or a sparse pair. -/
theorem unreduced_edges_subset_general :
    (univ ×ˢ univ).filter (fun xy : V × V =>
      G.Adj xy.1 xy.2 ∧ ¬(G.regularityReduced P ρ d).Adj xy.1 xy.2) ⊆
      (P.nonUniforms G ρ).biUnion (fun (U, W) => U ×ˢ W) ∪
        P.parts.biUnion offDiag ∪
        (P.sparsePairs G d).biUnion (fun (U, W) => G.interedges U W) := by
  rintro ⟨x, y⟩
  simp only [mem_filter, SimpleGraph.regularityReduced_adj, not_and, not_exists,
    not_le, mem_biUnion, mem_union, mem_product, Prod.exists, mem_offDiag, and_imp,
    or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs,
    SimpleGraph.mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨W, hW, hy⟩ := P.exists_mem hy
  obtain rfl | hUW := eq_or_ne U W
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases h₂ : G.IsUniform ρ U W
  · exact Or.inr <| Or.inr
      ⟨U, W, hU, hW, hUW, h' _ hU _ hW hx hy hUW h₂, hx, hy, h⟩
  · exact Or.inl ⟨U, W, hU, hW, hUW, h₂, hx, hy⟩

/-- Reduced graphs have few deleted ordered edges for independent regularity and density scales. -/
theorem reduced_deleted_pairs_lt [Nonempty V] {ε : ℝ} (hε : 0 < ε)
    (hρ : 0 < ρ) (hd : 0 ≤ d) (hρsmall : ρ ≤ ε / 16) (hdsmall : d ≤ ε / 16)
    (hP : P.IsEquipartition) (hPu : P.IsUniform G ρ)
    (hPl : 8 / ε ≤ (P.parts.card : ℝ)) :
    (((univ ×ˢ univ).filter (fun xy : V × V =>
      G.Adj xy.1 xy.2 ∧ ¬(G.regularityReduced P ρ d).Adj xy.1 xy.2)).card : ℝ) <
      ε * (Fintype.card V : ℝ) ^ 2 := by
  let A := (P.nonUniforms G ρ).biUnion fun (U, W) => U ×ˢ W
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G d).biUnion fun (U, W) => G.interedges U W
  have hb : (#B : ℝ) ≤ ε / 4 * (Fintype.card V : ℝ) ^ 2 := by
    have hp : 4 / (ε / 2) ≤ (P.parts.card : ℝ) := by
      have heq : 4 / (ε / 2) = 8 / ε := by ring
      rwa [heq]
    have hh := hP.card_biUnion_offDiag_le (by positivity : 0 < ε / 2) hp
    change (#B : ℝ) ≤ _ at hh
    simpa only [Finset.card_univ, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hh
  have hc : (#C : ℝ) ≤ 4 * d * (Fintype.card V : ℝ) ^ 2 := by
    simpa [C] using hP.card_interedges_sparsePairs_le (G := G) hd
  have ha : (#A : ℝ) < 4 * ρ * (Fintype.card V : ℝ) ^ 2 := by
    simpa [A] using hP.sum_nonUniforms_lt univ_nonempty hρ hPu
  calc
    _ ≤ (#(A ∪ B ∪ C) : ℝ) := by
      exact_mod_cast card_le_card (unreduced_edges_subset_general (G := G) (P := P))
    _ ≤ (#A : ℝ) + #B + #C := by
      exact_mod_cast (card_union_le (A ∪ B) C).trans
        (Nat.add_le_add_right (card_union_le A B) _)
    _ < (4 * ρ + ε / 4 + 4 * d) * (Fintype.card V : ℝ) ^ 2 := by
      nlinarith
    _ ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
      gcongr
      linarith

/-- Every nonempty part of a bounded equipartition has a uniform positive relative size. -/
theorem equipartition_part_card_lower {s : Finset V} {M : ℕ}
    (hP : P.IsEquipartition) (hPM : #P.parts ≤ M) (hs : s ∈ P.parts) :
    Fintype.card V / (2 * M : ℝ) ≤ #s := by
  cases isEmpty_or_nonempty V
  · simp [Fintype.card_eq_zero]
  have hp : 0 < #P.parts := Finset.Nonempty.card_pos ⟨_, hs⟩
  have hn : #P.parts ≤ Fintype.card V := by simpa using P.card_parts_le_card
  have havg : Fintype.card V < 2 * #P.parts * (Fintype.card V / #P.parts) := by
    rw [mul_assoc, two_mul, ← add_lt_add_iff_right (Fintype.card V % #P.parts),
      add_right_comm, add_assoc, Nat.mod_add_div, add_comm, add_lt_add_iff_right]
    exact (Nat.mod_lt _ hp).trans_le (by
      simpa only [Nat.mul_one] using
        (Nat.mul_le_mul_left _ ((Nat.one_le_div_iff hp).2 hn)))
  calc
    _ ≤ Fintype.card V / (2 * #P.parts : ℝ) := by gcongr
    _ ≤ ↑(Fintype.card V / #P.parts) :=
      (div_le_iff₀' (by positivity)).2 (by exact_mod_cast havg.le)
    _ ≤ (#s : ℝ) := by exact_mod_cast hP.average_le_card_part hs

/-- A clique in the reduced graph selects original regular dense partition pairs. -/
theorem reduced_clique_parts {k : ℕ}
    (h : ¬(G.regularityReduced P ρ d).CliqueFree k) :
    ∃ s : Fin k → Finset V, (∀ i, s i ∈ P.parts) ∧
      (∀ i j, i ≠ j → G.IsUniform ρ (s i) (s j)) ∧
      (∀ i j, i ≠ j → d ≤ G.edgeDensity (s i) (s j)) := by
  let e := (G.regularityReduced P ρ d).topEmbeddingOfNotCliqueFree h
  let s : Fin k → Finset V := fun i => P.part (e i)
  have hs : ∀ i, s i ∈ P.parts := fun i => P.part_mem.mpr (Finset.mem_univ _)
  have hp (i j : Fin k) (hij : i ≠ j) :
      G.IsUniform ρ (s i) (s j) ∧ d ≤ G.edgeDensity (s i) (s j) := by
    have he : (G.regularityReduced P ρ d).Adj (e i) (e j) :=
      e.toHom.map_adj (by simpa using hij)
    obtain ⟨_, U, hU, W, hW, hi, hj, _, hu, hd⟩ := he
    have hi' : s i = U := P.part_eq_of_mem hU hi
    have hj' : s j = W := P.part_eq_of_mem hW hj
    simpa only [hi', hj'] using And.intro hu hd
  exact ⟨s, hs, fun i j hij => (hp i j hij).1, fun i j hij => (hp i j hij).2⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- One genuine clique already contributes one full labelled assignment. -/
theorem one_le_card_homAssignments_of_not_cliqueFree {k : ℕ} (h : ¬G.CliqueFree k) :
    1 ≤ (Finset.univ.filter (AdjacencyPreserving (⊤ : SimpleGraph (Fin k)) G)).card := by
  let e := G.topEmbeddingOfNotCliqueFree h
  apply Finset.Nonempty.card_pos
  refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact fun {_ _} h => e.toHom.map_adj h

/-- Transversal cliques are counted by the original labelled homomorphism event. -/
theorem card_transversalCliques_le_homAssignments {k : ℕ} (s : Fin k → Finset V) :
    (CliqueCounting.transversalCliques G s).card ≤
      (Finset.univ.filter (AdjacencyPreserving (⊤ : SimpleGraph (Fin k)) G)).card := by
  apply Finset.card_le_card
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro i j hij
  exact ((CliqueCounting.mem_transversalCliques G).mp hf).2 i j (by simpa using hij)

/-- A clique in a regularity reduction forces a positive uniform homomorphism density. -/
theorem homDensity_lower_of_reduced_clique [Nonempty V] {k M : ℕ} {c τ : ℝ}
    (hM : 0 < M) (hc : 0 ≤ c) (hρτ : ρ ≤ τ)
    (hcount : ∀ s : Fin k → Finset V,
      (∀ i j, i ≠ j → G.IsUniform τ (s i) (s j)) →
      (∀ i j, i ≠ j → d ≤ G.edgeDensity (s i) (s j)) →
      c * (∏ i, ((s i).card : ℝ)) ≤ (CliqueCounting.transversalCliques G s).card)
    (hP : P.IsEquipartition) (hPM : P.parts.card ≤ M)
    (hclique : ¬(G.regularityReduced P ρ d).CliqueFree k) :
    c / (2 * M : ℝ) ^ k ≤
      homDensity (⊤ : SimpleGraph (Fin k)) G (fun _ => 1 / (Fintype.card V : ℝ)) := by
  obtain ⟨s, hs, hu, hd⟩ := reduced_clique_parts hclique
  have hct := hcount s (fun i j hij => (hu i j hij).mono hρτ) hd
  have hprod : (Fintype.card V / (2 * M : ℝ)) ^ k ≤ ∏ i, ((s i).card : ℝ) := by
    calc
      _ = ∏ _i : Fin k, Fintype.card V / (2 * M : ℝ) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (by intros; positivity)
        (fun i _ => equipartition_part_card_lower hP hPM (hs i))
  have hcards : c * (Fintype.card V / (2 * M : ℝ)) ^ k ≤
      ((Finset.univ.filter (AdjacencyPreserving (⊤ : SimpleGraph (Fin k)) G)).card : ℝ) :=
    (mul_le_mul_of_nonneg_left hprod hc).trans
      (hct.trans (by exact_mod_cast card_transversalCliques_le_homAssignments (G := G) s))
  rw [homDensity_uniform_eq]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  calc
    _ = (c * (Fintype.card V / (2 * M : ℝ)) ^ k) *
        (1 / (Fintype.card V : ℝ)) ^ k := by
      rw [div_pow, one_div_pow]
      field_simp [hn, hm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcards (by positivity)

/-- Ordinary removal for every fixed clique, with a size-independent homomorphism threshold. -/
theorem ordinaryHomCliqueRemoval (k : ℕ) (hk : 2 ≤ k) : OrdinaryHomCliqueRemoval k := by
  intro ε hε
  let e : ℝ := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  let d : ℝ := e / 16
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  obtain ⟨τ, hτ, c, hc, hcount⟩ :=
    CliqueCounting.exists_transversal_clique_counting k d hd hd1
  let ρ : ℝ := min τ (e / 16)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρτ : ρ ≤ τ := min_le_left _ _
  have hρe : ρ ≤ e / 16 := min_le_right _ _
  let l : ℕ := ⌈8 / e⌉₊
  have hl : 8 / e ≤ (l : ℝ) := Nat.le_ceil _
  have hlpos : 0 < l := by
    have : 0 < (l : ℝ) := (by positivity : (0 : ℝ) < 8 / e).trans_le hl
    exact_mod_cast this
  let M : ℕ := SzemerediRegularity.bound ρ l
  have hM : 0 < M := SzemerediRegularity.bound_pos _ _
  let δ : ℝ := min (((1 / (l : ℝ)) ^ k) / 2) ((c / (2 * M : ℝ) ^ k) / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro V _ _ G _ hG
  cases isEmpty_or_nonempty V
  · refine ⟨G, le_rfl, G.cliqueFree_of_card_lt ?_, ?_⟩
    · simpa only [Fintype.card_eq_zero] using (by omega : 0 < k)
    · simpa using hε.le
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  rcases le_total (Fintype.card V) l with hnl | hln
  · have hfree : G.CliqueFree k := by
      by_contra hnfree
      have hcard := one_le_card_homAssignments_of_not_cliqueFree hnfree
      have hinv : 1 / (l : ℝ) ≤ 1 / (Fintype.card V : ℝ) :=
        one_div_le_one_div_of_le hn (by exact_mod_cast hnl)
      have hpow : (1 / (l : ℝ)) ^ k ≤ (1 / (Fintype.card V : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hinv k
      have hlow : (1 / (l : ℝ)) ^ k ≤
          homDensity (⊤ : SimpleGraph (Fin k)) G (fun _ => 1 / (Fintype.card V : ℝ)) := by
        rw [homDensity_uniform_eq]
        exact hpow.trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show (1 : ℝ) ≤ _ by exact_mod_cast hcard) (by positivity :
              0 ≤ (1 / (Fintype.card V : ℝ)) ^ k))
      have hupper : δ ≤ ((1 / (l : ℝ)) ^ k) / 2 := min_le_left _ _
      have hpos : 0 < (1 / (l : ℝ)) ^ k := by positivity
      linarith
    exact ⟨G, le_rfl, hfree, by simpa using hε.le⟩
  obtain ⟨P, hP, hPl, hPM, hPu⟩ := szemeredi_regularity G hρ hln
  let H := G.regularityReduced P ρ d
  have hfree : H.CliqueFree k := by
    by_contra hnot
    have hlow := homDensity_lower_of_reduced_clique (G := G) hM hc.le hρτ
      (hcount G) hP hPM hnot
    have hupper : δ ≤ (c / (2 * M : ℝ) ^ k) / 2 := min_le_right _ _
    have hpos : 0 < c / (2 * M : ℝ) ^ k := by positivity
    linarith
  refine ⟨H, SimpleGraph.regularityReduced_le, hfree, ?_⟩
  rw [orderedDeletion_uniform_eq]
  have hPl' : 8 / e ≤ (P.parts.card : ℝ) := hl.trans (by exact_mod_cast hPl)
  have hdel := reduced_deleted_pairs_lt (G := G) he hρ hd.le hρe (le_refl d)
    hP hPu hPl'
  change (((univ ×ˢ univ).filter (fun xy : V × V =>
    G.Adj xy.1 xy.2 ∧ ¬H.Adj xy.1 xy.2)).card : ℝ) <
      e * (Fintype.card V : ℝ) ^ 2 at hdel
  have hcost := mul_le_mul_of_nonneg_right hdel.le
    (by positivity : 0 ≤ (1 / (Fintype.card V : ℝ)) ^ 2)
  have heq : (e * (Fintype.card V : ℝ) ^ 2) *
      (1 / (Fintype.card V : ℝ)) ^ 2 = e := by field_simp
  rw [heq] at hcost
  convert hcost.trans heε using 1
  apply congrArg (fun s : Finset (V × V) =>
    (s.card : ℝ) * (1 / (Fintype.card V : ℝ)) ^ 2)
  ext xy
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]

end KKPAsymptotic
