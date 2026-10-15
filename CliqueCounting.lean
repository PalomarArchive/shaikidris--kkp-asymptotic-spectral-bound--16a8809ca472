/-
Copyright (c) 2026 Shaik Idris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shaik Idris
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Counting
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Counting cliques across regular pairs

The bad-vertex estimate follows the proof of the triangle counting lemma of
Yaël Dillies and Bhavik Mehta in Mathlib, generalized to a candidate subset.
The induction retains regularity of the original pairs through a slicing lemma.
-/

@[expose] public section

open Finset Fintype

namespace CliqueCounting

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Vertices whose degree into a specified target set falls below the expected density. -/
noncomputable def badVertices (ε : ℝ) (s t : Finset α) : Finset α :=
  {x ∈ s | (#{y ∈ t | G.Adj x y} : ℝ) < (G.edgeDensity s t - ε) * #t}

lemma card_interedges_badVertices_le {ε : ℝ} {s t : Finset α} :
    (#(Rel.interedges G.Adj (badVertices G ε s t) t) : ℝ) ≤
      #(badVertices G ε s t) * #t * (G.edgeDensity s t - ε) := by
  classical
  refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
    card_biUnion_le).trans ?_
  simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (#t : ℝ)]
  exact sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2.le

lemma card_badVertices_le {ε : ℝ} {s t : Finset α}
    (dst : 2 * ε ≤ G.edgeDensity s t) (hst : G.IsUniform ε s t) :
    (#(badVertices G ε s t) : ℝ) ≤ #s * ε := by
  have hε : ε ≤ 1 := (le_mul_of_one_le_left hst.pos.le (by simp)).trans
    (dst.trans <| mod_cast G.edgeDensity_le_one s t)
  by_contra! h
  have hclose := hst (filter_subset _ _) (Subset.rfl : t ⊆ t) h.le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hε)
  have hden : (G.edgeDensity (badVertices G ε s t) t : ℝ) ≤
      G.edgeDensity s t - ε := by
    rw [SimpleGraph.edgeDensity_def]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) (sub_nonneg_of_le <| by linarith [hst.pos]) ?_
    rw [mul_comm]
    exact card_interedges_badVertices_le G
  change |(G.edgeDensity (badVertices G ε s t) t : ℝ) - G.edgeDensity s t| < ε at hclose
  rw [abs_sub_lt_iff] at hclose
  linarith

omit [DecidableEq α] in
/-- Slicing with an explicit lower bound on the relative sizes of both subsets. -/
lemma uniform_slice {ε ε' a : ℝ} {s t s' t' : Finset α}
    (h : G.IsUniform ε s t) (_ha : 0 ≤ a)
    (he : ε ≤ a) (he' : ε ≤ a * ε') (he2 : 2 * ε ≤ ε')
    (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hsc : (#s : ℝ) * a ≤ #s') (htc : (#t : ℝ) * a ≤ #t') :
    G.IsUniform ε' s' t' := by
  have hep : 0 < ε' := lt_of_lt_of_le (by linarith [h.pos] : 0 < 2 * ε) he2
  have hbase := h hs ht (by nlinarith [Nat.cast_nonneg (α := ℝ) #s])
    (by nlinarith [Nat.cast_nonneg (α := ℝ) #t])
  intro u hu v hv huc hvc
  have huc' : (#s : ℝ) * ε ≤ #u := by
    calc
      (#s : ℝ) * ε ≤ #s * (a * ε') := mul_le_mul_of_nonneg_left he' (by positivity)
      _ ≤ #s' * ε' := by nlinarith
      _ ≤ #u := huc
  have hvc' : (#t : ℝ) * ε ≤ #v := by
    calc
      (#t : ℝ) * ε ≤ #t * (a * ε') := mul_le_mul_of_nonneg_left he' (by positivity)
      _ ≤ #t' * ε' := by nlinarith
      _ ≤ #v := hvc
  have hsmall := h (hu.trans hs) (hv.trans ht) huc' hvc'
  calc
    |(G.edgeDensity u v : ℝ) - G.edgeDensity s' t'| ≤
        |(G.edgeDensity u v : ℝ) - G.edgeDensity s t| +
          |(G.edgeDensity s t : ℝ) - G.edgeDensity s' t'| := abs_sub_le _ _ _
    _ < ε + ε := add_lt_add hsmall (by simpa [abs_sub_comm] using hbase)
    _ ≤ ε' := by linarith

/-- Labelled cliques, with label `i` taking its value in the `i`th part. -/
noncomputable def transversalCliques : {n : ℕ} → (Fin n → Finset α) →
    Finset (Fin n → α)
  | 0, _ => {Fin.elim0}
  | _ + 1, s => (s 0).biUnion fun x ↦
      (transversalCliques (fun i ↦ {y ∈ s i.succ | G.Adj x y})).image (Fin.cons x)

lemma mem_transversalCliques {n : ℕ} {s : Fin n → Finset α} {f : Fin n → α} :
    f ∈ transversalCliques G s ↔
      (∀ i, f i ∈ s i) ∧ (∀ i j, i ≠ j → G.Adj (f i) (f j)) := by
  induction n with
  | zero => simp [transversalCliques, Subsingleton.elim f Fin.elim0]
  | succ n ih =>
    simp only [transversalCliques, mem_biUnion, mem_image, ih]
    constructor
    · rintro ⟨x, hx, f', ⟨hf', hadj⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro i
        exact Fin.cases hx (fun j ↦ (mem_filter.1 (hf' j)).1) i
      · intro i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · intro j
          refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
          exact (mem_filter.1 (hf' j')).2
        · intro j
          refine Fin.cases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
          · exact (mem_filter.1 (hf' i')).2.symm
          · exact hadj i' j' (fun he ↦ h (congrArg Fin.succ he))
    · rintro ⟨hf, hadj⟩
      refine ⟨f 0, hf 0, Fin.tail f, ⟨?_, ?_⟩, ?_⟩
      · intro i
        exact mem_filter.2 ⟨hf i.succ, hadj 0 i.succ (Fin.succ_ne_zero i).symm⟩
      · intro i j hij
        exact hadj i.succ j.succ (by simpa)
      · exact Fin.cons_self_tail f

lemma card_transversalCliques_succ {n : ℕ} (s : Fin (n + 1) → Finset α) :
    #(transversalCliques G s) = ∑ x ∈ s 0,
      #(transversalCliques G (fun i : Fin n ↦ {y ∈ s i.succ | G.Adj x y})) := by
  rw [transversalCliques, card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    apply card_image_of_injective
    intro f g he
    funext i
    exact congrFun he i.succ
  · intro x hx y hy hxy
    apply Finset.disjoint_left.2
    intro f hf hg
    obtain ⟨f', _, rfl⟩ := mem_image.1 hf
    obtain ⟨g', _, he⟩ := mem_image.1 hg
    exact hxy (by simpa using (congrFun he 0).symm)

/-- Forgetting the parts includes transversal cliques into all labelled complete-graph maps. -/
lemma transversalCliques_subset_completeMaps [Fintype α] {n : ℕ} (s : Fin n → Finset α) :
    transversalCliques G s ⊆
      {f ∈ (univ : Finset (Fin n → α)) | ∀ i j, i ≠ j → G.Adj (f i) (f j)} := by
  intro f hf
  exact mem_filter.2 ⟨mem_univ _, (mem_transversalCliques G).1 hf |>.2⟩

set_option maxHeartbeats 800000 in
/-- Every fixed clique has a positive transversal density across sufficiently regular,
dense pairs. The regularity and counting constants depend only on the size and density. -/
theorem exists_transversal_clique_counting (k : ℕ) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
        (s : Fin k → Finset α),
        (∀ i j, i ≠ j → G.IsUniform ε (s i) (s j)) →
        (∀ i j, i ≠ j → d ≤ G.edgeDensity (s i) (s j)) →
        c * (∏ i, (#(s i) : ℝ)) ≤ #(transversalCliques G s) := by
  induction k generalizing d with
  | zero =>
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    intro α _ G _ s hu hden
    simp [transversalCliques]
  | succ n ih =>
    let a := d / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have ha1 : a ≤ 1 := by dsimp [a]; linarith
    obtain ⟨ε', hε', c', hc', hcount⟩ := ih a ha ha1
    let ε := min a (min (a * ε') (min (ε' / 2) (1 / (2 * (n + 1)))))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hea : ε ≤ a := min_le_left _ _
    have heprod : ε ≤ a * ε' := (min_le_right _ _).trans (min_le_left _ _)
    have he2 : 2 * ε ≤ ε' := by
      have : ε ≤ ε' / 2 := (min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hen : (n : ℝ) * ε ≤ 1 / 2 := by
      have he : ε ≤ 1 / (2 * ((n : ℝ) + 1)) := (min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))
      have hn : 0 < 2 * ((n : ℝ) + 1) := by positivity
      have := (le_div_iff₀ hn).1 he
      nlinarith
    refine ⟨ε, hε, c' / 2 * a ^ n, by positivity, ?_⟩
    intro α _ G _ s hu hden
    classical
    let bad : Finset α := univ.biUnion fun i : Fin n ↦
      badVertices G ε (s 0) (s i.succ)
    let good := s 0 \ bad
    have hbadsub : bad ⊆ s 0 := by
      intro x hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.1 hx
      exact (mem_filter.1 hi).1
    have hbad : (#bad : ℝ) ≤ (n : ℝ) * (#(s 0) * ε) := by
      calc
        (#bad : ℝ) ≤ ∑ i : Fin n, (#(badVertices G ε (s 0) (s i.succ)) : ℝ) := by
          exact_mod_cast card_biUnion_le
        _ ≤ ∑ _i : Fin n, (#(s 0) : ℝ) * ε := by
          apply sum_le_sum
          intro i hi
          apply card_badVertices_le G
          · exact le_trans (by dsimp [a] at hea; linarith)
              (hden 0 i.succ (Fin.succ_ne_zero i).symm)
          · exact hu 0 i.succ (Fin.succ_ne_zero i).symm
        _ = (n : ℝ) * (#(s 0) * ε) := by simp
    have hgood : (#(s 0) : ℝ) / 2 ≤ #good := by
      dsimp [good]
      rw [card_sdiff_of_subset hbadsub, Nat.cast_sub (card_le_card hbadsub)]
      nlinarith [mul_le_mul_of_nonneg_right hen (Nat.cast_nonneg (α := ℝ) #(s 0))]
    have hchild (x : α) (hx : x ∈ good) :
        c' * a ^ n * (∏ i : Fin n, (#(s i.succ) : ℝ)) ≤
          #(transversalCliques G (fun i : Fin n ↦ {y ∈ s i.succ | G.Adj x y})) := by
      let t : Fin n → Finset α := fun i ↦ {y ∈ s i.succ | G.Adj x y}
      have hsize (i : Fin n) : (#(s i.succ) : ℝ) * a ≤ #(t i) := by
        have hnot : x ∉ badVertices G ε (s 0) (s i.succ) := by
          intro hi
          exact (mem_sdiff.1 hx).2 (mem_biUnion.2 ⟨i, mem_univ _, hi⟩)
        have hdeg : (G.edgeDensity (s 0) (s i.succ) - ε) * #(s i.succ) ≤ #(t i) := by
          have hxs := (mem_sdiff.1 hx).1
          simpa only [badVertices, mem_filter, hxs, true_and, not_lt, t] using hnot
        have hlow := hden 0 i.succ (Fin.succ_ne_zero i).symm
        have he : a ≤ G.edgeDensity (s 0) (s i.succ) - ε := by
          change d / 2 ≤ G.edgeDensity (s 0) (s i.succ) - ε
          have hea' : ε ≤ d / 2 := hea
          linarith only [hea', hlow]
        nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) #(s i.succ))]
      have htuniform (i j : Fin n) (hij : i ≠ j) : G.IsUniform ε' (t i) (t j) :=
        uniform_slice G (hu i.succ j.succ (by simpa)) ha.le hea heprod he2
          (filter_subset _ _) (filter_subset _ _) (hsize i) (hsize j)
      have htdense (i j : Fin n) (hij : i ≠ j) : a ≤ G.edgeDensity (t i) (t j) := by
        have hclose := hu i.succ j.succ (by simpa) (filter_subset (G.Adj x) _)
          (filter_subset (G.Adj x) _)
          ((mul_le_mul_of_nonneg_left hea (Nat.cast_nonneg (α := ℝ) #(s i.succ))).trans (hsize i))
          ((mul_le_mul_of_nonneg_left hea (Nat.cast_nonneg (α := ℝ) #(s j.succ))).trans (hsize j))
        have hdense := hden i.succ j.succ (by simpa)
        change |(G.edgeDensity (t i) (t j) : ℝ) - G.edgeDensity (s i.succ) (s j.succ)| < ε at hclose
        rw [abs_sub_lt_iff] at hclose
        change d / 2 ≤ _
        have hea' : ε ≤ d / 2 := hea
        linarith only [hclose.2, hdense, hea']
      refine le_trans ?_ (hcount G t htuniform htdense)
      have hp := prod_le_prod₀ (fun i (_ : i ∈ (univ : Finset (Fin n))) ↦
        mul_nonneg (Nat.cast_nonneg (α := ℝ) #(s i.succ)) ha.le)
        (fun i (_ : i ∈ (univ : Finset (Fin n))) ↦ hsize i)
      rw [prod_mul_distrib] at hp
      simp only [prod_const, card_univ, Fintype.card_fin] at hp
      convert mul_le_mul_of_nonneg_left hp hc'.le using 1
      ring
    calc
      c' / 2 * a ^ n * (∏ i, (#(s i) : ℝ)) =
          (#(s 0) / 2) * (c' * a ^ n * ∏ i : Fin n, (#(s i.succ) : ℝ)) := by
        rw [Fin.prod_univ_succ]
        ring
      _ ≤ (#good : ℝ) * (c' * a ^ n * ∏ i : Fin n, (#(s i.succ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hgood
          (mul_nonneg (mul_nonneg hc'.le (pow_nonneg ha.le n))
            (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      _ ≤ ∑ x ∈ good,
          (#(transversalCliques G (fun i : Fin n ↦ {y ∈ s i.succ | G.Adj x y})) : ℝ) := by
        simpa only [nsmul_eq_mul] using
          (card_nsmul_le_sum good _ _ fun x hx ↦ hchild x hx)
      _ ≤ ∑ x ∈ s 0,
          (#(transversalCliques G (fun i : Fin n ↦ {y ∈ s i.succ | G.Adj x y})) : ℝ) := by
        exact sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
      _ = #(transversalCliques G s) := by
        rw [card_transversalCliques_succ, Nat.cast_sum]

end CliqueCounting
