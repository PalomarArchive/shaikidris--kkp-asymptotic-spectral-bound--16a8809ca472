module
public import HomPushforward
public import WeightedRemoval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Independent representative selection

This module keeps the original product law on representative choices. The
finite averaging argument will transfer deletions in an integer blowup back
to a spanning subgraph, with its ordered deletion cost unchanged.
-/

namespace KKPAsymptotic
open scoped Classical

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]

/-- Product mass for coordinate-dependent finite sampling laws. -/
def representativeMass (q : I → B → ℝ) (f : I → B) : ℝ := ∏ i, q i (f i)

omit [DecidableEq I] [Fintype B] in
theorem representativeMass_nonneg (q : I → B → ℝ) (hq : ∀ i b, 0 ≤ q i b)
    (f : I → B) : 0 ≤ representativeMass q f :=
  Finset.prod_nonneg fun i _ => hq i (f i)

theorem sum_representativeMass (q : I → B → ℝ) (hq : ∀ i, (∑ b, q i b) = 1) :
    (∑ f : I → B, representativeMass q f) = 1 := by
  calc
    _ = ∏ i, ∑ b, q i b := (Fintype.prod_sum q).symm
    _ = 1 := by simp [hq]

omit [Fintype B] in
theorem representativeMass_split (q : I → B → ℝ) (f : I → B) (i : I) :
    representativeMass q f = q i (f i) *
      representativeMass (fun j : {j : I // j ≠ i} => q j) (fun j => f j) := by
  unfold representativeMass
  rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (f j)) (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_subtype _ (by simp [ne_comm]) _

/-- One coordinate integrates against its original marginal law. -/
theorem sum_representativeMass_eval (q : I → B → ℝ)
    (hq : ∀ i, (∑ b, q i b) = 1) (i : I) (φ : B → ℝ) :
    (∑ f : I → B, representativeMass q f * φ (f i)) = ∑ b, q i b * φ b := by
  let e := Equiv.funSplitAt i B
  calc
    _ = ∑ x : B × ({j : I // j ≠ i} → B),
        (q i x.1 * representativeMass (fun j : {j : I // j ≠ i} => q j) x.2) * φ x.1 := by
      apply Fintype.sum_equiv e
      intro f
      rw [representativeMass_split q f i]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [mul_right_comm (q i b) _ (φ b), ← Finset.mul_sum]
      rw [sum_representativeMass (fun j : {j : I // j ≠ i} => q j) (fun j => hq j)]
      ring

/-- Distinct coordinates retain the independent product of their original marginal laws. -/
theorem sum_representativeMass_eval₂ (q : I → B → ℝ)
    (hq : ∀ i, (∑ b, q i b) = 1) (i j : I) (hji : j ≠ i) (φ : B → B → ℝ) :
    (∑ f : I → B, representativeMass q f * φ (f i) (f j)) =
      ∑ b, ∑ c, q i b * q j c * φ b c := by
  let e := Equiv.funSplitAt i B
  calc
    _ = ∑ x : B × ({j : I // j ≠ i} → B),
        (q i x.1 * representativeMass (fun k : {k : I // k ≠ i} => q k) x.2) *
          φ x.1 (x.2 ⟨j, hji⟩) := by
      apply Fintype.sum_equiv e
      intro f
      rw [representativeMass_split q f i]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_representativeMass_eval (fun k : {k : I // k ≠ i} => q k)
        (fun k => hq k) ⟨j, hji⟩ (φ b)]

/-- A finite average has a representative whose value is at most that average. -/
theorem exists_le_weighted_average {A : Type*} [Fintype A]
    (w C : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : (∑ a, w a) = 1) :
    ∃ a, C a ≤ ∑ b, w b * C b := by
  classical
  by_contra h
  have hlt : ∀ a, (∑ b, w b * C b) < C a := by simpa using h
  have hpos : ∃ a, 0 < w a := by
    by_contra hn
    have hz : ∀ a, w a = 0 := fun a => le_antisymm (not_lt.mp (not_exists.mp hn a)) (hw a)
    simp [hz] at hsum
  obtain ⟨a, ha⟩ := hpos
  have hstrict : (∑ b, w b * (∑ c, w c * C c)) < ∑ b, w b * C b := by
    apply Finset.sum_lt_sum
    · intro b _
      exact mul_le_mul_of_nonneg_left (hlt b).le (hw b)
    · exact ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt a) ha⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hstrict
  exact (lt_irrefl _) hstrict

omit [Fintype I] [DecidableEq I] [Fintype B] in
/-- Pulling a graph back along any map preserves clique freeness. -/
theorem cliqueFree_comap_of_cliqueFree (K : SimpleGraph B) (k : ℕ)
    (hK : K.CliqueFree k) (f : I → B) : (K.comap f).CliqueFree k := by
  rw [SimpleGraph.cliqueFree_iff_free_top_fin] at hK ⊢
  rintro ⟨C⟩
  let ψ : (⊤ : SimpleGraph (Fin k)) →g K :=
    ⟨fun i => f (C i), fun {_ _} h => C.toHom.map_rel h⟩
  exact hK ⟨ψ.toCopy ψ.injective_of_top_hom⟩

omit [Fintype B] in
/-- The uniform choice in the integer class over each original vertex. -/
noncomputable def cloneRepresentativeLaw (sizes : I → ℕ)
    (i : I) (b : Σ j, Fin (sizes j)) : ℝ :=
  if b.1 = i then 1 / (sizes i : ℝ) else 0

omit [Fintype B] in
theorem sum_cloneRepresentativeLaw (sizes : I → ℕ) (hpos : ∀ i, 0 < sizes i) (i : I) :
    (∑ b, cloneRepresentativeLaw sizes i b) = 1 := by
  classical
  unfold cloneRepresentativeLaw
  rw [Fintype.sum_sigma]
  have hi : (sizes i : ℝ) ≠ 0 := by exact_mod_cast (hpos i).ne'
  simp [div_eq_mul_inv, hi]

omit [Fintype B] in
/-- Choosing one representative per nonempty clone class does not increase the ordered
normalized deletion cost. Zero-weight classes can instead be removed before applying this lemma. -/
theorem integer_blowup_representative_selection (G : SimpleGraph I) [DecidableRel G.Adj]
    (sizes : I → ℕ) (hpos : ∀ i, 0 < sizes i) (N : ℕ)
    (K : SimpleGraph (Σ i, Fin (sizes i))) (k : ℕ) (hK : K.CliqueFree k) :
    ∃ H : SimpleGraph I, H ≤ G ∧ H.CliqueFree k ∧
      (∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then
        ((sizes i : ℝ) / N) * ((sizes j : ℝ) / N) else 0) ≤
      ∑ b, ∑ c, if (G.comap (fun b : Σ i, Fin (sizes i) => b.1)).Adj b c ∧
        ¬K.Adj b c then (1 / (N : ℝ)) * (1 / (N : ℝ)) else 0 := by
  classical
  let q := cloneRepresentativeLaw sizes
  let p : I → ℝ := fun i => (sizes i : ℝ) / N
  let H : (I → Σ i, Fin (sizes i)) → SimpleGraph I := fun f => G ⊓ K.comap f
  let C : (I → Σ i, Fin (sizes i)) → ℝ := fun f =>
    ∑ i, ∑ j, if G.Adj i j ∧ ¬(H f).Adj i j then p i * p j else 0
  have hq : ∀ i, (∑ b, q i b) = 1 := sum_cloneRepresentativeLaw sizes hpos
  have hqn : ∀ i b, 0 ≤ q i b := by
    intro i b
    dsimp [q, cloneRepresentativeLaw]
    split_ifs <;> positivity
  obtain ⟨f, hf⟩ := exists_le_weighted_average (representativeMass q) C
    (representativeMass_nonneg q hqn) (sum_representativeMass q hq)
  refine ⟨H f, inf_le_left, (cliqueFree_comap_of_cliqueFree K k hK f).anti inf_le_right, ?_⟩
  suffices havg : (∑ b, representativeMass q b * C b) ≤
      ∑ b, ∑ c, if (G.comap (fun b : Σ i, Fin (sizes i) => b.1)).Adj b c ∧
        ¬K.Adj b c then (1 / (N : ℝ)) * (1 / (N : ℝ)) else 0 by
    convert hf.trans havg using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [C, p]
    split_ifs <;> rfl
  have hpoint (i j : I) :
      (∑ f : I → Σ i, Fin (sizes i), representativeMass q f *
        (if G.Adj i j ∧ ¬(H f).Adj i j then p i * p j else 0)) =
      ∑ a : Fin (sizes i), ∑ b : Fin (sizes j),
        if G.Adj i j ∧ ¬K.Adj ⟨i, a⟩ ⟨j, b⟩ then
          (1 / (N : ℝ)) * (1 / (N : ℝ)) else 0 := by
    by_cases hg : G.Adj i j
    · have hji : j ≠ i := (G.ne_of_adj hg).symm
      have htest (f : I → Σ i, Fin (sizes i)) :
          (if G.Adj i j ∧ ¬(H f).Adj i j then p i * p j else 0) =
            if ¬K.Adj (f i) (f j) then p i * p j else 0 := by
        simp [H, hg]
      simp_rw [htest]
      rw [sum_representativeMass_eval₂ q hq i j hji
        (fun b c => if ¬K.Adj b c then p i * p j else 0)]
      have hterm (b c : Σ i, Fin (sizes i)) :
          q i b * q j c * (if ¬K.Adj b c then p i * p j else 0) =
          if b.1 = i then if c.1 = j then if ¬K.Adj b c then
            (1 / (sizes i : ℝ)) * (1 / (sizes j : ℝ)) * (p i * p j)
          else 0 else 0 else 0 := by
        by_cases hb : b.1 = i <;> by_cases hc : c.1 = j <;> by_cases he : K.Adj b c <;>
          simp [q, cloneRepresentativeLaw, hb, hc, he]
      simp_rw [hterm]
      simp only [Fintype.sum_sigma]
      have hsi : (sizes i : ℝ) ≠ 0 := by exact_mod_cast (hpos i).ne'
      have hsj : (sizes j : ℝ) ≠ 0 := by exact_mod_cast (hpos j).ne'
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single j]
      · simp only [ite_true]
        apply Finset.sum_congr rfl
        intro b _
        by_cases he : K.Adj ⟨i, a⟩ ⟨j, b⟩
        · simp [he]
        · simp only [he, not_false_eq_true, ite_true, hg, and_self]
          dsimp [p]
          field_simp
      · intro x _ hx
        simp [hx]
      · simp
    · simp [hg]
  apply le_of_eq
  calc
    _ = ∑ i, ∑ j, ∑ f : I → Σ i, Fin (sizes i), representativeMass q f *
        (if G.Adj i j ∧ ¬(H f).Adj i j then p i * p j else 0) := by
      simp only [C, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ a : Fin (sizes i), ∑ b : Fin (sizes j),
        if G.Adj i j ∧ ¬K.Adj ⟨i, a⟩ ⟨j, b⟩ then
          (1 / (N : ℝ)) * (1 / (N : ℝ)) else 0 := by simp_rw [hpoint]
    _ = (∑ b, ∑ c, if (G.comap (fun b : Σ i, Fin (sizes i) => b.1)).Adj b c ∧
        ¬K.Adj b c then (1 / (N : ℝ)) * (1 / (N : ℝ)) else 0) := by
      simp only [Fintype.sum_sigma, SimpleGraph.comap_adj]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

end KKPAsymptotic
