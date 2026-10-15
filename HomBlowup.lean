module
public import HomCloning
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
@[expose] public section

/-!
# Repeated independent cloning

The vertices in the second source summand are all replaced by equally sized
independent twin classes. The first source summand is retained. This permits
an induction that clones each original vertex once while retaining the exact
projection to the original graph.
-/

namespace KKPAsymptotic
open scoped Classical
universe u v
variable {U T : Type u} {V : Type v}
variable [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
variable [Fintype V] [DecidableEq V]

/-- Clone every vertex in the finite second summand, retaining its original label. -/
def partialBlowup {k : ℕ} (F : SimpleGraph (U ⊕ Fin k)) (T : Type u) :
    SimpleGraph (U ⊕ (Fin k × T)) := F.comap (Sum.map id Prod.fst)

/-- Expose the first original vertex as a distinguished singleton. -/
def firstOriginal (U : Type u) (k : ℕ) : Unit ⊕ (U ⊕ Fin k) ≃ U ⊕ Fin (k + 1) where
  toFun
    | Sum.inl _ => Sum.inr 0
    | Sum.inr (Sum.inl a) => Sum.inl a
    | Sum.inr (Sum.inr i) => Sum.inr i.succ
  invFun
    | Sum.inl a => Sum.inr (Sum.inl a)
    | Sum.inr i => Fin.cases (Sum.inl ()) (fun j => Sum.inr (Sum.inr j)) i
  left_inv x := by
    rcases x with a | (a | i)
    · cases a; rfl
    · rfl
    · simp
  right_inv x := by
    rcases x with a | i
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Put the newly created twin class among the already retained vertices. -/
def retainTwins (U T : Type u) (k : ℕ) : (U ⊕ T) ⊕ Fin k ≃ T ⊕ (U ⊕ Fin k) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inr (Sum.inl a)
    | Sum.inl (Sum.inr t) => Sum.inl t
    | Sum.inr i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl t => Sum.inl (Sum.inr t)
    | Sum.inr (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inr (Sum.inr i) => Sum.inr i
  left_inv x := by rcases x with (a | t) | i <;> rfl
  right_inv x := by rcases x with t | (a | i) <;> rfl

/-- Separate the first class of the final blowup from the remaining classes. -/
def firstBlownClass (U T : Type u) (k : ℕ) :
    U ⊕ (Fin (k + 1) × T) ≃ (U ⊕ T) ⊕ (Fin k × T) where
  toFun
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr (i, t) => Fin.cases (Sum.inl (Sum.inr t)) (fun j => Sum.inr (j, t)) i
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl a
    | Sum.inl (Sum.inr t) => Sum.inr (0, t)
    | Sum.inr (i, t) => Sum.inr (i.succ, t)
  left_inv x := by
    rcases x with a | ⟨i, t⟩
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv x := by rcases x with (a | t) | ⟨i, t⟩ <;> rfl

omit [DecidableEq V] in
/-- Cloning `k` source vertices gives the `card T ^ k` density lower bound. -/
theorem homDensity_pow_le_partialBlowup (k : ℕ) (F : SimpleGraph (U ⊕ Fin k))
    (G : SimpleGraph V) (p : V → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : (∑ w, p w) = 1)
    (hT : 0 < Fintype.card T) :
    homDensity F G p ^ (Fintype.card T ^ k) ≤ homDensity (partialBlowup F T) G p := by
  induction k generalizing U with
  | zero =>
    let e : U ⊕ (Fin 0 × T) ≃ U ⊕ Fin 0 :=
      Equiv.sumCongr (Equiv.refl U) (Equiv.equivOfIsEmpty _ _)
    have he : (e : U ⊕ (Fin 0 × T) → U ⊕ Fin 0) = Sum.map id Prod.fst := by
      funext x
      rcases x with a | ⟨i, t⟩
      · rfl
      · exact Fin.elim0 i
    have hd := homDensity_comap_equiv F G p e
    rw [he] at hd
    simpa only [pow_zero, pow_one, partialBlowup] using hd.ge
  | succ k ih =>
    let E := firstOriginal U k
    let C := cloneVertex (F.comap E) T
    let R := C.comap (retainTwins U T k)
    have hfirst := homDensity_pow_le_cloneVertex (T := T) (F.comap E) G p hp hsum hT
    rw [homDensity_comap_equiv] at hfirst
    have hretain : homDensity R G p = homDensity C G p :=
      homDensity_comap_equiv C G p (retainTwins U T k)
    have hrest := ih (U := U ⊕ T) R
    have hprojection (x : U ⊕ (Fin (k + 1) × T)) :
        E (Sum.elim (fun _ : T => Sum.inl ()) Sum.inr
          (retainTwins U T k (Sum.map id Prod.fst (firstBlownClass U T k x)))) =
            Sum.map id Prod.fst x := by
      rcases x with a | ⟨i, t⟩
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have hgraph : (partialBlowup R T).comap (firstBlownClass U T k) = partialBlowup F T := by
      ext x y
      change F.Adj _ _ ↔ F.Adj _ _
      rw [hprojection x, hprojection y]
    have hlast := homDensity_comap_equiv (partialBlowup R T) G p (firstBlownClass U T k)
    rw [hgraph] at hlast
    calc
      _ = (homDensity F G p ^ Fintype.card T) ^ (Fintype.card T ^ k) := by
        rw [← pow_mul, pow_succ, Nat.mul_comm]
      _ ≤ homDensity C G p ^ (Fintype.card T ^ k) :=
        pow_le_pow_left₀ (pow_nonneg (homDensity_nonneg F G p hp) _) hfirst _
      _ = homDensity R G p ^ (Fintype.card T ^ k) := by rw [hretain]
      _ ≤ homDensity (partialBlowup R T) G p := hrest
      _ = _ := hlast.symm

/-- The ordinary graph blowup with a twin class indexed by `T` for each original vertex. -/
def fullBlowup {k : ℕ} (F : SimpleGraph (Fin k)) (T : Type u) :
    SimpleGraph (Fin k × T) := F.comap Prod.fst

omit [Fintype U] [DecidableEq U] [DecidableEq V] in
/-- Repeated cloning of all source vertices, with the original source and final blowup explicit. -/
theorem homDensity_pow_le_fullBlowup {k : ℕ} (F : SimpleGraph (Fin k))
    (G : SimpleGraph V) (p : V → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : (∑ w, p w) = 1)
    (hT : 0 < Fintype.card T) :
    homDensity F G p ^ (Fintype.card T ^ k) ≤ homDensity (fullBlowup F T) G p := by
  let E := Equiv.emptySum PEmpty.{u + 1} (Fin k)
  let R := F.comap E
  have h := homDensity_pow_le_partialBlowup (U := PEmpty.{u + 1}) k R G p hp hsum hT
  have he : homDensity R G p = homDensity F G p := homDensity_comap_equiv F G p E
  rw [he] at h
  let D := Equiv.emptySum PEmpty.{u + 1} (Fin k × T)
  have hgraph : partialBlowup R T = (fullBlowup F T).comap D := by
    ext x y
    rcases x with a | x
    · exact PEmpty.elim a
    rcases y with a | y
    · exact PEmpty.elim a
    rfl
  rw [hgraph, homDensity_comap_equiv] at h
  exact h

omit [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T] [DecidableEq V] in
/-- The exact clique-to-complete-equipartite lower bound in manuscript Lemma 1. -/
theorem clique_homDensity_pow_le_equipartite (k t : ℕ) (ht : 0 < t)
    (G : SimpleGraph V) (p : V → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : (∑ w, p w) = 1) :
    homDensity (⊤ : SimpleGraph (Fin k)) G p ^ (t ^ k) ≤
      homDensity (SimpleGraph.completeEquipartiteGraph k t) G p := by
  have h := homDensity_pow_le_fullBlowup (T := Fin t) (⊤ : SimpleGraph (Fin k)) G p hp hsum
    (by simpa using ht)
  have hgraph : fullBlowup (⊤ : SimpleGraph (Fin k)) (Fin t) =
      SimpleGraph.completeEquipartiteGraph k t := by
    ext x y
    simp [fullBlowup]
  simpa only [Fintype.card_fin, hgraph] using h

omit [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T] [DecidableEq V] in
/-- Flatness bounds the clique-density power by the forbidden-homomorphism collision mass. -/
theorem clique_homDensity_pow_le_of_free {k t : ℕ} (F : SimpleGraph (Fin t))
    (hcolor : F.Colorable k) (ht : 0 < t) (G : SimpleGraph V) (hfree : F.Free G)
    (p : V → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : (∑ w, p w) = 1)
    (η : ℝ) (hη : 0 ≤ η) (hflat : ∀ w, p w ≤ η) :
    homDensity (⊤ : SimpleGraph (Fin k)) G p ^ (t ^ k) ≤ (t : ℝ) ^ 2 * η := by
  classical
  obtain ⟨C⟩ := hcolor
  have hc : SimpleGraph.IsContained F (SimpleGraph.completeEquipartiteGraph k t) :=
    SimpleGraph.isContained_completeEquipartiteGraph_of_colorable C t (fun c => by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (fun v : C.colorClass c => v.val) Subtype.val_injective)
  calc
    _ ≤ homDensity (SimpleGraph.completeEquipartiteGraph k t) G p :=
      clique_homDensity_pow_le_equipartite k t ht G p hp hsum
    _ ≤ homDensity F G p := homDensity_le_of_copy F _ G hc.some p hp hsum
    _ ≤ _ := by
      simpa only [Fintype.card_fin] using homDensity_le_card_sq_mul_of_free F G hfree p hp hsum η hη hflat

omit [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] in
/-- Flat probability measures make the fixed-clique density uniformly small on forbidden-free
graphs. The flatness threshold is independent of the target graph and its number of vertices. -/
theorem uniform_small_clique_density {k t : ℕ} (F : SimpleGraph (Fin t))
    (hcolor : F.Colorable k) (ht : 0 < t) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Fin n → ℝ),
        F.Free G → (∀ w, 0 ≤ p w) → (∑ w, p w) = 1 → (∀ w, p w ≤ η) →
          homDensity (⊤ : SimpleGraph (Fin k)) G p ≤ δ := by
  intro δ hδ
  have htReal : 0 < (t : ℝ) := by exact_mod_cast ht
  let η := δ ^ (t ^ k) / (t : ℝ) ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro n G p hfree hp hsum hflat
  have hpower := clique_homDensity_pow_le_of_free F hcolor ht G hfree p hp hsum η hη.le hflat
  have hcancel : (t : ℝ) ^ 2 * η = δ ^ (t ^ k) := by
    dsimp [η]
    exact mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos htReal))
  rw [hcancel] at hpower
  exact (pow_le_pow_iff_left₀ (homDensity_nonneg _ G p hp) hδ.le
    (Nat.pow_pos ht).ne').mp hpower

omit [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] in
/-- The uniform clique-density producer under the literal chromatic hypothesis of the target. -/
theorem uniform_small_clique_density_of_chromaticNumber {r t : ℕ}
    (F : SimpleGraph (Fin t)) (hr : 2 ≤ r) (hF : F.chromaticNumber = (r + 1 : ℕ)) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Fin n → ℝ),
        F.Free G → (∀ w, 0 ≤ p w) → (∑ w, p w) = 1 → (∀ w, p w ≤ η) →
          homDensity (⊤ : SimpleGraph (Fin (r + 1))) G p ≤ δ := by
  have hcolor : F.Colorable (r + 1) := SimpleGraph.chromaticNumber_le_iff_colorable.mp hF.le
  have hcard := F.chromaticNumber_le_card
  rw [hF] at hcard
  have hrt : r + 1 ≤ t := by simpa only [Fintype.card_fin, Nat.cast_le] using hcard
  exact uniform_small_clique_density F hcolor (by omega)

end KKPAsymptotic
