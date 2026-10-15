module
public import HomDensity
@[expose] public section

/-!
# Target blowups and their original vertex measure

Summing the weight of each clone class gives a pushforward vertex weight.
The weighted homomorphism density of a target pullback is exactly the density
of the original graph with these weights. No limiting or approximation
argument enters this identity.
-/

namespace KKPAsymptotic
open scoped Classical
variable {W V B : Type*} [Fintype W] [DecidableEq W] [Fintype V] [Fintype B]

/-- The total original weight of the fiber over each target vertex. -/
noncomputable def pushforwardWeight (π : B → V) (q : B → ℝ) (v : V) : ℝ :=
  ∑ b, if π b = v then q b else 0

omit [Fintype V] in
/-- Expanding a product of fiber sums retains precisely the assignments with that image. -/
theorem assignmentMass_pushforward (π : B → V) (q : B → ℝ) (g : W → V) :
    assignmentMass (pushforwardWeight π q) g =
      ∑ f : W → B, if (fun w => π (f w)) = g then assignmentMass q f else 0 := by
  classical
  unfold assignmentMass pushforwardWeight
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : (fun w => π (f w)) = g
  · have hpoint (w : W) : π (f w) = g w := congrFun h w
    simp [hpoint]
  · rw [ite_eq_right h]
    have hex : ∃ w, π (f w) ≠ g w := by
      by_contra hn
      apply h
      funext w
      exact not_not.mp (not_exists.mp hn w)
    obtain ⟨w, hw⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])

/-- Target pullback and vertex-weight pushforward give the same homomorphism density. -/
theorem homDensity_comap_target (F : SimpleGraph W) (G : SimpleGraph V)
    (π : B → V) (q : B → ℝ) :
    homDensity F (G.comap π) q = homDensity F G (pushforwardWeight π q) := by
  classical
  unfold homDensity
  simp_rw [assignmentMass_pushforward]
  calc
    _ = ∑ f : W → B, if AdjacencyPreserving F G (fun w => π (f w))
        then assignmentMass q f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      congr 1
    _ = ∑ g : W → V, if AdjacencyPreserving F G g then
        ∑ f : W → B, if (fun w => π (f w)) = g then assignmentMass q f else 0
        else 0 := by
      have hdistrib (g : W → V) :
          (if AdjacencyPreserving F G g then
            ∑ f : W → B, if (fun w => π (f w)) = g then assignmentMass q f else 0
          else 0) = ∑ f : W → B, if AdjacencyPreserving F G g then
            (if (fun w => π (f w)) = g then assignmentMass q f else 0) else 0 := by
        by_cases hg : AdjacencyPreserving F G g <;> simp [hg]
      simp_rw [hdistrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      have hswap (g : W → V) :
          (if AdjacencyPreserving F G g then
            (if (fun w => π (f w)) = g then assignmentMass q f else 0) else 0) =
          if (fun w => π (f w)) = g then
            (if AdjacencyPreserving F G g then assignmentMass q f else 0) else 0 := by
        split_ifs <;> rfl
      simp_rw [hswap]
      simp

omit [Fintype V] in
theorem pushforwardWeight_nonneg (π : B → V) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b) (v : V) :
    0 ≤ pushforwardWeight π q v :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> simp only [hq, le_refl]

/-- The pushforward preserves the total original mass. -/
theorem sum_pushforwardWeight (π : B → V) (q : B → ℝ) :
    (∑ v, pushforwardWeight π q v) = ∑ b, q b := by
  classical
  unfold pushforwardWeight
  rw [Finset.sum_comm]
  simp

omit [Fintype W] [DecidableEq W] [Fintype B] in
/-- Uniform clone weights push forward to the integer class size divided by the total size. -/
theorem pushforwardWeight_integer_classes (sizes : V → ℕ) (N : ℕ) (v : V) :
    pushforwardWeight (fun b : Σ w : V, Fin (sizes w) => b.1)
      (fun _ => (1 : ℝ) / N) v = (sizes v : ℝ) / N := by
  classical
  unfold pushforwardWeight
  rw [Fintype.sum_sigma]
  have hinner (w : V) : (∑ _b : Fin (sizes w), if w = v then (1 : ℝ) / N else 0) =
      if w = v then (sizes w : ℝ) / N else 0 := by
    by_cases h : w = v <;> simp [h, div_eq_mul_inv]
  simp_rw [hinner]
  simp

omit [Fintype B] in
/-- The exact rational-blowup density identity, including zero-weight clone classes. -/
theorem homDensity_integer_target_blowup (F : SimpleGraph W) (G : SimpleGraph V)
    (sizes : V → ℕ) (N : ℕ) :
    homDensity F (G.comap (fun b : Σ w : V, Fin (sizes w) => b.1))
      (fun _ => (1 : ℝ) / N) = homDensity F G (fun w => (sizes w : ℝ) / N) := by
  rw [homDensity_comap_target]
  congr 1
  funext v
  exact pushforwardWeight_integer_classes sizes N v

end KKPAsymptotic
