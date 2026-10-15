module
public import HomDensity
public import Mathlib.Combinatorics.SimpleGraph.Clique
@[expose] public section

/-!
# The ordinary clique-removal interface used by weighted deletion

The density and deletion cost use the original uniform product law. The target
type is quantified after the positive threshold, so the threshold is independent
of the number of target vertices. This is an intermediate interface; the final
KKP theorem must discharge it by an actual removal proof.
-/

universe u

namespace KKPAsymptotic
open scoped Classical

/-- Ordinary clique removal, with labelled homomorphism density and ordered cost. -/
noncomputable def OrdinaryHomCliqueRemoval (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      homDensity (⊤ : SimpleGraph (Fin k)) G (fun _ => 1 / (Fintype.card V : ℝ)) ≤ δ →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.CliqueFree k ∧
        (∑ i, ∑ j, if G.Adj i j ∧ ¬H.Adj i j then
          (1 / (Fintype.card V : ℝ)) ^ 2 else 0) ≤ ε

end KKPAsymptotic
