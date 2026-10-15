module
import all AsymptoticAssembly
import all AsymptoticAssemblyTransport
import all BN.Basic.Graph
import all BN.Basic.Inner
import all BN.Basic.Spectrum
import all BN.CP.Basic
import all BN.CP.Closed
import all BN.Definition
import all BN.Kernel.Bilinear
import all BN.Kernel.Data
import all BN.Kernel.Main
import all BN.Kernel.N
import all BN.Kernel.SM
import all BN.Kernel.Signs
import all BN.M.Basic
import all BN.M.Config
import all BN.M.Elim
import all BN.M.GammaZero
import all BN.M.HalfPlane
import all BN.M.Main
import all BN.M.Schur
import all BN.MS.Basic
import all BN.Spectral.Gram
import all BN.Spectral.Interlace
import all BN.Spectral.Perron
import all BN.Spectral.Weighted
import all BN.TN.Basic
import all BN.TN.Convex
import all BN.TN.Truncated
import all BipartiteEnergy
import all BlockOperatorNorm
import all CliqueCounting
import all CliqueRemoval
import all CliqueRemovalInterface
import all GramEstimates
import all GramInput
import all GraphHubSeparation
import all GraphHubSeparationProducer
import all HomBlowup
import all HomCloning
import all HomDensity
import all HomPushforward
import all HomRestriction
import all HubSelection
import all KKP117
import all LowDegreeTransfer
import all OrderedAgreement
import all OrthogonalCompression
import all OrthogonalSplitting
import all PositiveTwoLift
import all SingularTruncation
import all SpectralLift
import all SpectralPerturbation
import all WeightedApproximation
import all WeightedDeletionProducer
import all WeightedGramTransfer
import all WeightedRemoval
import all WeightedSelection
import all Solution
import all Mathlib.Analysis.Normed.Operator.Basic
import Lean.Util.CollectAxioms

#print axioms KKP117.positiveTwoEnergy
#print axioms KKP117.strengthened_asymptotic
#print axioms KKP117.strengthened_ordered_asymptotic

open Lean Elab Command in
run_cmd do
  for root in #[`KKP117.strengthened_asymptotic, `KKP117.strengthened_ordered_asymptotic] do
    let declaration ← liftCoreM <| getConstInfo root
    for used in declaration.type.getUsedConstants do
      if used.toString.startsWith (root.toString ++ "._proof_") then
        throwError m!"Generated index proof {used} in compared type {root}"
    let deps ← liftCoreM root.transitivelyUsedConstants
    for name in #[`KKPAsymptotic.ordinaryHomCliqueRemoval,
        `CliqueCounting.exists_transversal_clique_counting,
        `KKPAsymptotic.uniform_weightedRemoval, `BN.gram_le,
        `KKPAsymptotic.graphHubSeparation,
        `KKPAsymptotic.asymptotic_degree_penalty_of_weightedRemoval_and_separation] do
      unless deps.contains name do
        throwError m!"Missing load-bearing dependency {name} in {root}"
    for name in #[`sorryAx, `Lean.ofReduceBool] do
      if deps.contains name then
        throwError m!"Forbidden proof dependency {name} in {root}"
    logInfo m!"Complete local proof chain verified for {root}"
