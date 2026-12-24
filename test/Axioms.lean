import LedrappierYoung
import Lean

/- Audit every declaration in each source module, including private helpers.
The two root files contain imports only. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let sources : Array Name := #[
    `BallComparison,
    `BothTimes,
    `ConditionalDimension,
    `EntropyOrder,
    `FactorSplit,
    `FiniteFlag,
    `GeometricBound,
    `Information,
    `InvariantGraphs.Coding,
    `InvariantGraphs.Comparison,
    `InvariantGraphs.ConcreteEntropy,
    `InvariantGraphs.ConditionalLaw,
    `InvariantGraphs.Entropy,
    `InvariantGraphs.Labels,
    `InvariantGraphs.MaskedKernel,
    `InvariantGraphs.Partitions,
    `InvariantGraphs.StepTransport,
    `LedrappierYoung.Adapted,
    `LedrappierYoung.BallSandwich,
    `LedrappierYoung.BinaryCoordinate,
    `LedrappierYoung.BinaryExample,
    `LedrappierYoung.BinaryFormula,
    `LedrappierYoung.BlockDensity,
    `LedrappierYoung.Blocks,
    `LedrappierYoung.Bounds,
    `LedrappierYoung.ChartCompare,
    `LedrappierYoung.ChartCost,
    `LedrappierYoung.ChartFlag,
    `LedrappierYoung.CodeBound,
    `LedrappierYoung.Conformal,
    `LedrappierYoung.Core,
    `LedrappierYoung.Cuts,
    `LedrappierYoung.Distortion,
    `LedrappierYoung.FastDimension,
    `LedrappierYoung.FastExample,
    `LedrappierYoung.FastFlag,
    `LedrappierYoung.FastPartition,
    `LedrappierYoung.Forecast,
    `LedrappierYoung.Formula,
    `LedrappierYoung.FullWord,
    `LedrappierYoung.GeometricFlag,
    `LedrappierYoung.HolderBound,
    `LedrappierYoung.Insertion,
    `LedrappierYoung.Kraft,
    `LedrappierYoung.LabelStep,
    `LedrappierYoung.Likelihood,
    `LedrappierYoung.ManyRates,
    `LedrappierYoung.MassRatio,
    `LedrappierYoung.Mesh,
    `LedrappierYoung.Nonuniform,
    `LedrappierYoung.PaddedGrid,
    `LedrappierYoung.PartialFlag,
    `LedrappierYoung.PlaqueRank,
    `LedrappierYoung.Projection,
    `LedrappierYoung.Relative,
    `LedrappierYoung.Sandwich,
    `LedrappierYoung.SectionCode,
    `LedrappierYoung.Separation,
    `LedrappierYoung.Slack,
    `LedrappierYoung.SymbolWeight,
    `LedrappierYoung.SymbolicMetric,
    `LedrappierYoung.TangentRank,
    `LedrappierYoung.Transverse,
    `LedrappierYoung.TransverseChart,
    `LedrappierYoung.TransverseEnvelope,
    `LedrappierYoung.TransverseGrid,
    `LedrappierYoung.TransverseRank,
    `LedrappierYoung.TransverseRecovery,
    `LedrappierYoung.TreeWeight,
    `LedrappierYoung.TwoStep,
    `LedrappierYoung.Words,
    `PartialEntropy,
    `PartitionBridge,
    `ProductGeometry,
    `RateBridge,
    `ShiftModel,
    `SingleRate,
    `SlowSequence,
    `Terminal]
  let env ← getEnv
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless sources.contains mod do continue
    counts := counts.insert mod (counts.getD mod 0 + 1)
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl} ({mod})"
    total := total + 1
  for mod in sources do
    unless counts.contains mod do throwError "No declarations checked in {mod}"
  logInfo m!"Axiom audit passed for {total} declarations across {sources.size} modules."
