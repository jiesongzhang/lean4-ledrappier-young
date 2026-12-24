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
    `LedrappierYoung.AdaptiveClearance,
    `LedrappierYoung.AdaptiveFormula,
    `LedrappierYoung.AdaptiveGrid,
    `LedrappierYoung.BallSandwich,
    `LedrappierYoung.BinaryCoordinate,
    `LedrappierYoung.BinaryExample,
    `LedrappierYoung.BinaryFormula,
    `LedrappierYoung.BlockDensity,
    `LedrappierYoung.Blocks,
    `LedrappierYoung.Bounds,
    `LedrappierYoung.Branching,
    `LedrappierYoung.ChartCompare,
    `LedrappierYoung.ChartCost,
    `LedrappierYoung.ChartDecay,
    `LedrappierYoung.ChartFlag,
    `LedrappierYoung.CodeBound,
    `LedrappierYoung.CompleteFlag,
    `LedrappierYoung.Conformal,
    `LedrappierYoung.Core,
    `LedrappierYoung.CrossStep,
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
    `LedrappierYoung.GridCut,
    `LedrappierYoung.HolderBound,
    `LedrappierYoung.Insertion,
    `LedrappierYoung.Kraft,
    `LedrappierYoung.LabelStep,
    `LedrappierYoung.LeafClearance,
    `LedrappierYoung.LeafCoordinates,
    `LedrappierYoung.LeafSections,
    `LedrappierYoung.LevelCut,
    `LedrappierYoung.LevelGrowth,
    `LedrappierYoung.Likelihood,
    `LedrappierYoung.LocalGeometry,
    `LedrappierYoung.ManyRates,
    `LedrappierYoung.MassRatio,
    `LedrappierYoung.Mesh,
    `LedrappierYoung.Nonuniform,
    `LedrappierYoung.PaddedGrid,
    `LedrappierYoung.PartialFlag,
    `LedrappierYoung.PastCover,
    `LedrappierYoung.PastEndpoint,
    `LedrappierYoung.PlaqueRank,
    `LedrappierYoung.Projection,
    `LedrappierYoung.RecurrentBinary,
    `LedrappierYoung.RecurrentCode,
    `LedrappierYoung.RecurrentDigits,
    `LedrappierYoung.RecurrentFormula,
    `LedrappierYoung.RecurrentPlaques,
    `LedrappierYoung.RecurrentShift,
    `LedrappierYoung.RecurrentTower,
    `LedrappierYoung.Relative,
    `LedrappierYoung.Reset,
    `LedrappierYoung.ReturnEnvelope,
    `LedrappierYoung.ReturnShrink,
    `LedrappierYoung.Sandwich,
    `LedrappierYoung.SectionCode,
    `LedrappierYoung.Separation,
    `LedrappierYoung.Slack,
    `LedrappierYoung.SymbolWeight,
    `LedrappierYoung.SymbolicMetric,
    `LedrappierYoung.TangentRank,
    `LedrappierYoung.TerminalBlock,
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
