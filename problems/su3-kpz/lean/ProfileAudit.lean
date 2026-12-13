import Kpz.Profile.WaveReferenceTest
import Kpz.Profile.WaveReferenceBand
import Kpz.Profile.WaveMomentumExclusion
import Kpz.Headline.TwoMeasurements
import Kpz.Headline.TraceGreen
import Kpz.Headline.TraceCharges
import Kpz.Headline.TraceTangent
import Kpz.Headline.TraceShells
import Kpz.Profile.WaveMomentumComparison
import Kpz.Profile.WavePainleveSamples
import Kpz.Profile.WavePainleveEnclosure
import Kpz.Profile.WaveUniformCovariance
import Kpz.Profile.WaveSquareEndpoint
import Kpz.Profile.WaveSchurExistence
import Kpz.Profile.WaveSchurDistribution
import Kpz.Profile.WaveSquareLift
import Kpz.Profile.WaveSquareCircle
import Kpz.Profile.WaveUniformClassical
import Kpz.Profile.WaveUniformOrigin
import Kpz.Headline.TracePerturb
import Kpz.Profile.WaveSchurSmooth
import Kpz.Profile.WaveUniformClockLimit
import Kpz.Headline.TraceWindow
import Kpz.Profile.WaveSquareKernels
import Kpz.Profile.WaveSchurCanonical
import Kpz.Profile.WaveSquarePackets
import Kpz.Profile.WaveUniformTransfer
import Kpz.Profile.WaveUniformQR
import Kpz.Profile.WaveSchurLaw
import Kpz.Profile.WaveSquareJoint
import Kpz.Profile.WaveSchurColumns
import Kpz.Profile.WaveUniformDriven
import Kpz.Profile.WaveUniformCombine
import Kpz.Profile.WaveSchurRepresentation
import Kpz.Profile.WaveSchurReadout
import Kpz.Headline.TraceReflectionLaw
import Kpz.Headline.TracePhaseOrigin
import Kpz.Profile.WaveUniformSizeStep
import Kpz.Profile.WaveUniformReadings
import Kpz.Profile.WaveSquareIncrement
import Kpz.Profile.WaveSchurRight
import Kpz.Profile.WaveSchurPositive
import Kpz.Profile.WaveUniformCutLaw
import Kpz.Profile.WaveMomentumFinite
import Kpz.Profile.WaveSchurIntegral
import Kpz.Profile.WaveSquareCanonical
import Kpz.Profile.WavePainleveUnique
import Kpz.Profile.WaveSchurRectangle
import Kpz.Profile.WavePainleveIdentification
import Kpz.Headline.RectangleHeights
import Kpz.Profile.WaveHaarTurn
import Kpz.Profile.WaveFieldDomain
import Kpz.Profile.WaveStationarySeparation
import Kpz.Headline.StationaryHeight
import Kpz.Profile.WaveSquareRealization
import Kpz.Headline.StationaryResponse
import Kpz.Profile.WaveSchurGrid
import Kpz.Profile.WaveSchurEdge
import Kpz.Profile.WaveUniformGridLimit
import Kpz.Profile.WaveSegmentAverage
import Kpz.Profile.WaveSchurRealMoments
import Kpz.Profile.WaveSchurMixedLimit
import Kpz.Profile.WaveSchurCaps
import Kpz.Profile.WavePainleveFlux
import Kpz.Profile.WavePainlevePosWeight
import Lean.Util.CollectAxioms

/-! Dependency and axiom checks for the standalone comparison. -/

#print axioms Kpz.Profile.UniformColour.Certificate.Effective.reference_gap
#print axioms Kpz.Profile.UniformColour.Certificate.Reference.KpzLaw.four

#print axioms Kpz.Profile.UniformColour.Certificate.reject_increments
#print axioms Kpz.Profile.UniformColour.Certificate.Effective.no_cosine_ae
#print axioms Kpz.Headline.CommonScaling.transform
#print axioms Kpz.Headline.stationary_separation
#print axioms Kpz.Headline.late_time_separation
#print axioms Kpz.Headline.thermodynamic_ct
#print axioms Kpz.Headline.Thermodynamic.abs_rescaled_le_one
#print axioms Kpz.Headline.open_separation
#print axioms Kpz.Headline.Excludes.finite
#print axioms Kpz.Headline.Thermodynamic.height_positive
#print axioms Kpz.Headline.Thermodynamic.two_heights
#print axioms Kpz.Headline.two_observations
#print axioms Kpz.Headline.measured_separation
#print axioms Kpz.Headline.finite_measurements
#print axioms Kpz.Headline.green_separation
#print axioms Kpz.Profile.Painleve.curve_verified
#print axioms Kpz.Profile.Painleve.uniform_enclosure
#print axioms Kpz.Profile.Painleve.Approximation.right
#print axioms Kpz.Profile.Painleve.Lax.right_product
#print axioms Kpz.Profile.Painleve.Height.truncate
#print axioms Kpz.Profile.Painleve.Trial.stable
#print axioms Kpz.Profile.Painleve.ReferenceIntegral.table
#print axioms Kpz.Profile.Painleve.ColourZero.height
#print axioms Kpz.Profile.Painleve.ColourInner.height
#print axioms Kpz.Profile.Painleve.KpzZero.height
#print axioms Kpz.Profile.Painleve.KpzInner.height
#print axioms Kpz.Profile.Painleve.KpzOuter.height
#print axioms Kpz.Profile.Schur.ScalarFlow.exists_unique
#print axioms Kpz.Profile.Schur.HalfLine.canonical
#print axioms Kpz.Profile.Schur.ComplexKernel.canonical_representation
#print axioms Kpz.Profile.Schur.ComplexKernel.readout
#print axioms Kpz.Profile.Schur.Axis.probability
#print axioms Kpz.Profile.Schur.Axis.variance_identity
#print axioms Kpz.Profile.Schur.Axis.expectation
#print axioms Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Rectangle.covariance_limit
#print axioms Kpz.Profile.UniformColour.Certificate.Square.BetaLaw.of_unitary
#print axioms Kpz.Headline.CommonScaling.all_from_one
#print axioms Kpz.Headline.Distinct.no_fit

#print axioms Kpz.Profile.Schur.grid_limit
#print axioms Kpz.Profile.Schur.real_derivatives
#print axioms Kpz.Profile.Schur.Rectangle.integral_limit
#print axioms Kpz.Profile.Painleve.ReferenceIntegral.exists_unique
#print axioms Kpz.Profile.Schur.uniform_moments
#print axioms Kpz.Profile.Schur.variance_limit
#print axioms Kpz.Profile.Painleve.stationaryHeight_spec
#print axioms Kpz.Profile.Schur.Rectangle.tilt_exists
#print axioms Kpz.Profile.Schur.Rectangle.height_gap
#print axioms Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Classical.intermediateLaw
#print axioms Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.scalar_variance
#print axioms Kpz.Profile.UniformColour.Certificate.Square.of_available
#print axioms Kpz.Headline.rectangle_separation
#print axioms Kpz.Headline.CommonScaling.stationary_of_height
#print axioms Kpz.Headline.HeightGap.no_fit

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if #[`TauCeti, `Physlib, `PhyslibAlpha].contains name.getRoot then
      throwError "Unexpected dependency {name}"
    if name.getRoot == `Kpz then
      modules := modules + 1
      for decl in data.constants do
        if let .thmInfo _ := decl then theorems := theorems + 1
        for ax in ← collectAxioms decl.name do
          unless allowed.contains ax do
            throwError "{decl.name} depends on unexpected axiom {ax}"
  if modules == 0 || theorems == 0 then throwError "Missing comparison theorems"
  logInfo m!"Checked {theorems} theorems across {modules} local modules with Mathlib alone."
