import Kpz.Profile.LimitMarked
import Kpz.Profile.ScatterCoupling

/-!
# Comparison with a classical sample from one-row spectral data

The two streams of rows can differ on a set W of exceptional marks.
On a good sample every mark belongs to both streams and distinct rows
have separated rapidities. The scalar spectral representation then
gives the cut formula, and the classical cost is determined by the
signed list of planes.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory

namespace Kpz.Profile.Cut

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Scatter Kpz.LaxFamily
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ} {Ψ : ℝ → ℝ → ℝ → ℝ}
  {m : ℕ} {C N ε R x t : ℝ}

/-- A single spectral coupling. The phase and its errors are
conditional one-mark estimates. The classical observable is fixed
by the labels and the sign of each mark. -/
structure SpectralSample (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
    (q Q : Matrix (Fin d) (Fin d) ℂ) (Ψ : ℝ → ℝ → ℝ → ℝ)
    (m : ℕ) (C N ε R x t : ℝ) extends CoupledDistribution X Q Ψ m C N ε R x t where
  κ : Kernel ℝ Ω
  markov : IsMarkovKernel κ
  spectrum : ChargeSpectrum Q κ
  F : ℝ × Ω → X → ℂ
  measurable : Measurable (Function.uncurry F)
  unit : ∀ p x, ‖F p x‖ = 1
  Z : ℝ × Ω → PhaseState
  phase : PhaseCoordinates r ν κ F Z x t
  moments : let _ := markov
            ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
              PhaseMoments q C N ε x t k (phaseLaw κ Z k)
  rows : Marks hS spectrum a l N A P F

namespace SpectralSample

variable (w : SpectralSample X Ω hS q Q Ψ m C N ε R x t)

/-- The finite classical and quantum lists and their required bounds. -/
def products (hh : Q.IsHermitian) (ht : trace Q = 0) (hN : 1 ≤ N)
    (hc : (d:ℝ)/4 ≤ C) (hw : probeWeight Q ^ 2 / 2 ≤ C) :
    MatchedProducts X Ω q Ψ m C N ε R x t := by
  let _ := w.markov
  exact ⟨w.r,w.ν,w.κ,w.markov,w.F,w.Z,fun x => (w.l x).v,w.W,
    classicalSample w.B w.P w.a w.l Q,
    w.rows.rowBound hh ht hN hc w.measurable w.unit,w.phase,w.moments,w.marks,
    (measurable_classicalSample w.active w.rows.sign w.heights w.marks.rapidity w.widths
      Q).aemeasurable,
    .of_forall (fun s => classicalSample_size s hw (fun _ => w.small _)),
    w.classical_law⟩

theorem match_sample (hh : Q.IsHermitian) (ht : trace Q = 0)
    (he : 0 < ε) (hu : ε < 1/4) (hl : 4/ε ≤ R) (hr : R ≤ N/2)
    {s : Sample X} (hs : s ∉ excludedMarks (fun x => (w.l x).v) w.W R) :
    RectangleMatch Q N R w.κ w.F s (classicalSample w.B w.P w.a w.l Q s) := by
  have h := fun i => w.matched _ (matched_off_excluded hs i)
  have g := geometry_of_support _ hs he hu hl hr w.band
  exact rectangleMatch_of_sparse_cut w.A w.B w.P w.a w.l Q (fun i => w.rows.upper (s.2 i.val))
    h g ht (w.rows.identities hh ht g.scale_pos)

end SpectralSample

def SpectralProducts (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
    (q : Matrix (Fin d) (Fin d) ℂ) (Ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (C : ℝ) (Q : Matrix (Fin d) (Fin d) ℂ),
    1 ≤ C ∧ Q.IsHermitian ∧ trace Q = 0 ∧ costConstant Q ≤ C ∧
    (d:ℝ)/4 ≤ C ∧ probeWeight Q^2/2 ≤ C ∧
    ∀ᶠ N : ℝ in atTop, ∀ ε R : ℝ, 0 < ε → ε < 1/4 → 4/ε ≤ R → R ≤ N/2 →
      ∀ x t : ℝ, Nonempty (SpectralSample X Ω hS q Q Ψ m C N ε R x t)

theorem SpectralProducts.rectangular (h : SpectralProducts X Ω hS q Ψ) :
    RectangularComparison X Ω q Ψ := by
  obtain ⟨m,C,Q,hc,hh,ht,hcost,hd,hw,h⟩ := h
  refine ⟨m,C,Q,hc,hh,ht,hcost,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hN hn ε R he hu hl hr x t
  obtain ⟨w⟩ := hN ε R he hu hl hr x t
  exact ⟨w.products hh ht hn hd hw,.of_forall fun _ hs => w.match_sample hh ht he hu hl hr hs⟩

end Kpz.Profile.Cut
