module

public import Mbl.Sun.Sequence

/-!
# Repeated addition of field-dependent spin interactions

A system consists of an arbitrary finite bath and a sequence of spin
couplings. At each step after the first, the interaction can be chosen
as a measurable function of the preceding fields.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence

open Matrix MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

/-- The bath plus n+1 spins. -/
def States (ι : Type) (n : ℕ) : Type :=
  Nat.rec (motive := fun _ => Type) (ι × Bool) (fun _ X => X × Bool) n

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

instance statesFintype (n : ℕ) : Fintype (States ι n) :=
  Nat.rec (motive := fun k => Fintype (States ι k)) (inferInstance : Fintype (ι × Bool))
    (fun k ih => @instFintypeProd (States ι k) Bool ih inferInstance) n

instance statesDecidableEq (n : ℕ) : DecidableEq (States ι n) :=
  Nat.rec (motive := fun k => DecidableEq (States ι k)) (inferInstance : DecidableEq (ι × Bool))
    (fun k ih => by
      let : DecidableEq (States ι k) := ih
      exact (inferInstance : DecidableEq (States ι k × Bool))) n

instance statesNonempty (n : ℕ) : Nonempty (States ι n) :=
  Nat.rec (motive := fun k => Nonempty (States ι k)) (inferInstance : Nonempty (ι × Bool))
    (fun k ih => by
      let : Nonempty (States ι k) := ih
      exact (inferInstance : Nonempty (States ι k × Bool))) n

/-- H is the seed. V couples the tracked spin. The functions W n couple
the following spin to the system consisting of H and n+1 spins. -/
structure Chain (ι : Type) [Fintype ι] [DecidableEq ι] where
  H : Matrix ι ι ℂ
  V : Matrix (ι × Bool) (ι × Bool) ℂ
  W : ∀ n : ℕ, Sample n → Matrix (States ι n × Bool) (States ι n × Bool) ℂ
  herm : H.IsHermitian
  start : Reverses V
  reversing : ∀ n x, Reverses (W n x)
  measurable : ∀ n, StronglyMeasurable (W n)

namespace Chain

variable (C : Chain ι)

/-- The volume n Hamiltonian and the maximum loss through volume n. -/
def run (n : ℕ) : History (Sample n) (States ι n) :=
  Nat.rec (motive := fun k => History (Sample k) (States ι k))
    (History.first C.herm C.start)
    (fun k f => f.append (C.measurable k) (C.reversing k)) n

def amplitude (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :=
  corr ((C.run n).H (take n ω)) (C.run n).Z t

def lossThrough (n : ℕ) (ω : ℕ → ℝ) : ℝ := (C.run n).peak (take n ω)

theorem loss_step (n : ℕ) (ω : ℕ → ℝ) :
    C.lossThrough (n+1) ω =
      max (C.lossThrough n ω) (⨆ t, 1 - C.amplitude (n+1) ω t) := rfl

theorem loss_mono (ω : ℕ → ℝ) : Monotone fun n => C.lossThrough n ω :=
  monotone_nat_of_le_succ fun n => (le_max_left _ _).trans_eq (C.loss_step n ω).symm

theorem loss_measurable (n : ℕ) : Measurable (C.lossThrough n) :=
  (C.run n).measurable_peak.comp (take_measurable _)

theorem loss_bounded (n : ℕ) (ω : ℕ → ℝ) :
    C.lossThrough n ω ∈ Set.Icc (0 : ℝ) 2 := (C.run n).bounded _

theorem deficit_le_loss (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    1 - C.amplitude n ω t ≤ C.lossThrough n ω :=
  (C.run n).deficit_le_peak _ _


variable {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {N ρ : ℝ} {B : ℕ → ℝ}

/-- A mean square hypothesis on each interaction. All the
Hilbert–Schmidt norms here are normalized. -/
structure Moments (C : Chain ι) (ν : ℕ → Measure ℝ) (B : ℕ → ℝ) : Prop where
  start : hsSq C.V ≤ B 0
  finite : ∀ n, Integrable (fun x => hsSq (C.W n x)) (law ν n)
  mean : ∀ n, (∫ x, hsSq (C.W n x) ∂law ν n) ≤ B (n+1)

theorem path (hN : (Fintype.card ι : ℝ) ≤ N) (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hb : C.Moments ν B) (n : ℕ) :
    Path N ρ B n (law ν n) (C.run n) := by
  induction n with
  | zero => exact Path.first (ν := ν 0) C.herm C.start (hν 0) hN hb.start
  | succ n ih =>
    exact ih.more (ν := ν (n+1)) (C.measurable n) (C.reversing n) (hν (n+1)) (hb.finite n) (hb.mean n)

theorem loss_integral (ν : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (n : ℕ) :
    (∫ ω, C.lossThrough n ω ∂Measure.infinitePi ν) =
      ∫ x, (C.run n).peak x ∂law ν n := by
  rw [← take_law ν n, integral_map (take_measurable n).aemeasurable
    (C.run n).measurable_peak.aestronglyMeasurable]
  rfl

end Chain

end Mbl.Sun.Sequence
