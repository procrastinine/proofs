import Kpz.Fluctuation.Motion

/-!
# Realization by substitution on random variables

The action on continuous functions determines the action on L².
In particular, the point transformations preserve the law and
implement the strongly continuous flow for all fluctuation limits.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

lemma random_symbol (A : observables d) :
    random d (A.val (unitVec d)) = ContinuousMap.toLp 2 (fieldLaw d) ℂ (symbol d A) := by
  have h := random_orbit (symbol d A)
  have he : orbitMap (representation d) (unitVec d) (symbol d A) = A.val (unitVec d) :=
    congrArg (fun T : Operator d => T (unitVec d)) (representation_symbol A)
  exact (congrArg (random d) he.symm).trans h

lemma random_symbol_ae (A : observables d) :
    ⇑(random d (A.val (unitVec d))) =ᵐ[fieldLaw d] symbol d A := by
  rw [random_symbol]
  exact ContinuousMap.coeFn_toLp _ _

namespace Substitutes

def pull (h : Substitutes V) : Variables d →ₗᵢ[ℂ] Variables d :=
  Lp.compMeasurePreservingₗᵢ ℂ h.transform h.preserving

lemma pull_ae (h : Substitutes V) (x : Variables d) :
    ⇑(h.pull x) =ᵐ[fieldLaw d] fun ω => x (h.transform ω) :=
  Lp.coeFn_compMeasurePreserving _ h.preserving

lemma pull_symbol (h : Substitutes V) (A : observables d) :
    random d (V (A.val (unitVec d))) = h.pull (random d (A.val (unitVec d))) := by
  have he : V (A.val (unitVec d)) = (h.action A).val (unitVec d) := by
    rw [action_apply,h.reverse.fixed]
  rw [he]
  apply Lp.ext
  exact (random_symbol_ae (h.action A)).trans
    (((h.pull_ae _).trans (h.preserving.quasiMeasurePreserving.ae_eq_comp
      (random_symbol_ae A))).symm)

theorem substitute (h : Substitutes V) (x : Space d) :
    random d (V x) = h.pull (random d x) := by
  refine test_ext ((random d).continuous.comp V.continuous)
    (h.pull.continuous.comp (random d).continuous) ?_ x
  intro a
  change random d (V (realize d a)) = h.pull (random d (realize d a))
  rw [← multiplier_vacuum a]
  exact h.pull_symbol ⟨_,test_observable a⟩

theorem substitute_ae (h : Substitutes V) (x : Space d) :
    ⇑(random d (V x)) =ᵐ[fieldLaw d] fun ω => random d x (h.transform ω) := by
  rw [h.substitute]
  exact h.pull_ae _

end Substitutes

theorem fieldTime_preserving (hd : 2 ≤ d) (t : ℝ) :
    MeasurePreserving (fieldTime hd t) (fieldLaw d) (fieldLaw d) :=
  (flow_substitutes hd t).preserving

theorem fieldTime_continuous (hd : 2 ≤ d) (x : Variables d) :
    Continuous fun t => (flow_substitutes hd t).pull x := by
  obtain ⟨v,rfl⟩ := (random d).surjective x
  simp_rw [← Substitutes.substitute,flow_apply]
  exact (random d).continuous.comp (evolution_continuous hd v)

theorem fieldTime_convergence (hd : 2 ≤ d) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hx : Strong X) :
    ⇑(random d (time_propagates hd hs hx).vec) =ᵐ[fieldLaw d]
      fun ω => random d hx.vec (fieldTime hd t ω) := by
  rw [evolution_varying hd hs]
  exact (flow_substitutes hd t).substitute_ae hx.vec

end Kpz.Fluctuation
