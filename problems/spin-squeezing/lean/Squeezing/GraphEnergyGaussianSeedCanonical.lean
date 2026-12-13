module

public import Squeezing.GraphEnergyGaussianSeedDecision
public import Squeezing.GraphEnergyGaussianSeedHalfTurn

@[expose] public section

/-!
# A centered reference determined by the Hamiltonian and temperature

Erase the record of a random half turn after aligning the spin on a
purification. Reflection symmetry then centers the measured plane for
all times. The spectral decision applies to this single state with
no extra preparation hypotheses.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


variable {F : ∀ i, Op (s.f.sites i)}

def symmetrize (s : Spin.System β χ m) (F σ : ∀ i, Op (s.f.sites i)) (n : ℕ) :=
  balanced (F n) (σ n)

theorem Twirl.symmetrize (w : Twirl s σ) (ht : ∀ i, HalfTurn (F i))
    (hf : ∀ i, Commute (F i) (s.f.H i)) : Twirl s (Seed.symmetrize s F σ) :=
  ⟨fun i => HalfTurn.positive _ (w.pos i),fun i => (ht i).trace (w.trace i),
    fun i _ => (ht i).fixed (s.f.hermitian i) (hf i) (w.invariant i)⟩

theorem commutes_measured (s : Spin.System β χ m) (σ : ∀ i, Op (s.f.sites i))
    {F : ∀ i, Op (s.f.sites i)} (ht : ∀ i, HalfTurn (F i)) (hf : ∀ i, Commute (F i) (s.f.H i)) (t : ℕ → ℝ) (n : ℕ) :
    Commute (F n) (measured s (symmetrize s F σ) t n) := by
  have hu := (propagator_commutes (hf n).symm (t n)).symm
  have hv : Commute (F n) (star (propagator (s.f.H n) (t n))) :=
    Commute.star_right (by rw [(ht n).self]; exact hu)
  exact (hu.mul_right ((ht n).commute (σ n))).mul_right hv

theorem Reference.symmetrize (w : Reference s σ) (h : s.Order)
    (ht : ∀ i, HalfTurn (F i)) (hf : ∀ i, Commute (F i) (s.f.H i)) :
    Centered s (Seed.symmetrize s F σ) := by
  have v := w.toTwirl.symmetrize ht hf
  refine ⟨⟨v,(v.center_iff h).mpr ?_,?_⟩,
    fun t n => (ht n).odd (commutes_measured s σ ht hf t n) (ht n).y,
    fun t n => (ht n).odd (commutes_measured s σ ht hf t n) (ht n).z⟩
  · refine ((w.center_iff h).mp w.center).congr fun n => ?_
    rw [Seed.symmetrize,(ht n).even _ (ht n).x]
  obtain ⟨D,hy⟩ := w.transverse
  refine ⟨D,hy.mono fun i hi => ?_⟩
  have hh : Commute (F i) (jy (s.f.sites i) * jy (s.f.sites i)) := by
    let Y := jy (s.f.sites i)
    change F i*(Y*Y) = Y*Y*F i
    have he : Y*F i = -(F i*Y) := (ht i).y
    rw [mul_assoc Y Y,he,mul_neg Y (F i*Y),←mul_assoc Y (F i),he,
      neg_mul (F i*Y) Y,neg_neg,mul_assoc]
  unfold Seed.symmetrize Ward.prepared
  rw [y_star,(ht i).even _ hh]
  unfold Ward.prepared at hi
  rw [y_star] at hi
  exact hi

def canonical (s : Spin.System β χ m) :=
  symmetrize s (fun i => DiffuseSpin.reflect (s.f.sites i)) (oriented s)

def Symmetric (s : Spin.System β χ m) : Prop :=
  ∀ i, Commute (DiffuseSpin.reflect (s.f.sites i)) (s.f.H i)

theorem canonical_centered (h : s.Order) (hf : Symmetric s) :
    Centered s (canonical s) :=
  (reference h).symmetrize h (fun _ => HalfTurn.physical _) hf

theorem canonical_criterion (h : s.Order) (hf : Symmetric s) :
    Unsqueezed s (canonical s) ∧
      (SomeTime s (canonical s) ↔ s.Two) ∧
      ∀ b : ∀ n, (s.experiments.m n).Frame,
        (SomeTime s (canonical s) ↔ Line (fun n => (s.experiments.spectrum b n).law)) ∧
        (EveryTime s (canonical s) ↔ Low s.spacing (fun n =>
          (s.experiments.spectrum b n).law) 1) := by
  have w := canonical_centered h hf
  exact ⟨w.unsqueezed h,w.two_iff h,fun b => ⟨w.line_iff h b,w.all_iff h b⟩⟩


end Squeezing.Velocity.Pointer.Seed
