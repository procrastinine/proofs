module

public import Squeezing.GraphEnergySharpLocal

@[expose] public section

/-!
# Collections of spin modes for the variational bound

A spatial profile is normalized in Euclidean norm. The family may contain
several different orthonormal bases, with their number as a Bessel bound.
Different modes may have different classical gaps, including zero.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {v : ι → Fin N → ℝ} {w : κ → Fin N → ℝ} {L K : ℝ}

structure Frame (v : ι → Fin N → ℝ) (L : ℝ) : Prop where
  unit : ∀ i, ∑ j, v i j ^ 2 = 1
  bessel : ∀ x : Fin N → ℝ, ∑ i, (∑ j, v i j * x j)^2 ≤ L * ∑ j, x j ^ 2

def fluct (σ : Op N) (A : Single) (v : ι → Fin N → ℝ) :=
  ∑ i, cov σ (row A (v i)) (row A (v i))

def charge (σ : Op N) (A : Single) (v : ι → Fin N → ℝ) (k : ι → ℝ) :=
  ∑ i, k i * mean σ (row A (v i)) ^ 2

def total (f : Single → ℝ) := f X + f Y + f Z

def Envelope (G : Op N) (v : ι → Fin N → ℝ) (k : ι → ℝ) (D q : ℝ) :=
  ∀ σ : Op N, ∀ d : Density σ, d.entropy + mean σ G ≤
    q - total (fun A => charge σ A v k) + D * total (fun A => fluct σ A v)

theorem Frame.append (hv : Frame v L) (hw : Frame w K) :
    Frame (Sum.elim v w) (L+K) := by
  constructor
  · rintro (i|j)
    · exact hv.unit i
    exact hw.unit j
  intro x
  rw [Fintype.sum_sum_type,add_mul]
  exact add_le_add (hv.bessel x) (hw.bessel x)

theorem Frame.restrict (hv : Frame v L) (s : Finset ι) :
    Frame (fun i : s => v i) L := by
  refine ⟨fun i => hv.unit _,fun x => ?_⟩
  rw [←Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => (∑ j, v i j*x j)^2)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
    sq_nonneg _)).trans (hv.bessel x)

theorem fluct_append (σ : Op N) (A : Single) (v : ι → Fin N → ℝ) (w : κ → Fin N → ℝ) :
    fluct σ A (Sum.elim v w) = fluct σ A v + fluct σ A w :=
  Fintype.sum_sum_type _

theorem charge_append (σ : Op N) (A : Single) (v : ι → Fin N → ℝ) (w : κ → Fin N → ℝ)
    (k : ι → ℝ) (l : κ → ℝ) :
    charge σ A (Sum.elim v w) (Sum.elim k l) = charge σ A v k + charge σ A w l :=
  Fintype.sum_sum_type _

theorem fluct_nonneg {σ : Op N} (d : Density σ) {A : Single} (ha : Axis A)
    (v : ι → Fin N → ℝ) : 0 ≤ fluct σ A v :=
  Finset.sum_nonneg fun _ _ => cov_self_nonneg d (row_symmetric ha _)

end Squeezing.GraphEnergy.Sharp
