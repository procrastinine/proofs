import Kpz.Profile.WaveSpectralFactor
import Kpz.Profile.WaveWindow
import Kpz.Profile.ScatterStripKernel
import Kpz.Profile.ScatterPairEstimate

/-!
# Analytic Gram matrix of the innovations

Subtracting the prediction of the transported charge replaces its
momentum denominators by a polynomial factor. In this form the Gram
matrix continues holomorphically throughout the strip, and distinct
lattice translates are orthogonal for every pair of real parameters.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {a s : ℕ} (R : RectangleModule ι d a s) (S : Kpz.LaxFamily.Setting n d)
  (hS : IsDefiningSU S) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


def cut (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :=
  (R.realGate S hS ha.le ha₀ u).bn (R.action q) 0

def vector (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :=
  innovation (spectralW (halfWidth a s) u) (cut R S hS ha₀ ha q u)

def gram (q : Matrix (Fin d) (Fin d) ℂ) (u v : ℂ) :=
  (spectralW (halfWidth a s) u + spectralW (halfWidth a s) v - 1) *
    R.holomorphicPair ha₀ ha q u v

lemma charge (hh : q.IsHermitian) (ht : trace q = 0) (u : ℝ) :
    (R.realGate S hS ha.le ha₀ u).ChargeGate (R.action q) q
      (1 - 1/spectralW (halfWidth a s) u) := by
  have h := R.charge_loss S hS ha₀ ha hh ht u
  have hk : (2:ℝ)^2 * S.V.cT * S.𝔤.Cadj / 2 = 1 := fixedData_kappa R hS ha.le
  rw [siteLoss,hk,Complex.ofReal_one] at h
  exact h

include hs in
lemma predict (hh : q.IsHermitian) (ht : trace q = 0) (u : ℝ)
    (x : Hs d) (hx : x ∈ HL (Iic 0)) :
    spectralW (halfWidth a s) u * ⟪Sh (-1) x,cut R S hS ha₀ ha q u⟫_ℂ =
      (spectralW (halfWidth a s) u-1) * ⟪x,cut R S hS ha₀ ha q u⟫_ℂ :=
  charge_prediction (charge R S hS ha₀ ha hh ht u)
    (spectralW_ne (width_ge_one ha₀ hs) (strip_real u)) hx

lemma left (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :
    cut R S hS ha₀ ha q u ∈ HL (Iic 0) :=
  (R.realGate S hS ha.le ha₀ u).bn_mem 0

include hs in
theorem orthogonal (hh : q.IsHermitian) (ht : trace q = 0)
    (u v : ℝ) (m : ℕ) (hm : 0 < m) :
    ⟪vector R S hS ha₀ ha q u,Sh (-(m:ℤ)) (vector R S hS ha₀ ha q v)⟫_ℂ = 0 :=
  innovation_shift (innovation_left _ (left R S hS ha₀ ha q v))
    (predict R S hS ha₀ ha hs hh ht u) hm

include hs in
theorem covariance (hh : q.IsHermitian) (ht : trace q = 0) (u v : ℝ) :
    ⟪vector R S hS ha₀ ha q u,vector R S hS ha₀ ha q v⟫_ℂ = gram R ha₀ ha q u v := by
  rw [vector,vector,innovation_pair (left R S hS ha₀ ha q u) (left R S hS ha₀ ha q v)
    (predict R S hS ha₀ ha hs hh ht u) (predict R S hS ha₀ ha hs hh ht v),
    spectralW_real,cut,cut,R.cut_pair S hS ha₀ ha hh ht]
  rfl

lemma differentiable_gram (q : Matrix (Fin d) (Fin d) ℂ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E} {u v : E → ℂ}
    (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z)
    (hu' : u z ∈ strip) (hv' : v z ∈ strip) :
    DifferentiableAt ℂ (fun w => gram R ha₀ ha q (u w) (v w)) z := by
  have h {g : E → ℂ} (hg : DifferentiableAt ℂ g z) :
      DifferentiableAt ℂ (fun w => spectralW (halfWidth a s) (g w)) z :=
    (hg.pow 2).add (differentiableAt_const _)
  exact (((h hu).add (h hv)).sub (differentiableAt_const _)).mul
    (R.differentiable_pair ha₀ ha q hu hv hu' hv')

def kernel (hs : 1 ≤ s) (hh : q.IsHermitian) (ht : trace q = 0) :
    StripKernel (fun u v => ⟪vector R S hS ha₀ ha q u,vector R S hS ha₀ ha q v⟫_ℂ) where
  K := gram R ha₀ ha q
  real u v := (covariance R S hS ha₀ ha hs hh ht u v).symm
  left _ hz _ hw := (differentiable_gram R ha₀ ha q differentiableAt_id
    (differentiableAt_const _) hw hz).differentiableWithinAt
  right _ hz _ hw := (differentiable_gram R ha₀ ha q (differentiableAt_const _)
    differentiableAt_id hz hw).differentiableWithinAt
  continuous _ hz := (differentiable_gram R ha₀ ha q differentiableAt_fst
    differentiableAt_snd hz.1 hz.2).continuousAt.continuousWithinAt

open scoped Matrix.Norms.L2Operator

def gramBound (q : Matrix (Fin d) (Fin d) ℂ) :=
  12 * (d:ℝ)^4 * ((d:ℝ)+1)^4 * ‖q‖^2

omit [NeZero d] in
lemma gramBound_nonneg (q : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ gramBound q := by
  unfold gramBound
  positivity

include hs in
theorem gram_norm (ht : trace q = 0) {z : ℂ} (hz : z ∈ strip) :
    ‖gram R ha₀ ha q (conj z) z‖ ≤
      gramBound q * s^2 * (s + |z.re|)^2 / (1-2*|z.im|) := by
  have hd : (a:ℝ) ≤ d := by exact_mod_cast ha.le
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hm : halfWidth a s ≤ ((d:ℝ)+1)*s := by
    unfold halfWidth
    nlinarith [show 0 ≤ (d:ℝ) by positivity]
  have hw := spectralW_pair (width_ge_one ha₀ hs) hm hz
  have hq := R.holomorphicPair_bound ha₀ ha hs ht hz
  have hu : ((d:ℝ)+1) * s + |z.re| ≤ ((d:ℝ)+1) * (s+|z.re|) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (abs_nonneg z.re)]
  rw [gram,norm_mul]
  refine (mul_le_mul hw hq (norm_nonneg _) (by positivity)).trans ?_
  have hv : 0 < 1-2*|z.im| := by linarith [show |z.im| < 1/2 from hz]
  calc
    _ ≤ 4 * (((d:ℝ)+1) * (s+|z.re|))^2 *
        (3 * (d:ℝ)^4 * (d+1:ℝ)^2 * ‖q‖^2 * s^2 / (1-2*|z.im|)) := by gcongr
    _ = _ := by unfold gramBound; ring

end Innovation
end Kpz.Profile.Cut
