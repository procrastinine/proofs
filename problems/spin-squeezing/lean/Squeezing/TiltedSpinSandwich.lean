module

public import Squeezing.TiltedSpinReadout

@[expose] public section

/-!
# A finite comparison for the true detector cost

One direction follows the chosen shear r exactly. For the lower
bound, the determinant divided by the trace is a lower bound on the
smallest eigenvalue, including when the shear differs from the
least-squares coefficient.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

open CollectiveTraces
variable {H : Op N} {q t r : ℝ}

def trial (σ H : Op N) (t r : ℝ) :=
  mean σ (residual H t r ^ 2) / ((1+r^2)*signal σ H t^2)

def gramTrace (σ H : Op N) (t r : ℝ) :=
  mean σ (residual H t r ^ 2) + 2*r*mean σ (residual H t r*dz N) +
    (1+r^2)*mean σ (dz N^2)

def gramDet (σ H : Op N) (t r : ℝ) :=
  mean σ (residual H t r ^ 2)*mean σ (dz N^2) - mean σ (residual H t r*dz N)^2

def floorCost (σ H : Op N) (t r : ℝ) :=
  gramDet σ H t r / (gramTrace σ H t r * signal σ H t^2)

theorem gram_lower (σ H : Op N) (t r : ℝ) {u v : ℝ} (he : u^2+v^2=1) :
    gramDet σ H t r ≤ gramTrace σ H t r * quadratic σ (residual H t r) r u v := by
  let U := residual H t r
  let R := mean σ (U^2)
  let Z := mean σ (dz N^2)
  let C := mean σ (U*dz N)
  change R*Z-C^2 ≤ (R+2*r*C+(1+r^2)*Z)*(R*u^2+2*C*u*(r*u+v)+Z*(r*u+v)^2)
  linear_combination sq_nonneg ((R+r*C)*u+(C+r*Z)*(r*u+v)) +
    sq_nonneg (C*u+Z*(r*u+v)) - (R*Z-C^2)*he

theorem Symmetric.trial (h : Symmetric H) (hn : 0 < N) (d : Equilibrium σ p)
    (hs : signal σ H t ≠ 0) (r : ℝ) : Witness (output σ H t) (trial σ H t r) := by
  rw [h.witness hn d t r]
  refine ⟨hs,unitScale r,-r*unitScale r,scale_unit r,le_of_eq ?_⟩
  rw [quadratic,TiltedSpin.trial,neg_mul,add_neg_cancel,mul_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,add_zero,unitScale,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem Symmetric.lower (h : Symmetric H) (hn : 0 < N) (d : Equilibrium σ p)
    (ht : 0 < gramTrace σ H t r) (hw : Witness (output σ H t) q) : floorCost σ H t r ≤ q := by
  obtain ⟨hs,u,v,he,hu⟩ := (h.witness hn d t r).mp hw
  rw [floorCost,div_le_iff₀ (by positivity)]
  exact (gram_lower σ H t r he).trans
    ((mul_le_mul_of_nonneg_left hu ht.le).trans_eq (by ring))

theorem Symmetric.sandwich (h : Symmetric H) (hn : 0 < N) (d : Equilibrium σ p)
    (hs : signal σ H t ≠ 0) (ht : 0 < gramTrace σ H t r) :
    floorCost σ H t r ≤ Mixed.cost (output σ H t) ∧
      Mixed.cost (output σ H t) ≤ TiltedSpin.trial σ H t r := by
  have hl : ∀ q ∈ {q | Witness (output σ H t) q}, floorCost σ H t r ≤ q :=
    fun _ hw => h.lower hn d ht hw
  exact ⟨le_csInf ⟨_,h.trial hn d hs r⟩ hl,csInf_le ⟨_,hl⟩ (h.trial hn d hs r)⟩

end Squeezing.TiltedSpin
