module

public import Squeezing.GraphSpinAngleFamilyTime
public import Squeezing.GraphSpinAngleFamilyReadout
public import Squeezing.GraphSpinSparseRowsKernel
public import Squeezing.GraphDynamicsXXZ

@[expose] public section

/-!
# Signed bonds with independent planar and axial profiles
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

open GraphEnergy (Mat Upper)
open Sparse (total centered width Kernels growth sizeFactor angularFactor nuSmall nuSharp threshold)

namespace Signed


section Finite
variable {N : ℕ}

def interaction (K : Op N) (X Z : Mat N) :=
  K - ((1/2:ℝ):ℂ) • GraphEnergy.V X X Z

theorem common (K : Op N) (P : Mat N) (J Jz : ℝ) :
    interaction K (J • P) (Jz • P) = xxz K J Jz P := rfl

theorem split (X : Mat N) (J : ℝ) :
    centered X J = X + GraphEnergy.residual 0 J := by
  rw [Sparse.centered,GraphEnergy.residual,zero_sub,smul_neg,sub_eq_add_neg]

theorem restore (K : Op N) (X Z : Mat N) (J Jz : ℝ) :
    model K J (J-Jz) (centered X J) (centered Z Jz) =
      interaction K X Z + (offset N J:ℂ) • (1:Op N) := by
  have hh : model K J (J-Jz) (centered X J) (centered Z Jz) =
      model (interaction K X Z) J (J-Jz) (GraphEnergy.residual 0 J)
        (GraphEnergy.residual 0 Jz) := by
    rw [split,split,model,model,generator,generator,interaction,GraphEnergy.V_add,smul_add]
    abel
  have hz : GraphEnergy.V (0:Mat N) 0 0 = 0 := by
    simpa only [smul_zero,Complex.ofReal_zero,zero_smul ℂ (GraphEnergy.V (0:Mat N) 0 0)]
      using GraphEnergy.V_scale (0:Mat N) 0 0 0
  have hs : ((1/2:ℝ):ℂ) • (0:Op N) = 0 := by module
  rw [hh,model_eq,xxz,smul_zero,smul_zero,hz,hs,sub_zero]

end Finite

variable {n : ℕ → ℕ} {K : ∀ k, Op (n k+2)} {X Z : ∀ k, Mat (n k+2)}
    {J Jz δ C η q b β U : ℝ} {t : ℕ → ℝ}

def residual (X : ∀ k, Mat (n k+2)) (J : ℝ) := fun k => centered (X k) J

def system (K : ∀ k, Op (n k+2)) (X Z : ∀ k, Mat (n k+2)) :=
  fun k => interaction (K k) (X k) (Z k)

theorem literal (K : ∀ k, Op (n k+2)) (X Z : ∀ k, Mat (n k+2)) (J Jz : ℝ) :
    (fun k => quench (family K J (J-Jz) (residual X J) (residual Z Jz) k)) =
      (fun k => quench (system K X Z k)) := by
  funext k t
  rw [family,residual,residual,restore,quench_offset]
  rfl

/-- Each volume may have a different interaction graph. The signs
of individual couplings are arbitrary. The extra rotationally invariant
operator may be set to zero. -/
structure Magnet (X Z : ∀ k, Mat (n k+2)) (J Jz δ C η : ℝ) (K : ∀ k, Op (n k+2)) : Prop where
  size : Tendsto n atTop atTop
  coupling : J ≠ Jz
  upper : δ < J
  bound : 0 < C
  exponent : 0 < η
  bonds : ∀ᶠ k in atTop, Kernels (X k) (Z k) J Jz δ C η
  exchange : ∃ κ M : ℝ, 0 ≤ κ ∧ 0 ≤ M ∧ 2*κ < δ ∧
    ∀ᶠ k in atTop, Rotational (K k) ∧
      (∀ v, -κ*expval (loss (n k+2)) v ≤ expval (K k) v) ∧
      (∀ v, expval (K k) v ≤ M*expval (loss (n k+2)) v)

namespace Magnet

theorem zero (hn : Tendsto n atTop atTop) (ha : J ≠ Jz) (hδ : 0 < δ) (hu : δ < J)
    (hc : 0 < C) (hη : 0 < η)
    (hb : ∀ᶠ k in atTop, Kernels (X k) (Z k) J Jz δ C η) :
    Magnet X Z J Jz δ C η (fun _ => 0) := by
  let p : Parameters := ⟨J,δ,C,0,0,by simpa using hδ,hu,hc,le_rfl,le_rfl⟩
  refine ⟨hn,ha,hu,hc,hη,hb,0,0,le_rfl,le_rfl,p.gap,Eventually.of_forall fun k => ?_⟩
  have hh := zero_exchange p (n k+2)
  exact ⟨hh.rotation,hh.lower,hh.upper⟩

variable (h : Magnet X Z J Jz δ C η K)
include h

theorem graphs :
    ∃ p : Parameters, p.J = J ∧ Graphs p K (residual X J) (residual Z Jz) := by
  obtain ⟨κ,M,hκ,hM,hg,hk⟩ := h.exchange
  let p : Parameters := ⟨J,δ,width C J Jz,κ,M,hg,h.upper,Sparse.width_pos h.bound _ _,hκ,hM⟩
  refine ⟨p,rfl,h.size,?_⟩
  filter_upwards [h.bonds,hk] with k hb he
  have hn : 0 < n k+2 := by omega
  obtain ⟨hx,hz⟩ := hb.norms h.bound.le h.exponent hn
  exact ⟨hn,⟨he.1,he.2.1,he.2.2⟩,hb.planar,hb.axial,hx,hz⟩

theorem weaken (hq : 0 < q) (he : q ≤ η) :
    Magnet X Z J Jz δ C q K :=
  { h with exponent := hq, bonds := h.bonds.mono fun _ hk => hk.weaken h.bound.le hq.le he }

end Magnet

end Signed

end Squeezing.GraphSpin.Angle
