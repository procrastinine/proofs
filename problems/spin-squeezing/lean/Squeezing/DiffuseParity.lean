module

public import Squeezing.DiffuseModel

@[expose] public section

/-!
# Spin reflection and vanishing transverse means in the product quench
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

open MeanField ThermalQuench

def reflect (N : ℕ) : Op N := (allX N).toLinearIsometry.toContinuousLinearMap

def OddSpin (A : Op N) : Prop := ∀ v, allX N (A v) = -(A (allX N v))

theorem odd_mean (hp : ∀ v, allX N (H v) = H (allX N v)) (ha : OddSpin A) (p t : ℝ) :
    signal H p t A = 0 := by
  have hc : Commute H (reflect N) := ContinuousLinearMap.ext fun v => (hp v).symm
  have hu := (propagator_commutes hc t).symm
  have hv : Commute (reflect N) (star (propagator H t)) := by
    have he : star (reflect N) = reflect N := by
      apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      intro v w
      have hh := (allX N).inner_map_map v (allX N w)
      rw [FieldGround.allX_twice] at hh
      exact hh
    exact Commute.star_right (by rw [he]; exact hu)
  have hx : Commute (reflect N) (jx N) := ContinuousLinearMap.ext FieldGround.allX_jx
  have hr := (hu.mul_right (commutes_product hx p)).mul_right hv
  have hs : reflect N * reflect N = 1 := ContinuousLinearMap.ext FieldGround.allX_twice
  have ho : A*reflect N = -(reflect N*A) := by
    apply ContinuousLinearMap.ext
    intro v
    change A (allX N v) = -allX N (A v)
    rw [ha,neg_neg]
  rw [signal,←Pointer.after_mean,mean,GibbsSymmetry.cyclic,evolve,trace_anti hs ho hr,
    Complex.zero_re]

theorem x_site (i : Fin N) (p : ℝ) : mean (state N p 0) (site X i) = p/2 := by
  have he (b : Config N) : expval (localOp X i) (ket b) = sgn (b i) :=
    HybridGibbs.level_expval _ _ _ (ket_norm b) (x_ket b i)
  rw [site,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,mean_scale,product_mean]
  simp only [he,law_sign]
  ring

theorem x_free (hk : Rotational K) (i : Fin N) (p t : ℝ) :
    signal K p t (site X i) = p/2 := by
  rw [signal,←Pointer.after_mean,Mixed.stationary (propagator_commutes hk.x t)
    (Unitary.mem_iff.mp (propagator_unitary hk.symmetric t)).2,x_site]

theorem odd_z (i : Fin N) : OddSpin (site Z i) := by
  have hz : ∀ b c, Z (!b) (!c) = (-1:ℂ)*Z b c := by
    intro b c;cases b <;> cases c <;> simp [Z,OAT.sign]
  intro v
  rw [site_reflection hz,neg_one_smul ℂ]

theorem even_x (i : Fin N) (c : ℝ) (v : Space N) :
    allX N (shifted X c i v) = shifted X c i (allX N v) := by
  have hx : ∀ b c, X (!b) (!c) = (1:ℂ)*X b c := by
    intro b c;cases b <;> cases c <;> simp [X]
  simp only [shifted,sub_apply,map_sub,site_reflection hx,one_smul,smul_apply,map_smul,
    one_apply_eq_self]

theorem odd_row (w : Fin N → ℝ) : OddSpin (row Z w) := by
  intro v
  simp only [row,sum_apply,map_sum,smul_apply,map_smul,
    show ∀ i : Fin N, allX N (site Z i v) = -site Z i (allX N v) from fun i => odd_z i v,
    smul_neg,Finset.sum_neg_distrib]

theorem z_noise (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R)
    (hf : ∀ v, allX N (H v) = H (allX N v)) (hp : 0 ≤ p) (hu : p ≤ 1)
    (t : ℝ) (w : Fin N → ℝ) :
    amplitude H p t (row Z w) ≤ bound k J t * len w := by
  have hz := noise h a hp hu false 0 t w
  rwa [show direction false = Z from rfl,field_zero,odd_mean hf (odd_row w),abs_zero,
    add_zero] at hz

end Squeezing.DiffuseSpin
