import Kpz.Fluctuation.PhaseDensity
import Kpz.Fluctuation.GaussianLaw
import Kpz.Fluctuation.EvenField

/-!
# What joint Gaussianity would imply

Suppose every difference of a future and an initial linear probe
were Gaussian. The characteristic function of each difference
would then depend only on its variance. Since the two-time covariance
is symmetric, this would make the time operator self-adjoint when
tested between any two exponentials of linear probes.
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

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

open ProbabilityTheory
open scoped NNReal
variable {v w : Space d}

variable {x y : Space d}

lemma RealVector.sub (hx : RealVector x) (hy : RealVector y) : RealVector (x-y) := by
  filter_upwards [hx,hy,Lp.coeFn_sub (random d x) (random d y)] with ω he hf h
  rw [map_sub,h,Pi.sub_apply,Complex.sub_im,he,hf,sub_zero]

lemma RealVector.substitute (h : Substitutes V) (hv : RealVector v) : RealVector (V v) := by
  filter_upwards [h.substitute_ae v,h.preserving.quasiMeasurePreserving.ae hv] with ω he hf
  rw [he]
  exact hf

lemma IsPhase.substitute (h : Substitutes V) (hy : IsPhase y w) :
    ⇑(random d (V y)) =ᵐ[fieldLaw d] phase (V w) := by
  filter_upwards [h.substitute_ae y,h.substitute_ae w,
    h.preserving.quasiMeasurePreserving.ae_eq_comp hy.2] with ω he hf hg
  rw [he,phase,hf]
  exact hg

lemma conjugate_phase {z : ℂ} (hz : z.im = 0) :
    conj (Complex.exp (Complex.I*z)) = Complex.exp (-(Complex.I*z)) := by
  have he : conj z = z := Complex.ext (by simp) (by simp [hz])
  rw [← Complex.exp_conj,map_mul,he,Complex.conj_I,neg_mul]

lemma field_inner (x y : Space d) :
    ⟪x,y⟫_ℂ = ∫ ω, ⟪random d x ω,random d y ω⟫_ℂ ∂fieldLaw d :=
  ((random d).inner_map_map x y).symm.trans (L2.inner_def _ _)

lemma inner_exponential (u z : ℂ) (he : u.im = 0) :
    ⟪Complex.exp (Complex.I*u),Complex.exp (Complex.I*z)⟫_ℂ =
      Complex.exp (Complex.I*(z-u)) := by
  rw [RCLike.inner_apply,mul_sub,sub_eq_add_neg,Complex.exp_add,conjugate_phase he]

lemma phase_pair (h : Substitutes V) (hx : IsPhase x v) (hy : IsPhase y w) :
    ⟪x,V y⟫_ℂ = ∫ ω, phase (V w-v) ω ∂fieldLaw d := by
  rw [field_inner]
  apply integral_congr_ae
  filter_upwards [hx.1.real,hx.2,hy.substitute h,Lp.coeFn_sub (random d (V w)) (random d v)]
    with ω he hf hg hs
  rw [hf,hg,phase,phase,phase,map_sub,hs]
  exact inner_exponential _ _ he

lemma centered_exponential (hv : RealVector v) (hm : (⟪unitVec d,v⟫_ℂ).re = 0)
    (hg : HasGaussianLaw (reading v) (fieldLaw d)) :
    ∫ ω, phase v ω ∂fieldLaw d = Complex.exp (-((‖v‖^2:ℝ):ℂ)/2) := by
  have h := hv.charFun 1
  rw [Complex.ofReal_one,one_smul,hg.map_eq_gaussianReal,variance_eq_integral
    (reading_measurable v).aemeasurable,reading_mean,hm] at h
  simp only [sub_zero,hv.second,charFun_gaussianReal] at h
  rw [← h]
  simp [Real.coe_toNNReal _ (sq_nonneg _),neg_div]

def GaussianPair (V : Space d ≃ₗᵢ[ℂ] Space d) : Prop :=
  ∀ v w, LinearProbe v → LinearProbe w → HasGaussianLaw (reading (V w-v)) (fieldLaw d)

lemma GaussianPair.pairing (hg : GaussianPair V) (h : Substitutes V)
    (hx : IsPhase x v) (hy : IsPhase y w) :
    ⟪x,V y⟫_ℂ = Complex.exp (-((‖V w-v‖^2:ℝ):ℂ)/2) := by
  rw [phase_pair h hx hy]
  apply centered_exponential ((hy.1.real.substitute h).sub hx.1.real) _ (hg _ _ hx.1 hy.1)
  have he := V.inner_map_map (unitVec d) w
  rw [h.fixed] at he
  rw [inner_sub_right,he,Complex.sub_re,hx.1.mean,hy.1.mean,sub_zero]

theorem GaussianPair.symmetric (hd : 2 ≤ d) (hg : GaussianPair (flow hd t))
    (hx : IsPhase x v) (hy : IsPhase y w) :
    ⟪x,flow hd t y⟫_ℂ = ⟪flow hd t x,y⟫_ℂ := by
  rw [← inner_conj_symm (flow hd t x) y,hg.pairing (flow_substitutes hd t) hx hy,
    hg.pairing (flow_substitutes hd t) hy hx,hx.1.distance_symm hd hy.1]
  simp [← Complex.exp_conj,map_ofNat]

theorem GaussianPair.double (hd : 2 ≤ d) (hg : GaussianPair (flow hd t)) (x : Space d) :
    evolution hd (t+t) x = x := by
  refine phase_induction (P:=fun y => evolution hd (t+t) y = y)
    (isClosed_eq (evolution hd (t+t)).continuous continuous_id) ?_ ?_ ?_ x
  · intro y w hy
    have he : flow hd t y = (flow hd t).symm y := by
      apply phase_total
      intro z v hz
      rw [hg.symmetric hd hz hy,← (flow hd t).inner_map_map z ((flow hd t).symm y),
        LinearIsometryEquiv.apply_symm_apply]
    rw [evolution_add]
    change flow hd t (flow hd t y) = y
    rw [he,LinearIsometryEquiv.apply_symm_apply]
  · intro y z hy hz
    rw [map_add,hy,hz]
  · intro c y hy
    rw [map_smul,hy]

end Kpz.Fluctuation
