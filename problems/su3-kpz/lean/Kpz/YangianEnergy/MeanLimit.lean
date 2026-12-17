import Kpz.YangianEnergy.MeanPolynomial
import Kpz.YangianEnergy.SmoothLimit

/-!
# Smooth thermodynamic limits on finite parameter spaces

A geometric finite-size estimate for the observable itself implies
the corresponding estimate for its first derivative on every bounded
parameter set. The boost and Hessian calculations use arbitrary pairs
of directions, so we keep the derivative estimate uniform over the
entire unit ball. Closure of the class of observables then yields
smoothness at every finite order.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Filter Topology
namespace Thermodynamic



open scoped ContDiff

private lemma quadratic_error (f g h : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s, HasDerivAt g (h s) s) {C t : ℝ} (hc : 0 ≤ C)
    (hb : ∀ s, |h s| ≤ C) (ht : 0 < t) :
    |f t - f 0 - t * g 0| ≤ C * t^2 := by
  have h₁ : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have h₂ : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g ht h₁.continuousOn (fun u _ => hf u)
  obtain ⟨r,_,hu⟩ := exists_hasDerivAt_eq_slope g h hs.1 h₂.continuousOn (fun u _ => hg u)
  rw [sub_zero,eq_div_iff ht.ne',mul_comm] at he
  rw [sub_zero,eq_div_iff hs.1.ne'] at hu
  rw [← he,← mul_sub,← hu,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hs.1]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (hb r) hs.2.le hs.1.le hc) ht.le).trans_eq
    (by ring)

namespace AffineFamily
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    (B : AffineFamily E ι)


variable {B} {f : ℕ → E → ℝ} {u : E → ℝ}

def LocalGeometric (f : ℕ → E → ℝ) := ∀ R : ℝ, 0 < R → Geometric {x | ‖x‖ ≤ R} f

lemma derivative_geometric (hf : B.MeanPolynomial (fun n _ => f n))
    (hg : LocalGeometric f) (R : ℝ) (hR : 0 < R) :
    Geometric {p : E × E | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ 1}
      (fun n p => fderiv ℝ (f n) p.1 p.2) := by
  have hd := hf.along (d := id) zero_le_one (fun _ hx => hx)
  have hdd := hd.along (d := id) zero_le_one (fun _ hx => hx)
  obtain ⟨C,hc,k,h⟩ := hdd.bound
  refine (hg (R+1) (by positivity)).derivative (fun p s => p.1 + s • p.2) ?_ hc k ?_
  · intro p hp s hs
    refine (norm_add_le ..).trans (add_le_add hp.1 ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right hs.1 hp.2).trans (by linarith [hs.2])
  filter_upwards [h] with n hn p hp t ht
  rw [zero_smul,add_zero]
  let F (s : ℝ) := f n (p.1+s • p.2)
  let G (s : ℝ) := fderiv ℝ (f n) (p.1+s • p.2) p.2
  let H (s : ℝ) := fderiv ℝ (fun x => fderiv ℝ (f n) x p.2) (p.1+s • p.2) p.2
  have he := quadratic_error F G H (path_derivative (hf.diff n p.2) p.1 p.2)
    (path_derivative (hd.diff n p.2) p.1 p.2) (by positivity : 0 ≤ C*(n:ℝ)^k)
    (fun s => hn p.2 hp.2 _) ht
  simpa only [F,G,zero_smul,add_zero] using he

theorem differentiated (hf : B.MeanPolynomial (fun n _ => f n))
    (hg : LocalGeometric f) (hu : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    Differentiable ℝ u ∧ ∀ v : E,
      B.MeanPolynomial (fun n _ x => fderiv ℝ (f n) x v) ∧
      LocalGeometric (fun n x => fderiv ℝ (f n) x v) ∧
      ∀ x, Tendsto (fun n => fderiv ℝ (f n) x v) atTop (𝓝 (fderiv ℝ u x v)) := by
  have hd := derivative_limit (fun n => hf.diff n 0) hu (fun R hR => by
    obtain ⟨C,q,hc,hp,hr,he⟩ := derivative_geometric hf hg R hR
    refine ⟨C,q,hc,hp,hr,?_⟩
    filter_upwards [he] with n hn x v hx hv
    exact hn (x,v) ⟨hx,hv⟩)
  refine ⟨hd.1,fun v => ⟨hf.along (d := fun _ => v) (norm_nonneg v) (fun _ _ => le_rfl),
    ?_,fun x => hd.2 x v⟩⟩
  intro R hR
  obtain ⟨C,q,hc,hp,hr,he⟩ := derivative_geometric hf hg R hR
  refine ⟨C*‖v‖,q,by positivity,hp,hr,?_⟩
  filter_upwards [he] with n hn x hx
  let T := fderiv ℝ (f (n+1)) x - fderiv ℝ (f n) x
  have ht : ‖T‖ ≤ C*q^n := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro z hz
    rw [Real.norm_eq_abs]
    exact hn (x,z) ⟨hx,hz.le⟩
  rw [mul_right_comm]
  exact (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem smooth (hf : B.MeanPolynomial (fun n _ => f n))
    (hg : LocalGeometric f) (hu : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    ContDiff ℝ ∞ u := by
  rw [contDiff_infty]
  intro k
  induction k generalizing f u with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (differentiated hf hg hu).1.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    obtain ⟨hd,he⟩ := differentiated hf hg hu
    refine ⟨hd,by simp,?_⟩
    intro v
    obtain ⟨h₁,h₂,h₃⟩ := he v
    exact ih h₁ h₂ h₃

end AffineFamily
end Thermodynamic
end Kpz.Yangian
