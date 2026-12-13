module

public import Squeezing.WeakAxisPairsSource
public import Squeezing.VelocityBlocks

@[expose] public section

/-!
# Two energy estimates from a single quadratic form bound

For a positive threshold h, one test vector selects the squared energy
below h and the squared threshold above it. This controls the high
energy probability and the low energy second moment at the same time.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


namespace Shell
open Velocity (spectral spectral_coeff spectral_level spectral_sq spectral_move)
variable {ι : Type*} [Fintype ι] {H : Op N}
  {B : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ} {A : ℝ}

def test (h x : ℝ) := if x ≤ h then x else h^2/x
def mass (h x : ℝ) := if x ≤ h then x^2 else h^2

theorem test_mul (hh : 0 < h) (x : ℝ) : test h x * x = mass h x := by
  unfold test mass
  split
  · ring
  · rename_i hx
    exact div_mul_cancel₀ _ (hh.trans (not_le.mp hx)).ne'

theorem test_bound (hh : 0 < h) (x : ℝ) :
    (h+x)*test h x^2 ≤ 2*h*mass h x := by
  unfold test mass
  split
  · rename_i hx
    exact mul_le_mul_of_nonneg_right (by linarith only [hx]) (sq_nonneg _)
  · rename_i hx
    have hx' := hh.trans (not_le.mp hx)
    have he : h^2/x ≤ h := (div_le_iff₀ hx').mpr (by nlinarith)
    calc
      _ ≤ 2*x*(h^2/x)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 2*(h^2/x)*h^2 := by field_simp
      _ ≤ _ := by gcongr

def moment (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (h : ℝ) (w : Space N) :=
  ∑ i, mass h (E i)*‖⟪B i,w⟫_ℂ‖^2

def witness (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (h : ℝ) :=
  spectral B (fun i => test h (E i))

theorem overlap (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hh : 0 < h) (w : Space N) :
    (⟪witness B E h w,H w⟫_ℂ).re = moment B E h w := by
  rw [witness,←spectral_move]
  have hd (i : ι) : (witness B E h * H) (B i) = (mass h (E i):ℂ) • B i := by
    rw [mul_apply_eq_comp,he,map_smul,witness,spectral_level,smul_smul,
      ←Complex.ofReal_mul,mul_comm (E i),test_mul hh]
  exact Ward.diagonal_form _ B _ hd w

theorem bound (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hh : 0 < h) (w : Space N) :
    h*‖witness B E h w‖^2+expval H (witness B E h w) ≤ 2*h*moment B E h w := by
  simp only [witness,moment,spectral_sq,Ward.diagonal_form H B E he,spectral_coeff,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (test_bound hh (E i)) (sq_nonneg ‖⟪B i,w⟫_ℂ‖)]

theorem moment_bound (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hh : 0 < h) (ha : 0 ≤ A)
    (ht : ∀ v : Space N, ‖⟪v,H w⟫_ℂ‖^2 ≤ A*(h*‖v‖^2 + expval H v)) :
    moment B E h w ≤ 2*h*A := by
  let u := witness B E h w
  have hl : moment B E h w ^ 2 ≤ ‖⟪u,H w⟫_ℂ‖^2 := by
    rw [←overlap he hh]
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hb := hl.trans ((ht u).trans (mul_le_mul_of_nonneg_left (bound he hh w) ha))
  by_contra! hn
  have hp := lt_of_le_of_lt (by positivity : 0 ≤ 2*h*A) hn
  linarith only [hb,mul_lt_mul_of_pos_left hn hp]


def below (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (h : ℝ) :=
  spectral B (fun i => if E i ≤ h then 1 else 0)

theorem below_level (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (h : ℝ) (i : ι) :
    below B E h (B i) = if E i ≤ h then B i else 0 := by
  rw [below,spectral_level]
  split <;> simp

theorem below_hermitian (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (h : ℝ) :
    star (below B E h) = below B E h :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    fun v w => (spectral_move _ _ v w).symm

theorem moment_eq (he : ∀ i, H (B i) = (E i:ℂ) • B i) (h : ℝ) (w : Space N) :
    moment B E h w = ‖H (below B E h w)‖^2 + h^2*‖w-below B E h w‖^2 := by
  rw [←B.sum_sq_norm_inner_right (H _),←B.sum_sq_norm_inner_right (w-_),
    mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hs : H = spectral B E := by
    apply ContinuousLinearMap.ext
    intro x
    rw [←B.sum_repr x]
    simp only [map_sum,map_smul,he,spectral_level]
  rw [hs,spectral_coeff,inner_sub_right,below,spectral_coeff,mass]
  split <;> simp [mul_pow]

theorem bound_both (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hh : 0 < h) (ha : 0 ≤ A)
    (ht : ∀ v : Space N, ‖⟪v,H w⟫_ℂ‖^2 ≤ A*(h*‖v‖^2 + expval H v)) :
    ‖H (below B E h w)‖^2 + h^2*‖w-below B E h w‖^2 ≤ 2*h*A := by
  rw [←moment_eq he]
  exact moment_bound he hh ha ht


theorem below_idem (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (h : ℝ) :
    below B E h * below B E h = below B E h := by
  apply ContinuousLinearMap.ext
  intro x
  rw [←B.sum_repr x]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,below_level]
  split
  · rw [below_level,ite_eq_left ‹E i ≤ h›]
  · rw [map_zero]

theorem below_norm (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (h : ℝ) (v : Space N) :
    ‖below B E h v‖ ≤ ‖v‖ := by
  refine ((below B E h).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  apply Velocity.spectral_norm B zero_le_one
  intro i
  split <;> simp

theorem diagonal (he : ∀ i, H (B i) = (E i:ℂ) • B i) :
    H = spectral B E := by
  apply ContinuousLinearMap.ext
  intro x
  rw [←B.sum_repr x]
  simp only [map_sum,map_smul,he,spectral_level]

theorem below_eigen (he : ∀ i, H (B i) = (E i:ℂ) • B i) (h : ℝ)
    {x : ℝ} (hx : H v = (x:ℂ) • v) :
    below B E h v = if x ≤ h then v else 0 := by
  have hs : ∀ i, E i ≠ x → ⟪B i,v⟫_ℂ = 0 := by
    intro i hi
    have ht := congrArg (fun w => ⟪B i,w⟫_ℂ) hx
    simp only [diagonal he,spectral_coeff,inner_smul_right] at ht
    exact (mul_eq_zero.mp (show ((E i:ℂ)-x)*⟪B i,v⟫_ℂ = 0 by rw [sub_mul,ht,sub_self])).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast hi))
  have coeff (i : ι) : ⟪B i,below B E h v⟫_ℂ = ⟪B i,if x ≤ h then v else 0⟫_ℂ := by
    rw [below,spectral_coeff]
    by_cases hi : E i = x
    · rw [hi]
      split <;> simp
    · split_ifs <;> simp [hs i hi]
  rw [←B.sum_repr (below B E h v),←B.sum_repr (if x ≤ h then v else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [B.repr_apply_apply,B.repr_apply_apply,coeff]

theorem below_commute {L : Op N} (he : ∀ i, H (B i) = (E i:ℂ) • B i)
    (h : ℝ) (hc : Commute H L) : Commute (below B E h) L := by
  change below B E h * L = L * below B E h
  apply ContinuousLinearMap.ext
  intro x
  rw [←B.sum_repr x]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun i _ => ?_
  have hh : H (L (B i)) = (E i:ℂ) • L (B i) := by
    rw [←mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,he,map_smul]
  rw [mul_apply_eq_comp,mul_apply_eq_comp,below_eigen he h hh,below_level]
  split <;> simp

end Shell

end Pairs
end Squeezing.WeakAxis
