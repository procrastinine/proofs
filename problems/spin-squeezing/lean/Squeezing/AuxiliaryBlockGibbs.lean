module

public import Squeezing.AuxiliaryBlockRotation
public import Squeezing.AuxiliaryBlockSelector

@[expose] public section

/-!
# The aligned mean and spin length of a finite quantum block

We evaluate Gibbs expectations of a mean-field Heisenberg magnet with
a field along an arbitrary planar direction. The direction may change
with the volume. Both the exchange strength and the field strength
are allowed to approach their limits along arbitrary sequences.
-/

noncomputable section
namespace Squeezing.AuxiliaryBlock

open ChainOperators Exchange HybridCasimir HybridGibbs Conjecture Velocity
open Layer.Thermal Filter
open scoped Topology

variable {n N : ℕ} {x y J u w r : ℝ} {U W : ℕ → ℝ}

def axialH (n : ℕ) (J ω : ℝ) :=
  magnet n J + ((-ω/volume n:ℝ):ℂ) • jz (2*n)

def H (n : ℕ) (J ω x y : ℝ) :=
  magnet n J + ((-ω/volume n:ℝ):ℂ) • planar (2*n) x y

def level (J ω : ℝ) (i : Index n) :=
  -J*radial i/volume n + (-ω/volume n)*axial i

def centered (n : ℕ) (r : ℝ) :=
  ((1/volume n^2:ℝ):ℂ) • casimir (2*n) - ((r^2:ℝ):ℂ) • (1 : Op (2*n))

theorem axial_eigen (J ω : ℝ) (i : Index n) :
    axialH n J ω ((levels n).B i) = ((level J ω i:ℝ):ℂ) • (levels n).B i := by
  rw [axialH,add_apply,magnet_eigen,smul_apply,(levels n).hm,smul_smul,←add_smul,
    ←Complex.ofReal_mul,←Complex.ofReal_add]
  rfl

theorem boltzmann (J ω β : ℝ) (i : Index n) :
    Real.exp (-β*level J ω i) =
      exchangeWeight (β*J) i * selector n (β*ω) (q i) := by
  rw [exchangeWeight,q,selector_eq,←Real.exp_add,level]
  congr 1
  ring

theorem axial_gibbs (n : ℕ) (J ω β : ℝ) (A : Op (2*n)) :
    gibbs (axialH n J ω) A β =
      avg n (β*J) (β*ω) (fun i => GuardHilbert.expval A ((levels n).B i)) := by
  rw [gibbs_diagonal _ _ _ (levels n).B (level J ω) (axial_eigen J ω)]
  simp only [avg,mass,boltzmann]

theorem invariance {A : Op N} (hA : Rotational A) (x y : ℝ) :
    Commute (expo (planar N x y) quarter) A := by
  have hp : Commute A (planar N x y) :=
    (HybridQuench.commute_scalar hA.x.symm _).symm.add_right
      (HybridQuench.commute_scalar hA.y.symm _).symm
  exact (HybridQuench.commute_scalar hp.symm _).exp_left

theorem rotated (n : ℕ) (J ω : ℝ) (h : x^2+y^2=1) :
    SemiconjBy (expo (planar (2*n) (-y) x) quarter) (axialH n J ω) (H n J ω x y) :=
  SemiconjBy.add_right (invariance (magnet_rotational n J) (-y) x)
    (scalar (rotation _ h) _)

theorem aligned (n : ℕ) (J ω β : ℝ) (h : x^2+y^2=1) :
    gibbs (H n J ω x y) (planar (2*n) x y) β / volume n =
      polarization n (β*J) (β*ω) := by
  have hv := inverse_turn (planar (2*n) (-y) x) (-quarter)
  rw [neg_neg] at hv
  rw [←gibbs_transfer (rotated n J ω h) (rotation _ h) (inverse_turn _ _) hv,
    axial_gibbs,polarization,avg,avg,div_right_comm]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [level_expval _ _ _ ((levels n).B.norm_eq_one i) ((levels n).hm i),mul_div_assoc]
  rfl

theorem centered_eigen (r : ℝ) (i : Index n) :
    centered n r ((levels n).B i) =
      ((casimirDensity i-r^2:ℝ):ℂ) • (levels n).B i := by
  rw [centered,sub_apply,smul_apply,smul_apply,one_apply_eq_self,(levels n).hE,
    smul_smul,←sub_smul,←Complex.ofReal_mul,←Complex.ofReal_sub]
  rw [casimirDensity,radial,one_div,inv_mul_eq_div]

theorem centered_commute (n : ℕ) (r x y : ℝ) :
    Commute (expo (planar (2*n) x y) quarter) (centered n r) :=
  SemiconjBy.sub_right (scalar (invariance (Rotational.total_spin _) _ _) _)
    (scalar (Commute.one_right _) _)

theorem square (n : ℕ) (J ω β r : ℝ) (h : x^2+y^2=1) :
    gibbs (H n J ω x y) (centered n r ^ 2) β =
      avg n (β*J) (β*ω) (fun i => (casimirDensity i-r^2)^2) := by
  have hv := inverse_turn (planar (2*n) (-y) x) (-quarter)
  rw [neg_neg] at hv
  rw [←gibbs_transfer (rotated n J ω h) ((centered_commute _ _ _ _).pow_right 2)
    (inverse_turn _ _) hv,axial_gibbs]
  congr 1
  funext i
  apply level_expval _ _ _ ((levels n).B.norm_eq_one i)
  rw [pow_two,mul_apply_eq_comp,centered_eigen,map_smul,centered_eigen,smul_smul,
    Complex.ofReal_pow,pow_two ((casimirDensity i-r^2:ℝ):ℂ)]

theorem aligned_limit {J ω β x y : ℕ → ℝ} (h : ∀ n, x n^2+y n^2=1)
    (ho : Ordered u r) (hu : Tendsto (fun n => β n*J n) atTop (𝓝 u))
    (hw : 0 < w) (hf : Tendsto (fun n => β n*ω n) atTop (𝓝 w)) :
    Tendsto (fun n => gibbs (H n (J n) (ω n) (x n) (y n))
      (planar (2*n) (x n) (y n)) (β n) / volume n) atTop (𝓝 (r / Real.tanh (w*r) - 1/w)) := by
  rw [←response_eq]
  exact (polarization_limit ho hu hw hf).congr' (Eventually.of_forall
    fun n => (aligned n (J n) (ω n) (β n) (h n)).symm)

theorem radius_squared (ho : Ordered u r) (hu : Tendsto U atTop (𝓝 u))
    (hf : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => avg n (U n) (W n) (fun i => (casimirDensity i-r^2)^2)) atTop
      (𝓝 0) := by
  apply squeeze_zero' _ _ (radius_limit ho hu hf)
  · filter_upwards with n
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_pos (exchange_pos _ _) (selector_pos _ _ _)).le (sq_nonneg _))
      (mass_pos _ _ (selector_pos _ _)).le
  filter_upwards [volume_large] with n hn
  apply div_le_div_of_nonneg_right _ (mass_pos _ _ (selector_pos _ _)).le
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨j,hj,he⟩ := top i
  have hb : casimirDensity i ∈ Set.Icc (0:ℝ) 1 := by
    rw [casimirDensity,he]
    exact density_bound hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  apply mul_le_mul_of_nonneg_left _ (mul_pos (exchange_pos _ _) (selector_pos _ _ _)).le
  have ha : |casimirDensity i-r^2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hb.1,hb.2,ho.radius,ho.bound]
  dsimp only
  rw [←sq_abs (casimirDensity i-r^2),pow_two |casimirDensity i-r^2|]
  exact mul_le_of_le_one_right (abs_nonneg _) ha

theorem concentration {J ω β x y : ℕ → ℝ} (h : ∀ n, x n^2+y n^2=1)
    (ho : Ordered u r) (hu : Tendsto (fun n => β n*J n) atTop (𝓝 u))
    (hf : Tendsto (fun n => β n*ω n) atTop (𝓝 w)) :
    Tendsto (fun n => gibbs (H n (J n) (ω n) (x n) (y n))
      (centered n r ^ 2) (β n)) atTop (𝓝 0) :=
  (radius_squared ho hu hf).congr' (Eventually.of_forall fun n =>
    (square n (J n) (ω n) (β n) r (h n)).symm)

end Squeezing.AuxiliaryBlock
