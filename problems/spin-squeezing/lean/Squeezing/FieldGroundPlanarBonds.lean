module

public import Squeezing.FieldGroundLayerResponse

@[expose] public section

/-!
# Product energy and correlations of XXZ bonds

To compare a ground vector with the aligned product we use Pauli
matrix elements. The factor one quarter converts the product of two
Pauli matrices to the product of physical spins.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert ChainOperators Exchange Conjecture SpinTraces OAT HybridCasimir HybridCap
  CollectiveTraces
open scoped InnerProductSpace

variable {n : ℕ}

theorem x_flip_site (i : Fin n) (v : Space n) : localOp X i v = flipUnitary i v := by
  apply PiLp.ext
  intro x
  have he : flip i x = Function.update x i (!(x i)) := by
    funext j
    by_cases h : j=i <;> simp [ChainOperators.flip,Function.update,h]
  change localOp X i v x = v (flip i x)
  rw [he,localOp_apply,Fintype.sum_bool]
  cases hb : x i <;> simp [X]

theorem y_flip_site (i : Fin n) : localOp Y i = (2:ℂ) • transverseSite i 1 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  have he : flip i x = Function.update x i (!(x i)) := by
    funext j
    by_cases h : j=i <;> simp [ChainOperators.flip,Function.update,h]
  change localOp Y i v x = 2 * transverseSite i 1 0 v x
  rw [local_y,he,localOp_apply,Fintype.sum_bool]
  cases hb : x i <;> simp [z,Y,sign,hb] <;> ring

def Pauli (A : Single) : Prop :=
  ∀ {m : ℕ} (i : Fin m), (localOp A i).toLinearMap.IsSymmetric ∧ ‖localOp A i‖ ≤ 1

theorem x_pauli : Pauli X := by
  intro n i
  constructor
  · intro v w
    change inner ℂ (localOp X i v) w = inner ℂ v (localOp X i w)
    rw [x_flip_site,x_flip_site,flip_symmetric]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [x_flip_site,LinearIsometryEquiv.norm_map,one_mul]

theorem y_pauli : Pauli Y := by
  intro n i
  rw [y_flip_site]
  constructor
  · exact (show (transverseSite i 1 0).toLinearMap.IsSymmetric from
      transverseSite_symmetric i 1 0).smul (by simpa only [Complex.ofReal_ofNat] using! Complex.conj_ofReal 2 :
        (starRingEnd ℂ) (2:ℂ) = 2)
  rw [norm_smul]
  norm_num
  linarith only [transverseSite_norm i 1 0 (by norm_num)]

theorem z_pauli : Pauli Z := by
  intro n i
  rw [z_diagonal]
  constructor
  · exact diagonal_symmetric _ (fun x => by cases h : x i <;> simp [sign])
  exact diagonal_norm _ _ zero_le_one fun x => by cases h : x i <;> simp [sign]

theorem pauli_norm {A : Single} (h : Pauli A) (i : Fin n)
    {v : Space n} (hu : ‖v‖=1) : ‖localOp A i v‖ ≤ 1 := by
  refine ((localOp A i).le_opNorm v).trans ?_
  rw [hu,mul_one]
  exact (h i).2

def corr (A : Single) (v : Space n) (i j : Fin n) : ℝ :=
  (inner ℂ (localOp A i v) (localOp A j v)).re

theorem corr_bound {A : Single} (h : Pauli A) (i j : Fin n)
    {v : Space n} (hu : ‖v‖=1) : |corr A v i j| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul (pauli_norm h _ hu) (pauli_norm h _ hu) (norm_nonneg _) zero_le_one).trans
    (one_mul _).le

theorem bond_energy (i j : Fin n) (r d : ℝ) (v : Space n) :
    expval (bond i j r d) v = -r/4 * (corr X v i j + corr Y v i j) + d/4*corr Z v i j := by
  have h {A : Single} (ha : Pauli A) : expval (localOp A i * localOp A j) v = corr A v i j :=
    congrArg Complex.re ((ha i).1 v (localOp A j v)).symm
  rw [bond,axialBond,QuarticThermal.form_add,expval_rsmul,expval_rsmul,dotOp,
    QuarticThermal.form_add,QuarticThermal.form_add,h x_pauli,h y_pauli,h z_pauli]
  ring

theorem bond_cost (i j : Fin n) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    {v : Space n} (hu : ‖v‖=1) :
    -(2*r+d)/4 ≤ expval (bond i j r d) v := by
  rw [bond_energy]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (corr_bound x_pauli i j hu)).2 hr,
    mul_le_mul_of_nonneg_left (abs_le.mp (corr_bound y_pauli i j hu)).2 hr,
    mul_le_mul_of_nonneg_left (abs_le.mp (corr_bound z_pauli i j hu)).1 hd]

theorem zz_product (i j : Fin n) (h : i ≠ j) :
    expval (localOp Z i * localOp Z j) (plusX n) = 0 := by
  let v := localOp Z i (localOp Z j (plusX n))
  have hv : flipUnitary i v = -v := by
    apply PiLp.ext
    intro x
    change v (flip i x) = -v x
    unfold v
    rw [z_diagonal,z_diagonal,diagonal_apply,diagonal_apply,diagonal_apply,diagonal_apply,
      show plusX n (flip i x) = plusX n x from rfl]
    have hs : sign (flip i x i) = -sign (x i) := by
      cases hx : x i <;> simp [sign,ChainOperators.flip,hx]
    rw [hs,show flip i x j = x j by simp [ChainOperators.flip,Ne.symm h],neg_mul]
  have ht := (flipUnitary i).inner_map_map (plusX n) v
  rw [show flipUnitary i (plusX n) = plusX n from rfl,hv,inner_neg_right] at ht
  change (inner ℂ (plusX n) v).re = 0
  rw [neg_eq_self.mp ht,Complex.zero_re]

theorem bond_product (i j : Fin n) (r d : ℝ) (h : i ≠ j) :
    expval (bond i j r d) (plusX n) = -r/4 := by
  have hd : expval (dotOp i j) (plusX n) = 1 := by
    rw [expval,pauli_pair i j h,show permute (Equiv.swap i j) (plusX n) = plusX n from rfl,
      inner_sub_right,inner_smul_right]
    norm_num [inner_self_eq_norm_sq_to_K,plusX_norm]
  rw [bond,axialBond,QuarticThermal.form_add,expval_rsmul,expval_rsmul,hd,zz_product i j h]
  ring

theorem xy_product (i j : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    expval (bond i j r 0) (plusX n) ≤ -r/4 := by
  by_cases h : i=j
  · subst j
    have hx : corr X (plusX n) i i = 1 := by
      rw [corr,norm_square,x_flip_site,LinearIsometryEquiv.norm_map,plusX_norm,one_pow]
    have hy : 0 ≤ corr Y (plusX n) i i := by rw [corr,norm_square]; positivity
    rw [bond_energy,hx]
    linarith only [mul_nonneg hr hy]
  exact (bond_product i j r 0 h).le

end Squeezing.FieldGround.Layers
