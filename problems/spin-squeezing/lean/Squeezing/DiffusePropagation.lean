module

public import Squeezing.DiffuseGrowth
public import Squeezing.DiffusePull

@[expose] public section

/-!
# A volume-independent commutator bound at both time signs
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}

abbrev Tests (N : ℕ) := Index N ⊕ (Index N × Index N)

def tests (H A : Op N) (s : ℝ) : Tests N → Op N :=
  Sum.elim (fun i => pull H A (probe i) s)
    (fun ij => pair H A (probe ij.1) (probe ij.2) s)

def changes (H A : Op N) (s : ℝ) : Tests N → Op N :=
  Sum.elim (fun i => Complex.I • pull H A (ad (probe i) H) s)
    (fun ij => rate H A (probe ij.1) (probe ij.2) s)

theorem tests_deriv (h : H.toLinearMap.IsSymmetric) (A : Op N) (s : ℝ) (i : Tests N) :
    HasDerivAt (fun t => tests H A t i) (changes H A s i) s := by
  cases i with
  | inl j => exact pull_deriv h _ _ _
  | inr ij => exact pair_deriv h _ _ _ _

theorem test_size (h : H.toLinearMap.IsSymmetric) (A : Op N) (s : ℝ) :
    ∑ i, ‖tests H A s i‖ = size (translate H A s) := by
  rw [Fintype.sum_sum_type,size,twice_eq,total_eq]
  conv_lhs => rhs; rw [Fintype.sum_prod_type]
  simp only [tests,Sum.elim_inl,Sum.elim_inr,pull_norm h,pair_norm h]

theorem repeated (a : Expansion H k J R) (A : Op N) :
    ∑ i, ∑ j, ‖ad (ad (probe j) H) (ad (probe i) A)‖ ≤ 8*k*J*twice A := by
  rw [twice_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←total_eq]
  exact forces a _

def speed (k : ℕ) (J : ℝ) := 8*k*J+32*k^2*J+16*k*J

theorem speed_pos (k : ℕ) (h : 0 ≤ J) : 0 ≤ speed k J := by unfold speed;positivity

theorem change_bound (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R)
    (A : Op N) (s : ℝ) :
    ∑ i, ‖changes H A s i‖ ≤ speed k J * ∑ i, ‖tests H A s i‖ := by
  rw [test_size h,Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_prod_type]
  simp only [changes,Sum.elim_inl,Sum.elim_inr,norm_smul,Complex.norm_I,one_mul,pull_norm h]
  refine (add_le_add (forces a _)
    (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => rate_bound h _ _ _ _)).trans ?_
  simp only [Finset.sum_add_distrib]
  let B := translate H A s
  have hr : ∑ i, ∑ j, ‖ad (ad (probe i) H) (ad (probe j) B)‖ ≤ 8*k*J*twice B := by
    rw [Finset.sum_comm]
    exact repeated a _
  refine (add_le_add le_rfl (add_le_add (add_le_add (repeated a B) hr)
    (forces₂ a B))).trans ?_
  have hp := a.positive
  have ht := total_pos B
  have hw := twice_pos B
  unfold speed size
  change 8*k*J*total B + _ ≤ _ * (total B + twice B)
  linarith only [show 0 ≤ (8*(k:ℝ)*J+32*k^2*J)*twice B by positivity,
    show 0 ≤ 16*(k:ℝ)*J*total B by positivity]

theorem propagation (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R)
    (A : Op N) (t : ℝ) :
    size (translate H A t) ≤ size A * Real.exp (speed k J*|t|) := by
  have he := sum_growth (f:=tests H A) (g:=changes H A)
    (tests_deriv h A) (change_bound h a A) t
  rwa [test_size h,test_size h,translate_zero] at he

theorem single_total {i : Fin N} (ha : Supported {i} A) : total A ≤ 4 * ‖A‖ := by
  have hx : ∑ j, grad j A = grad i A := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro j _ hj
    have ht : j ∉ ({i} : Finset (Fin N)) := by simpa
    rw [grad,ad_outside ha _ ht,ad_outside ha _ ht,norm_zero,zero_add]
  rw [total,hx,grad]
  linarith only [ad_shrink x_axis i A,ad_shrink z_axis i A]

theorem single_size {i : Fin N} (ha : Supported {i} A) : size A ≤ 20 * ‖A‖ := by
  have hx : twice A = total (ad (localOp X i) A) + total (ad (localOp Z i) A) := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro j _ hj
    have ht : j ∉ ({i} : Finset (Fin N)) := by simpa
    rw [ad_outside ha _ ht,ad_outside ha _ ht]
    simp [total,grad]
  rw [size,hx]
  linarith only [single_total ha,single_total (ad_local ha X i),
    single_total (ad_local ha Z i),ad_shrink x_axis i A,ad_shrink z_axis i A]

def bound (k : ℕ) (J t : ℝ) := 20 * Real.exp (speed k J*|t|)

theorem bound_pos (k : ℕ) (J t : ℝ) : 0 < bound k J t := by unfold bound;positivity

theorem spread (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R)
    {D : Single} (hx : Axis D) (i : Fin N) (t : ℝ) :
    size (translate H (localOp D i) t) ≤ bound k J t := by
  refine (propagation h a _ t).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (single_size (Supported.site D (Finset.mem_singleton_self i))).trans
    (mul_le_of_le_one_right (by norm_num) (hx.norm _))

end Squeezing.DiffuseSpin
