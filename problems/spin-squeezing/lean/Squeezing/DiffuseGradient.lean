module

public import Squeezing.DiffusePoincare

@[expose] public section

/-!
# Removing the dependence of an observable on a site
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
open GibbsSymmetry HybridQuench
variable {A B D U V : Op N} {i : Fin N}

def grad (i : Fin N) (A : Op N) :=
  ‖ad (localOp X i) A‖ + ‖ad (localOp Z i) A‖

theorem grad_nonneg (i : Fin N) (A : Op N) : 0 ≤ grad i A :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem grad_x (i : Fin N) (A : Op N) : ‖ad (localOp X i) A‖ ≤ grad i A :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem grad_z (i : Fin N) (A : Op N) : ‖ad (localOp Z i) A‖ ≤ grad i A :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem bound_ad (A B : Op N) : ‖ad A B‖ ≤ 2*‖A‖*‖B‖ := by
  rw [ad_eq]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
    (by ring))

theorem gen (i : Fin N) (D : Single) :
    localOp D i =
      ((D true true+D false false)/2) • (1:Op N) +
      ((D true true-D false false)/2) • localOp Z i +
      ((D true false+D false true)/2) • localOp X i +
      ((D true false-D false true)/2) • (localOp Z i * localOp X i) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,smul_apply,mul_apply_eq_comp,one_apply_eq_self]
  rw [SpinTraces.same_site]
  apply PiLp.ext
  intro b
  have he := Function.update_eq_self i b
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,localOp_apply,Fintype.sum_bool]
  cases h : b i <;> rw [h] at he <;> simp [he,X,Z,OAT.sign] <;> ring

theorem generated (hx : Commute (localOp X i) B) (hz : Commute (localOp Z i) B) (D : Single) :
    Commute (localOp D i) B := by
  rw [gen i D]
  exact (((commute_scalar (Commute.one_left _) _).add_left
    (commute_scalar hz _)).add_left (commute_scalar hx _)).add_left
      (commute_scalar (hz.mul_left hx) _)

def fixAxis (U A : Op N) := (1/2:ℂ) • (A + U*A*U)

theorem fix_commute (hu : U*U = 1) (A : Op N) : Commute U (fixAxis U A) := by
  rw [fixAxis]
  apply commute_scale
  change U*(A+U*A*U) = (A+U*A*U)*U
  rw [mul_add,add_mul,←mul_assoc U,←mul_assoc U,hu,one_mul,mul_assoc (U*A),hu,mul_one,add_comm]

theorem fix_other (h : Commute V A) (hv : Commute V U) : Commute V (fixAxis U A) :=
  commute_scale (h.add_right ((hv.mul_right h).mul_right hv)) _

theorem fix_anti (h : Commute V A) (hv : V*U = -(U*V)) : Commute V (fixAxis U A) := by
  rw [fixAxis]
  apply commute_scale
  apply h.add_right
  change V*(U*A*U) = U*A*U*V
  rw [←mul_assoc V,←mul_assoc V,hv,neg_mul (U*V) A,mul_assoc U,h.eq,
    neg_mul (U*(A*V)) U,mul_assoc U,mul_assoc A,hv,mul_neg A (U*V),mul_neg U (A*(U*V)),neg_neg]
  simp only [mul_assoc]

theorem fix_bound (hu : ‖U‖ ≤ 1) (A : Op N) :
    ‖fixAxis U A‖ ≤ ‖A‖ := by
  have e : ‖U*A*U‖ ≤ ‖A‖ := calc
    _ ≤ ‖U*A‖*‖U‖ := norm_mul_le _ _
    _ ≤ (1*‖A‖)*1 := mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) hu (norm_nonneg _) (by positivity)
    _ = _ := by ring
  rw [fixAxis,norm_smul]
  norm_num
  linarith [norm_add_le A (U*A*U)]

theorem fix_step (hu : ‖U‖ ≤ 1) (he : U*U = 1) (A B : Op N) :
    ‖fixAxis U B-A‖ ≤ ‖B-A‖ + ‖ad U A‖ := by
  have h : fixAxis U B-A = fixAxis U (B-A) + (1/2:ℂ) • (ad U A*U) := by
    rw [fixAxis,fixAxis,ad_eq,mul_sub,sub_mul,sub_mul,mul_assoc A,he,mul_one]
    module
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add (fix_bound hu _) ?_)
  have hb : ‖ad U A*U‖ ≤ ‖ad U A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hb


theorem strip (A : Op N) (s : Finset (Fin N)) :
    ∃ B : Op N, (∀ i ∈ s, ∀ T, Commute (localOp T i) B) ∧ ‖B-A‖ ≤ ∑ i ∈ s, grad i A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B,hb,ha⟩ := ih
    refine ⟨fixAxis (localOp X i) (fixAxis (localOp Z i) B),?_,?_⟩
    · intro j hj T
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact generated (fix_commute (x_axis.square _) _) (fix_anti (fix_commute
          (z_axis.square _) _) (by rw [zx_anti,neg_neg])) T
      have hji : j ≠ i := by intro he;exact hi (he ▸ hjS)
      exact fix_other (fix_other (hb _ hjS T)
        (site_commute T Z j i hji))
        (site_commute T X j i hji)
    rw [Finset.sum_insert hi,grad]
    refine (fix_step (x_axis.norm i) (x_axis.square i) _ _).trans ?_
    linarith only [ha,fix_step (z_axis.norm i) (z_axis.square i) A B]

theorem local_comm {s : Finset (Fin N)} (hb : Supported s B) (A : Op N) :
    ‖ad B A‖ ≤ 2*‖B‖*(∑ i ∈ s, grad i A) := by
  obtain ⟨D,hd,he⟩ := strip A s
  have hz : ad B D = 0 := by rw [ad_eq,(hb.commutes hd).eq,sub_self]
  have hr := bound_ad B (D-A)
  rw [map_sub,hz,zero_sub,norm_neg] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left he (by positivity))

end Squeezing.DiffuseSpin
