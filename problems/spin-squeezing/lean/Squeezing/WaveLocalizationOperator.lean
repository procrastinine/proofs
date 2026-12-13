module

public import Squeezing.WaveLocalizationSchur

@[expose] public section

/-!
# The commutator of a decaying matrix with a polynomial weight
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {ι : Type*} [Fintype ι]
variable {C d s R σ δ r K : ℝ}

open scoped InnerProductSpace
open DiffuseSpin (len)

abbrev Vectors (ι : Type*) := EuclideanSpace ℝ ι
abbrev Operator (ι : Type*) [Fintype ι] := Vectors ι →L[ℝ] Vectors ι

def unit (j : ι) : Vectors ι := by
  classical
  exact EuclideanSpace.single j 1

def entry (A : Operator ι) (i j : ι) := A (unit j) i

theorem unit_norm (j : ι) : ‖unit j‖ = 1 := by
  rw [unit,PiLp.norm_single,norm_one]

theorem unit_inner (i : ι) (v : Vectors ι) : ⟪unit i,v⟫_ℝ = v i := by
  classical
  rw [unit,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem entry_adjoint (A : Operator ι) (i j : ι) :
    entry (ContinuousLinearMap.adjoint A) i j = entry A j i := by
  rw [entry,←unit_inner,ContinuousLinearMap.adjoint_inner_right,real_inner_comm,unit_inner]
  rfl

theorem resolve (v : Vectors ι) : ∑ j, (v j:ℝ) • unit j = v := by
  classical
  apply PiLp.ext
  intro i
  rw [show ∀ w : Vectors ι, w i = EuclideanSpace.proj i w from fun _ => rfl,map_sum]
  simp [unit,PiLp.single_apply]

theorem apply_eq (A : Operator ι) (v : Vectors ι) (i : ι) :
    A v i = ∑ j, entry A i j * v j := by
  have he := congrArg (fun w => EuclideanSpace.proj i (A w)) (resolve v)
  simp only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.coe_proj] at he
  exact he.symm.trans (sum_congr rfl fun j _ => mul_comm _ _)

variable [PseudoMetricSpace ι]

def scale (x : ι) (R r : ℝ) : Operator ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => (radius R x i)^r * v i)
      map_add' := by
        intro v w
        apply PiLp.ext
        intro i
        change _ * (v i+w i) = _ * v i + _ * w i
        ring
      map_smul' := by
        intro a v
        apply PiLp.ext
        intro i
        change _ * (a*v i) = a * (_ * v i)
        ring }

theorem scale_apply (x : ι) (R r : ℝ) (v : Vectors ι) (i : ι) :
    scale x R r v i = (radius R x i)^r * v i := rfl

theorem scale_unit (x : ι) (hR : 1 ≤ R) (r : ℝ) :
    scale x R r (unit x) = R^r • unit x := by
  classical
  apply PiLp.ext
  intro i
  rw [scale_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases he : i=x
  · subst i
    rw [radius,dist_self,max_eq_left (zero_le_one.trans hR)]
  simp [unit,he]

def Decay (A : Operator ι) (K d σ : ℝ) : Prop :=
  ∀ i j, |entry A i j| ≤ K*(1+dist i j)^(-(d+σ))

variable {A : Operator ι}

theorem Decay.adjoint (h : Decay A K d σ) : Decay (ContinuousLinearMap.adjoint A) K d σ := by
  intro i j
  rw [entry_adjoint,dist_comm]
  exact h j i

theorem commutator_apply (x : ι) (hR : 1 ≤ R) (r : ℝ) (A : Operator ι)
    (v : Vectors ι) (i : ι) :
    (scale x R r * A - A * scale x R r) v i =
      ∑ j, entry A i j * ((radius R x i)^r/(radius R x j)^r - 1) * scale x R r v j := by
  change scale x R r (A v) i - A (scale x R r v) i = _
  rw [scale_apply,apply_eq A,apply_eq A,_root_.Finset.mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [scale_apply]
  have hp := Real.rpow_pos_of_pos (radius_pos hR x j) r
  field_simp

theorem commutator (g : Growth ι C d) (h : Decay A K d σ)
    (hk : 0 ≤ K) (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ)
    (x : ι) (hR : 1 ≤ R) (v : Vectors ι) :
    let W := scale x R (order d δ)
    ‖(W*A-A*W) v‖ ≤ K*cost C d σ δ * R^(-δ) * ‖W v‖ := by
  let r := order d δ
  let W := scale x R r
  have hr : 0 ≤ r := add_nonneg (div_nonneg g.degree (by norm_num)) hδ.le
  have hp := add_nonneg g.degree (hδ.trans hs).le
  change len (fun i => (W*A-A*W) v i) ≤ K*cost C d σ δ * R^(-δ) * len (fun j => W v j)
  apply g.perturbation x hR hk hδ hs
  intro i
  rw [commutator_apply _ hR]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (weighted_decay x _ _ hR hr hδ hu hp hk (h i j))
    (abs_nonneg _)

end Squeezing.WaveLocalization
