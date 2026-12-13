module

public import Squeezing.RadiusNumber

@[expose] public section

/-!
# Spin interactions induced by a contraction on the averaging windows
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

/-- Action on a column of scalars, operators, or vectors. -/
def mix {V : Type} [AddCommMonoid V] [Module ℂ V] (B : Mat N)
    (f : Fin N → V) (i : Fin N) : V := ∑ j, (B i j:ℂ) • f j

/-- The stiffness requires a gap only in the longitudinal component. -/
structure Mixer (B : Mat N) (Δ K : ℝ) : Prop where
  symm : B.IsSymm
  rows : ∀ i, ∑ j, B i j = 1
  contract : ∀ f : Fin N → ℂ, ∑ i, ‖mix B f i‖^2 ≤ ∑ i, ‖f i‖^2
  stiff : ∀ f : Fin N → ℂ, ∑ i, ‖f i‖^2 ≤
    K * ((∑ i, ‖f i‖^2) - Δ * ∑ i, (⟪f i, mix B f i⟫_ℂ).re)
  one : 1 ≤ K
  anisotropy : |Δ| ≤ K
  easy : Δ < 1

def pair (B : Mat N) (U V : Fin N → Op N) : Op N :=
  ∑ i, ∑ j, (B i j:ℂ) • (U i * V j)

def profile (A B : Mat N) : Mat N := A.transpose * B * A

theorem Mixer.positive (h : Mixer B Δ K) : 0 < K := zero_lt_one.trans_le h.one

theorem Mixer.cols (h : Mixer B Δ K) (j : Fin N) : ∑ i, B i j = 1 :=
  (Finset.sum_congr rfl fun i _ => h.symm.apply j i).trans (h.rows j)

theorem Mixer.profile_symm (h : Mixer B Δ K) (A : Mat N) :
    (profile A B).IsSymm := by
  change (profile A B).transpose = _
  rw [profile,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    h.symm.eq,Matrix.mul_assoc]

variable {U V : Fin N → Op N}

theorem pair_eq (B : Mat N) (U V : Fin N → Op N) :
    pair B U V = ∑ i, U i * mix B V i := by
  simp only [pair,mix,Finset.mul_sum,GibbsSymmetry.mul_scalar]

theorem mix_apply (B : Mat N) (U : Fin N → Op N) (v : Space N) (i : Fin N) :
    mix B U i v = mix B (fun j => U j v) i := by
  simp only [mix,sum_apply,smul_apply]

theorem mix_coord (B : Mat N) (f : Fin N → Space N) (i : Fin N) (x : Config N) :
    mix B f i x = mix B (fun j => f j x) i := by
  change (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x) (∑ j, (B i j:ℂ) • f j) = _
  rw [map_sum]
  simp only [mix,map_smul]
  rfl

theorem pair_eval (B : Mat N) (hu : ∀ i, star (U i) = U i) (V : Fin N → Op N)
    (v : Space N) :
    expval (pair B U V) v = ∑ i, (⟪U i v,mix B V i v⟫_ℂ).re := by
  rw [pair_eq,eval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg Complex.re
    (((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hu i)) v (mix B V i v)).symm)

theorem Mixer.vectors (h : Mixer B Δ K) (f : Fin N → Space N) :
    (∑ i, ‖mix B f i‖^2) ≤ ∑ i, ‖f i‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,mix_coord]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i x => ‖f i x‖^2)]
  exact Finset.sum_le_sum fun x _ => h.contract (fun j => f j x)

theorem Mixer.mix_mass (h : Mixer B Δ K) (U : Fin N → Op N) (v : Space N) :
    mass (mix B U) v ≤ mass U v := by
  simp only [Radius.mass,mix_apply]
  exact h.vectors (fun i => U i v)

theorem Mixer.longitudinal (h : Mixer B Δ K) (hu : ∀ i, star (U i) = U i) (v : Space N) :
    mass U v ≤ K * (mass U v - Δ * expval (pair B U U) v) := by
  rw [pair_eval B hu]
  simp only [Radius.mass,EuclideanSpace.norm_sq_eq,PiLp.inner_apply,Complex.re_sum,
    mix_apply,mix_coord]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i x =>
      (⟪U i v x,mix B (fun j => U j v x) i⟫_ℂ).re),
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => h.stiff (fun j => U j v x)

theorem array_cs {ι : Type} [Fintype ι] (f g : ι → Space N) :
    (∑ i, (⟪f i,g i⟫_ℂ).re)^2 ≤ (∑ i, ‖f i‖^2) * ∑ i, ‖g i‖^2 := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖f i‖) (fun i => ‖g i‖))
  refine sq_le_sq.mpr (le_trans ?_ (le_abs_self _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem Mixer.pair_sq (h : Mixer B Δ K) (hu : ∀ i, star (U i) = U i)
    (V : Fin N → Op N) (v : Space N) :
    expval (pair B U V) v ^ 2 ≤ mass U v * mass V v := by
  rw [pair_eval B hu]
  exact (array_cs (fun i => U i v) (fun i => mix B V i v)).trans
    (mul_le_mul_of_nonneg_left (h.mix_mass V v) (mass_nn _ _))

theorem Mixer.pair_abs (h : Mixer B Δ K) (hu : ∀ i, star (U i) = U i)
    (v : Space N) : |expval (pair B U U) v| ≤ mass U v :=
  (sq_le_sq.mp ((h.pair_sq hu U v).trans_eq (sq _).symm)).trans_eq (abs_of_nonneg (mass_nn _ _))

theorem field_star (hs : Axis S) (A : Mat N) (i : Fin N) :
    star (field A S i) = field A S i := hs.row_star _

theorem count_star (A : Mat N) (i : Fin N) : star (count A i) = count A i := nrow_star _


theorem profile_apply (A B : Mat N) (i j : Fin N) :
    profile A B i j = ∑ k, ∑ l, A k i * B k l * A l j := by
  simp only [profile,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem bilinear_profile (A B : Mat N) (S T : Single) :
    Sharp.bilinear S T (profile A B) = pair B (field A S) (field A T) := by
  simp only [Sharp.bilinear,profile_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    scale_sum,pair,field,row,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,
    GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul]
  conv_rhs =>
    enter [2,k,2,l]
    rw [Finset.sum_comm]
  conv_rhs =>
    enter [2,k]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs =>
    enter [2,k]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem component_profile (A B : Mat N) (S : Single) :
    component S (profile A B) = pair B (field A S) (field A S) :=
  bilinear_profile A B S S


theorem pair_sub_left (B : Mat N) (U V R : Fin N → Op N) :
    pair B (fun i => U i - V i) R = pair B U R - pair B V R := by
  simp only [pair,sub_mul,GibbsSymmetry.scalar_sub,Finset.sum_sub_distrib]

theorem pair_sub_right (B : Mat N) (U V R : Fin N → Op N) :
    pair B U (fun i => V i - R i) = pair B U V - pair B U R := by
  simp only [pair,mul_sub,GibbsSymmetry.scalar_sub,Finset.sum_sub_distrib]

theorem Mixer.pair_unit_left (h : Mixer B Δ K) (a : ℂ) (U : Fin N → Op N) :
    pair B (fun _ => a • 1) U = a • ∑ i, U i := by
  rw [pair,Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← scale_sum,← Complex.ofReal_sum,h.cols,Complex.ofReal_one,one_smul,
    GibbsSymmetry.scalar_mul,one_mul]

theorem Mixer.pair_unit_right (h : Mixer B Δ K) (a : ℂ) (U : Fin N → Op N) :
    pair B U (fun _ => a • 1) = a • ∑ i, U i := by
  rw [pair,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← scale_sum,← Complex.ofReal_sum,h.rows,Complex.ofReal_one,one_smul,
    GibbsSymmetry.mul_scalar,mul_one]

theorem Averages.count_sum (h : Averages A d) :
    ∑ i, count A i = number N := by
  simp only [count,nrow,number]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← scale_sum,← Complex.ofReal_sum,h.cols,Complex.ofReal_one,one_smul]

theorem Averages.field_sum (h : Averages A d) (S : Single) :
    ∑ i, field A S i = ∑ i : Fin N, site S i := by
  simp only [field,row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← scale_sum,← Complex.ofReal_sum,h.cols,Complex.ofReal_one,one_smul]

theorem Averages.x_eq (h : Averages A d) :
    field A X = fun i => ((1/2:ℝ):ℂ) • 1 - count A i := by
  funext i
  rw [count,nrow_eq,h.rows,sub_sub_cancel]
  rfl

theorem Averages.x_mass (h : Averages A d) (v : Space N) :
    mass (field A X) v = N/4*‖v‖^2 - expval (number N) v + mass (count A) v := by
  simp only [mass,field,count,nrow_square,h.rows,one_mul,one_pow,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [← eval_sum,show (∑ i, nrow (A i)) = number N from h.count_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem x_pair (ha : Averages A d) (hb : Mixer B Δ K) :
    pair B (field A X) (field A X) =
      (((N:ℝ)/4:ℝ):ℂ) • 1 - number N + pair B (count A) (count A) := by
  rw [ha.x_eq,pair_sub_left,pair_sub_right,pair_sub_right,
    hb.pair_unit_left,hb.pair_unit_left,hb.pair_unit_right,ha.count_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply,add_apply,smul_apply,one_apply_eq_self,
    show ∀ (R : Op N), ((N • R) v) = (N:ℂ) • R v by
      intro R
      rw [← Nat.cast_smul_eq_nsmul ℂ,smul_apply]]
  push_cast
  module

end Squeezing.Radius
