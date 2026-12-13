module

public import Squeezing.DiffuseSigns
public import Squeezing.GraphEnergyMeanMoments
public import Squeezing.FieldGroundXXZ
public import Squeezing.WardPrepared

@[expose] public section

/-!
# Quantum fluctuations and changes of the input sign
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Ward Velocity GuardHilbert Conjecture
open HybridProduct ThermalQuench ThermalTail

variable {A : Op N} {D : Single}

theorem axis_move (ha : Axis D) (i : Fin N) (v w : Space N) :
    ⟪v,localOp D i w⟫_ℂ = ⟪localOp D i v,w⟫_ℂ :=
  ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (ha.pauli_star i)) v w).symm

theorem z_flips (i : Fin N) (b : Config N) :
    localOp Z i (ket b) = ket (flip i b) := by
  have hr : localOp Z i = (2:ℂ) • diagonal (fun x => z x i) := by
    rw [FieldGround.Layers.z_diagonal]
    ext v x
    simp only [smul_apply,PiLp.smul_apply,diagonal_apply,smul_eq_mul]
    cases h : x i <;> norm_num [z,OAT.sign,h] <;> ring
  rw [hr,smul_apply,z_ket,smul_smul]
  norm_num

theorem sign_cost (A : Op N) (i : Fin N) (b : Config N) :
    Signs.cost (fun b => expval A (ket b)) i b ≤
      ‖comm (localOp Z i) A (ket b)‖^2 := by
  have he : ⟪ket (flip i b),comm (localOp Z i) A (ket b)⟫_ℂ =
      ⟪ket b,A (ket b)⟫_ℂ - ⟪ket (flip i b),A (ket (flip i b))⟫_ℂ := by
    have hf : flip i (flip i b) = b := (flip i).symm_apply_apply b
    rw [TowerIdentity.comm,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      inner_sub_right,axis_move z_axis,z_flips,z_flips,hf]
  have h := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ)
    (ket (flip i b)) (comm (localOp Z i) A (ket b)))
  rw [he,Complex.sub_re,ket_norm,one_mul] at h
  exact (sq_le_sq.mpr (h.trans (le_abs_self _)))

theorem ket_expval (h : A.toLinearMap.IsSymmetric) (v : Space N) :
    ‖⟪v,A v⟫_ℂ‖^2 = expval A v ^2 := by
  have hr : ⟪A v,v⟫_ℂ = ⟪v,A v⟫_ℂ := h v v
  have he : ⟪v,A v⟫_ℂ = (expval A v:ℂ) := by
    apply Complex.ext
    · rfl
    have hh := congrArg Complex.im ((inner_conj_symm (𝕜:=ℂ) (A v) v).trans hr)
    simp only [Complex.conj_im] at hh
    rw [Complex.ofReal_im]
    linarith
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem different (A : Op N) {b c : Config N} (h : c ≠ b) :
    ‖⟪ket c,A (ket b)⟫_ℂ‖^2 ≤
    ∑ i, ‖⟪ket c,comm (localOp X i) A (ket b)⟫_ℂ‖^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (Finset.single_le_sum
    (f:=fun i => ‖⟪ket c,comm (localOp X i) A (ket b)⟫_ℂ‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [TowerIdentity.comm,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    inner_sub_right,axis_move x_axis,MeanField.x_ket,MeanField.x_ket,map_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,←sub_mul,norm_mul,mul_pow]
  have hs : ‖(sgn (c i):ℂ) - (sgn (b i):ℂ)‖^2 = 4 := by
    cases hc : c i <;> cases hb : b i <;> simp [hc,hb] at hi <;> norm_num [sgn]
  rw [hs]
  nlinarith [sq_nonneg ‖⟪ket c,A (ket b)⟫_ℂ‖]

theorem ket_parseval (v : Space N) : ∑ b, ‖⟪ket b,v⟫_ℂ‖^2 = ‖v‖^2 := by
  obtain ⟨d,hd⟩ := ket_basis N
  simpa only [hd] using d.sum_sq_norm_inner_right v

theorem pure_variance (h : A.toLinearMap.IsSymmetric) (b : Config N) :
    ‖A (ket b)‖^2 - expval A (ket b)^2 ≤
      ∑ i, ‖comm (localOp X i) A (ket b)‖^2 := by
  rw [←ket_parseval (A (ket b)),←ket_expval h,←Finset.sum_erase_eq_sub
    (Finset.mem_univ b)]
  have he : (∑ i, ‖comm (localOp X i) A (ket b)‖^2) =
      ∑ c, ∑ i, ‖⟪ket c,comm (localOp X i) A (ket b)⟫_ℂ‖^2 := by
    rw [Finset.sum_comm]
    simp only [ket_parseval]
  rw [he]
  exact (Finset.sum_le_sum fun c hc => different A (Finset.ne_of_mem_erase hc)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Squeezing.DiffuseSpin
