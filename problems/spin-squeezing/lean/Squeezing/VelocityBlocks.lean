module

public import Squeezing.VelocityTail
public import Squeezing.VelocityThermal

@[expose] public section

/-!
# Multiplying by an operator with restricted matrix elements

Choose a label for each incoming and outgoing basis vector. Retain only
the matrix elements whose two labels agree. This operation contracts the
operator norm. If the incoming probabilities are at most q times the
outgoing probabilities within a block, moving a retained factor through
the thermal norm costs at most √q times the original operator norm.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {H A U : Op N} {β : ℝ}
  {ι : Type*} [Fintype ι] {E : ι → ℝ}

theorem spectral_coeff (b : OrthonormalBasis ι ℂ (Space N)) (f : ι → ℝ)
    (i : ι) (v : Space N) :
    inner ℂ (b i) (spectral b f v) = (f i:ℂ)*inner ℂ (b i) v := by
  classical
  rw [←b.sum_repr v,map_sum,inner_sum,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,spectral_level,inner_smul_right,inner_smul_right,inner_smul_right,b.inner_eq_ite]
  by_cases hij : i = j
  · subst j
    ring
  rw [ite_eq_right hij]
  ring

theorem spectral_move (b : OrthonormalBasis ι ℂ (Space N)) (f : ι → ℝ)
    (v w : Space N) :
    inner ℂ v (spectral b f w) = inner ℂ (spectral b f v) w := by
  rw [←b.sum_repr v,map_sum,sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,spectral_level,inner_smul_left,inner_smul_left,inner_smul_left,
    Complex.conj_ofReal,spectral_coeff]

theorem spectral_sq (b : OrthonormalBasis ι ℂ (Space N)) (f : ι → ℝ) (v : Space N) :
    ‖spectral b f v‖^2 = ∑ i, (f i)^2*‖inner ℂ (b i) v‖^2 := by
  rw [←b.sum_sq_norm_inner_right]
  simp only [spectral_coeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem spectral_norm (b : OrthonormalBasis ι ℂ (Space N)) {f : ι → ℝ} {L : ℝ}
    (hl : 0 ≤ L) (hf : ∀ i, |f i| ≤ L) : ‖spectral b f‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hl fun v => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,spectral_sq,←b.sum_sq_norm_inner_right v,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2

variable (b : OrthonormalBasis ι ℂ (Space N)) (src dst : ι → ℤ)

def slice (l : ℤ) : Op N := spectral b (fun i => if dst i = l then 1 else 0)

theorem slice_sq (l : ℤ) (v : Space N) :
    ‖slice b dst l v‖^2 = ∑ i with dst i = l, ‖inner ℂ (b i) v‖^2 := by
  rw [slice,spectral_sq,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

def block (U : Op N) : Op N :=
  (b.toBasis.constr ℂ (fun i => slice b dst (src i) (U (b i)))).toContinuousLinearMap

theorem block_column (U : Op N) (i : ι) :
    block b src dst U (b i) = slice b dst (src i) (U (b i)) :=
  Module.Basis.constr_basis b.toBasis ℂ (fun i => slice b dst (src i) (U (b i))) i

theorem block_entry (U : Op N) (i j : ι) :
    inner ℂ (b j) (block b src dst U (b i)) =
      if dst j = src i then inner ℂ (b j) (U (b i)) else 0 := by
  rw [block_column,slice,spectral_coeff]
  split <;> simp

theorem block_row (U : Op N) (v : Space N) (p a : ι → ℝ) (w : ℤ → ℝ)
    (hw : ∀ l, 0 ≤ w l) (hin : ∀ i, p i ≤ w (src i)) (hout : ∀ i, w (dst i) ≤ a i) :
    (∑ i, p i * ‖inner ℂ v (block b src dst U (b i))‖^2) ≤
      ‖U‖^2 * ∑ j, a j * ‖inner ℂ (b j) v‖^2 := by
  let S := Finset.univ.image src ∪ Finset.univ.image dst
  have hs : ∀ i ∈ Finset.univ, src i ∈ S :=
    fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem src hi)
  have hd : ∀ i ∈ Finset.univ, dst i ∈ S :=
    fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem dst hi)
  rw [←Finset.sum_fiberwise_of_maps_to hs,←Finset.sum_fiberwise_of_maps_to hd,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  let y := slice b dst l v
  calc
    _ ≤ ∑ i with src i = l, w l * ‖inner ℂ (star U y) (b i)‖^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hh := (Finset.mem_filter.mp hi).2
      rw [block_column,hh,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left,slice,spectral_move]
      exact mul_le_mul_of_nonneg_right (hh ▸ hin i) (sq_nonneg _)
    _ ≤ ∑ i, w l * ‖inner ℂ (star U y) (b i)‖^2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (hw l) (sq_nonneg _)
    _ ≤ w l * (‖U‖^2 * ‖y‖^2) := by
      rw [←Finset.mul_sum,b.sum_sq_norm_inner_left,←mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hw l)
      rw [←norm_star U]
      exact (star U).le_opNorm y
    _ ≤ _ := by
      rw [mul_left_comm,show ‖y‖^2 = _ from slice_sq b dst l v,Finset.mul_sum (a:=w l)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (sq_nonneg _)
      have hh := (Finset.mem_filter.mp hi).2
      exact mul_le_mul_of_nonneg_right (hh ▸ hout i) (sq_nonneg _)

theorem block_norm (U : Op N) : ‖block b src dst U‖ ≤ ‖U‖ := by
  rw [←norm_star]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := block_row b src dst U v (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => le_rfl)
  rw [mul_pow,←b.sum_sq_norm_inner_left (star (block b src dst U) v)]
  simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    one_mul,b.sum_sq_norm_inner_right] using! h

variable {b} [Nonempty ι]

theorem block_product (he : ∀ i, H (b i) = (E i:ℂ) • b i) (w : ℤ → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hw : ∀ l, 0 ≤ w l)
    (hin : ∀ i, law E β i ≤ w (src i)) (hout : ∀ i, w (dst i) ≤ q^2*law E β i) :
    thermal H (A * block b src dst U) β ≤ q * ‖U‖ * thermal H A β := by
  apply (sq_le_sq₀ thermal_nonneg (mul_nonneg (by positivity) thermal_nonneg)).mp
  rw [mul_pow,mul_pow,thermal_basis he,thermal_basis he]
  simp only [←b.sum_sq_norm_inner_right (A _),mul_apply_eq_comp,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i j =>
    q^2*‖U‖^2*(law E β i * ‖inner ℂ (b j) (A (b i))‖^2))]
  refine Finset.sum_le_sum fun j _ => ?_
  have hr := block_row b src dst U (star A (b j)) (law E β) (fun i => q^2*law E β i) w hw hin hout
  simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    norm_inner_symm (𝕜:=ℂ) _ (ContinuousLinearMap.adjoint A (b j)),Finset.mul_sum] at hr
  refine hr.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  ring

end Squeezing.Velocity
