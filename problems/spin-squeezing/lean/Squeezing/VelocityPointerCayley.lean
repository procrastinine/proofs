module

public import Squeezing.VelocityPointerProbe

@[expose] public section

/-!
# A pointer for a Hermitian contraction

A Cayley transform encodes a real observable into a unitary phase.
Decoding to the closest point of the transformed spectrum loses at most
a constant factor, including at either end of the spectrum.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

def denom (x : ℝ) : ℂ := 1 - Complex.I * x

def turn (x : ℝ) : ℂ := 2 * (denom x)⁻¹ - 1

theorem denom_sq (x : ℝ) : ‖denom x‖^2 = 1 + x^2 := by
  rw [denom,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

theorem denom_le {x : ℝ} (h : |x| ≤ 1) : ‖denom x‖ ≤ 2 := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hx
  nlinarith [denom_sq x]

theorem denom_ge (x : ℝ) : 1 ≤ ‖denom x‖ := by
  nlinarith [denom_sq x,norm_nonneg (denom x),sq_nonneg x]

theorem denom_ne (x : ℝ) : denom x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (denom_ge x))

theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  have h : turn x = denom (-x) / denom x := by
    rw [turn,eq_div_iff (denom_ne x),sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ (denom_ne x)]
    unfold denom
    rw [Complex.ofReal_neg]
    ring
  rw [h,norm_div]
  have he : ‖denom (-x)‖ = ‖denom x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [denom_sq,denom_sq,neg_sq])
  rw [he,div_self (norm_ne_zero_iff.mpr (denom_ne _))]

theorem inverse_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x-y| ≤ 2*‖turn x - turn y‖ := by
  have he : (turn x-turn y) * denom x * denom y = 2 * Complex.I * ↑(x-y) := by
    calc
      _ = 2 * (denom y - denom x) := by
        unfold turn
        field_simp [denom_ne]
        ring
      _ = _ := by rw [Complex.ofReal_sub]; unfold denom; ring
  have ht := congrArg norm he
  simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one,
    Complex.norm_ofNat] at ht
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul (denom_le hx) (denom_le hy) (norm_nonneg _) (by norm_num))
    (norm_nonneg (turn x-turn y))
  linarith only [ht,hb]

variable {N : ℕ} {B M : Op N} {ι : Type*} [Fintype ι]
  {b : OrthonormalBasis ι ℂ (Space N)} {f : ι → ℂ}

def cdiag (b : OrthonormalBasis ι ℂ (Space N)) (f : ι → ℂ) : Op N :=
  (b.toBasis.constr ℂ (fun i => f i • b i)).toContinuousLinearMap

theorem cdiag_eval (b : OrthonormalBasis ι ℂ (Space N)) (f : ι → ℂ) (j : ι) :
    cdiag b f (b j) = f j • b j :=
  Module.Basis.constr_basis b.toBasis ℂ (fun i => f i • b i) j

theorem entry_eval (h : ∀ i, M (b i) = f i • b i) (v : Space N) (i : ι) :
    inner ℂ (b i) (M v) = f i * inner ℂ (b i) v := by
  classical
  rw [←b.sum_repr v]
  simp only [map_sum,map_smul,inner_sum,h,inner_smul_right,b.inner_eq_ite]
  simp [mul_ite]
  ring

theorem diagonal_sq (h : ∀ i, M (b i) = f i • b i) (v : Space N) :
    ‖M v‖^2 = ∑ i, ‖f i‖^2 * ‖inner ℂ (b i) v‖^2 := by
  rw [←b.sum_sq_norm_inner_right]
  simp only [entry_eval h,norm_mul,mul_pow]

theorem star_eval (h : ∀ i, M (b i) = f i • b i) (j : ι) :
    star M (b j) = star (f j) • b j := by
  classical
  apply b.repr.injective
  ext i : 1
  simp only [OrthonormalBasis.repr_apply_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,h,inner_smul_left,inner_smul_right,b.inner_eq_ite,
    Complex.star_def]
  split
  next h => subst i; rfl
  next => simp

theorem diagonal_unitary (h : ∀ i, M (b i) = f i • b i) (hu : ∀ i, ‖f i‖ = 1) :
    M ∈ unitary (Op N) := by
  have hp (i : ι) : star (f i) * f i = 1 := by
    rw [Complex.star_def,RCLike.conj_mul,hu]
    simp
  constructor <;> apply on_basis b <;> intro i
  · rw [mul_apply_eq_comp,h,map_smul,star_eval h,smul_smul,mul_comm,hp,one_smul,
      one_apply_eq_self]
  · rw [mul_apply_eq_comp,star_eval h,map_smul,h,smul_smul,hp,one_smul,one_apply_eq_self]

theorem diagonal_norm (h : ∀ i, M (b i) = f i • b i) (hu : ∀ i, ‖f i‖ ≤ 1) :
    ‖M‖ ≤ 1 := by
  apply M.opNorm_le_bound zero_le_one
  intro v
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [diagonal_sq h,←b.sum_sq_norm_inner_right]
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
  exact pow_le_one₀ (norm_nonneg _) (hu i)

theorem decode_exists [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, |d i| ≤ 1) (z : ℂ) :
    ∃ x : ℝ, |x| ≤ 1 ∧ ∀ i, |d i-x| ≤ 4 * ‖turn (d i)-z‖ := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun j => ‖turn (d j)-z‖) Finset.univ_nonempty
  refine ⟨d j,hd j,fun i => (inverse_lip (hd i) (hd j)).trans ?_⟩
  have hn := norm_sub_le (turn (d i)-z) (turn (d j)-z)
  rw [sub_sub_sub_cancel_right] at hn
  linarith only [hn,hj i (Finset.mem_univ _)]

theorem decode_sq {d : ι → ℝ} (hb : ∀ i, B (b i) = (d i:ℂ) • b i)
    (hu : ∀ i, M (b i) = turn (d i) • b i) {x : ℝ} {z : ℂ}
    (hd : ∀ i, |d i-x| ≤ 4*‖turn (d i)-z‖) (v : Space N) :
    ‖B v - (x:ℂ) • v‖^2 ≤ 16 * ‖M v - z • v‖^2 := by
  rw [←b.sum_sq_norm_inner_right,←b.sum_sq_norm_inner_right (M v - z • v),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [inner_sub_right,entry_eval hb,entry_eval hu,inner_smul_right,←sub_mul,norm_mul,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2).trans_eq (by ring)

structure Meter (B : Op N) where
  W : Op N
  U : Op N
  decode : ℂ → ℝ
  left : W * (1 - Complex.I • B) = 1
  right : (1 - Complex.I • B) * W = 1
  turn_eq : U = (2:ℂ) • W - 1
  contraction : ‖W‖ ≤ 1
  unit : U ∈ unitary (Op N)
  range : ∀ z, |decode z| ≤ 1
  precision : ∀ (z : ℂ) (v : Space N),
    ‖B v - (decode z:ℂ) • v‖^2 ≤ 16*‖U v - z • v‖^2

theorem meter_exists (h : B.toLinearMap.IsSymmetric) (hn : ‖B‖ ≤ 1) :
    Nonempty (Meter B) := by
  obtain ⟨b,d,hb⟩ := eigenbasis B h
  have hd (i) : |d i| ≤ 1 := by
    have ht := B.le_opNorm (b i)
    rw [hb,norm_smul,b.norm_eq_one,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at ht
    exact ht.trans hn
  let W := cdiag b (fun i => (denom (d i))⁻¹)
  let U := cdiag b (fun i => turn (d i))
  have hw (i) : W (b i) = (denom (d i))⁻¹ • b i := cdiag_eval _ _ _
  have hu (i) : U (b i) = turn (d i) • b i := cdiag_eval _ _ _
  have hp (i) : (1 - Complex.I • B) (b i) = denom (d i) • b i := by
    rw [sub_apply,one_apply_eq_self,smul_apply,hb,smul_smul,denom,sub_smul,one_smul]
  choose g hg hc using decode_exists hd
  refine ⟨⟨W,U,g,?_,?_,?_,?_,diagonal_unitary hu (fun i => turn_norm _),hg,
    fun z v => decode_sq hb hu (hc z) v⟩⟩
  · apply on_basis b
    intro i
    rw [mul_apply_eq_comp,hp,map_smul,hw,smul_smul,mul_inv_cancel₀ (denom_ne _),
      one_smul,one_apply_eq_self]
  · apply on_basis b
    intro i
    rw [mul_apply_eq_comp,hw,map_smul,hp,smul_smul,inv_mul_cancel₀ (denom_ne _),
      one_smul,one_apply_eq_self]
  · apply on_basis b
    intro i
    rw [hu,sub_apply,smul_apply,hw,smul_smul,turn,sub_smul,one_smul,one_apply_eq_self]
  · apply diagonal_norm hw
    intro i
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (denom_ge _)

def meter (h : B.toLinearMap.IsSymmetric) (hn : ‖B‖ ≤ 1) : Meter B :=
  Classical.choice (meter_exists h hn)

namespace Meter

variable (p : Meter B)

def estimate {n : ℕ} (j : Fin n) := p.decode (star (phase j))

theorem variance (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Fin (3*w), ‖B (probe p.U j v) - (p.estimate j:ℂ) • probe p.U j v‖^2 ≤
      48/(w:ℝ)^2 * ‖v‖^2 := by
  have h := mul_le_mul_of_nonneg_left (probe_variance p.unit w v) (by norm_num : (0:ℝ) ≤ 16)
  rw [Finset.mul_sum] at h
  refine (Finset.sum_le_sum ?_).trans (h.trans_eq (by ring))
  intro j _
  rw [sub_apply,mul_apply_eq_comp,smul_apply]
  exact p.precision _ _

end Meter

end Squeezing.Velocity.Pointer
