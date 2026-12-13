module

public import Squeezing.WaveQuantumHPRaw

@[expose] public section

/-!
# Equivalence of the spin matrices and the square-root ladder formulas
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

theorem root_amplitude (hm : 0 < M) (n : ℕ) :
    Real.sqrt (1-((n:ℤ):ℝ)/(2*size M))*Real.sqrt (n+1) =
      (Real.sqrt M)⁻¹*amplitude M n := by
  have hp : 0 < (M:ℝ) := by positivity
  rw [size,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Int.cast_natCast]
  by_cases h : n ≤ M
  · have h' : (n:ℝ) ≤ M := by exact_mod_cast h
    have hr : 0 ≤ 1-(n:ℝ)/M := sub_nonneg.mpr ((div_le_one hp).mpr h')
    rw [←sq_eq_sq₀ (by positivity) (by unfold amplitude; positivity),mul_pow,mul_pow,
      Real.sq_sqrt hr,Real.sq_sqrt (by positivity),inv_pow,Real.sq_sqrt hp.le,
      amplitude_sq,Nat.cast_sub h]
    field_simp
  have h' : (M:ℝ) ≤ n := by exact_mod_cast le_of_not_ge h
  rw [amplitude_outside (le_of_not_ge h),Real.sqrt_eq_zero_of_nonpos
    (sub_nonpos.mpr ((one_le_div hp).mpr h')),zero_mul,mul_zero]

theorem root_reverse (hm : 0 < M) (n : ℕ) :
    Real.sqrt n*Real.sqrt (1-(((n-1:ℕ):ℤ):ℝ)/(2*size M)) =
      (Real.sqrt M)⁻¹*reverse M n := by
  cases n
  · simp [reverse_zero]
  next n =>
    rw [reverse_succ,Nat.add_sub_cancel,Nat.cast_succ,mul_comm,root_amplitude hm]

theorem lower_formula (hm : 0 < M) (i : ι) :
    onSite i (spin (size M) false) = (Real.sqrt M:ℂ)⁻¹ • plus M i := by
  apply LinearMap.ext
  intro v
  funext m
  rw [spin,root,map_mul,mult_site,onSite_down,mul_apply_eq_comp,mult_apply,annihilate_apply,
    LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,plus_apply,←mul_assoc,
    ←Complex.ofReal_mul,root_amplitude hm,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]

theorem raise_formula (hm : 0 < M) (i : ι) :
    onSite i (spin (size M) true) = (Real.sqrt M:ℂ)⁻¹ • minus M i := by
  apply LinearMap.ext
  intro v
  funext m
  rw [spin,root,map_mul,mult_site,mul_apply_eq_comp,show onSite i up = create i from rfl,
    create_apply,mult_apply,lower_at,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,minus_apply,
    ←mul_assoc,←Complex.ofReal_mul,root_reverse hm,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]

theorem normalization (hm : 0 < M) :
    (Real.sqrt 2:ℂ)⁻¹*(Real.sqrt M:ℂ)⁻¹ = (Real.sqrt (size M):ℂ)*(M:ℂ)⁻¹ := by
  have hp : 0 < (M:ℝ) := by positivity
  have he : (Real.sqrt 2)⁻¹*(Real.sqrt M)⁻¹ = Real.sqrt (size M)*(M:ℝ)⁻¹ := by
    rw [size,Real.sqrt_div hp.le]
    have hs := Real.sqrt_pos.mpr hp
    have hq := Real.sq_sqrt hp.le
    field_simp
    nlinarith
  simpa only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast] using
    congrArg Complex.ofReal he

def axis (a : Bool) := if a then Axis.z else Axis.y

theorem actual_formula (hm : 0 < M) (i : ι) (a : Bool) :
    actual M i a = (Real.sqrt (size M):ℂ) • matrix M i (axis a) := by
  rw [actual,physical,quadrature,map_add,map_smul,map_smul,lower_formula hm,raise_formula hm,
    smul_smul,smul_smul,matrix,normalized,smul_smul]
  cases a
  · simp only [phase,Bool.false_eq_true,↓reduceIte,one_div,Complex.star_def,map_inv₀,
      Complex.conj_ofReal,normalization hm,axis,cartesian,smul_add]
  simp only [phase,↓reduceIte,div_eq_mul_inv,Complex.star_def,map_mul,map_inv₀,
    map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,axis,cartesian]
  rw [mul_assoc (-I),mul_assoc I,normalization hm,smul_smul,smul_sub]
  module

end HP
end Spin
end Squeezing.WaveQuantum
