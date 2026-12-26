import Kpz.YangianBoundary.CrossSpectrum

/-!
# The Gibbs state on a commutator

In a Gibbs state the expectation of a product changes when the two factors are interchanged. For
factors `A*` and `B` the change is at most the inverse temperature times the norm of the commutator
of `A` with the Hamiltonian and the norm of `B`. This is the finite-dimensional form of detailed
balance that survives the limit of an infinite chain.
-/

noncomputable section

open Matrix Finset
open scoped ComplexConjugate

namespace Kpz.ThermalState

lemma exp_difference (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ |x-y| *(Real.exp x + Real.exp y) := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x,add_comm]
    exact this y x (le_of_not_ge h)
  have h₁ : 0 ≤ x-y := sub_nonneg.mpr h
  have h₂ : 1 - (x-y) ≤ Real.exp (y-x) := by linarith [Real.add_one_le_exp (y-x)]
  have h₃ : Real.exp y = Real.exp x*Real.exp (y-x) := by rw [← Real.exp_add]; congr 1; ring
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg h₁]
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos x).le
  have h₅ := mul_nonneg h₁ (Real.exp_pos y).le
  rw [← h₃] at h₄
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

namespace EnergyBasis
variable (V : EnergyBasis H) (A B : Matrix ι ι ℂ)

/-- The entries of an observable in the energy basis. -/
def entry : Matrix ι ι ℂ := V.Uᴴ*A*V.U

lemma entry_mul : V.entry (A*B) = V.entry A*V.entry B := by
  unfold entry
  calc _ = V.Uᴴ*A*1*B*V.U := by simp only [mul_one,mul_assoc]
    _ = V.Uᴴ*A*(V.U*V.Uᴴ)*B*V.U := by rw [V.right]
    _ = _ := by simp only [mul_assoc]

lemma entry_star : V.entry Aᴴ = (V.entry A)ᴴ := by
  unfold entry
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]

lemma entry_energy (i j : ι) : V.entry (H*A-A*H) i j = ((V.r i-V.r j:ℝ):ℂ)*V.entry A i j := by
  have h : V.entry H = diagonal (fun i => (V.r i:ℂ)) := by
    refine (congrArg (fun X => V.Uᴴ*X*V.U) V.repr).trans ?_
    calc _ = V.Uᴴ*V.U*diagonal (fun i => (V.r i:ℂ))*(V.Uᴴ*V.U) := by simp only [mul_assoc]
      _ = _ := by rw [V.left,one_mul,mul_one]
  have h₁ : V.entry (H*A-A*H) = V.entry H*V.entry A - V.entry A*V.entry H := by
    rw [← entry_mul,← entry_mul]
    unfold entry
    rw [mul_sub,sub_mul]
  rw [h₁,h,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  push_cast; ring

lemma trace_weight : trace (weight H 1*A) = ∑ i, (Real.exp (-V.r i):ℂ)*V.entry A i i := by
  rw [V.diagonal_weight]
  calc _ = trace (diagonal (fun i => (Real.exp (-V.r i):ℂ))*(V.Uᴴ*A*V.U)) := by
        rw [mul_assoc,mul_assoc,trace_mul_comm]; simp only [mul_assoc]
    _ = _ := by
      rw [trace]
      exact sum_congr rfl fun i _ => by rw [diag_apply,diagonal_mul]; rfl

/-- The sum of the squares of an observable and of its adjoint, in the energy basis. -/
lemma trace_square : (trace (weight H 1*(Aᴴ*A)) + trace (weight H 1*(A*Aᴴ))).re =
    ∑ i, ∑ j, (Real.exp (-V.r i)+Real.exp (-V.r j))*‖V.entry A i j‖^2 := by
  have h₁ : trace (weight H 1*(Aᴴ*A)) = ∑ i, ∑ j, ((Real.exp (-V.r j)*‖V.entry A i j‖^2:ℝ):ℂ) := by
    rw [V.trace_weight,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [entry_mul,entry_star,Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply,Complex.star_def,Complex.conj_mul']
    push_cast; ring
  have h₂ : trace (weight H 1*(A*Aᴴ)) = ∑ i, ∑ j, ((Real.exp (-V.r i)*‖V.entry A i j‖^2:ℝ):ℂ) := by
    rw [V.trace_weight]
    refine sum_congr rfl fun i _ => ?_
    rw [entry_mul,entry_star,Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj']
    push_cast; ring
  rw [h₁,h₂,← sum_add_distrib]
  simp only [← sum_add_distrib,← Complex.ofReal_add,← Complex.ofReal_sum,Complex.ofReal_re]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma trace_commutator : trace (weight H 1*(Aᴴ*B-B*Aᴴ)) =
    ∑ i, ∑ j, ((Real.exp (-V.r j)-Real.exp (-V.r i):ℝ):ℂ)*(conj (V.entry A i j)*V.entry B i j) := by
  rw [mul_sub,trace_sub,V.trace_weight,V.trace_weight,sum_congr rfl (fun i _ => by
    rw [entry_mul,entry_star,Matrix.mul_apply,mul_sum]),sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [entry_mul,entry_star,Matrix.mul_apply,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def]
  push_cast; ring

end EnergyBasis

/-- The bound at the inverse temperature one, before normalization. -/
private lemma trace_bound (hH : Hᴴ = H) (A B : Matrix ι ι ℂ) :
    ‖trace (weight H 1*(Aᴴ*B-B*Aᴴ))‖^2 ≤
      (trace (weight H 1*((H*A-A*H)ᴴ*(H*A-A*H))) + trace (weight H 1*((H*A-A*H)*(H*A-A*H)ᴴ))).re*
        (trace (weight H 1*(Bᴴ*B)) + trace (weight H 1*(B*Bᴴ))).re := by
  obtain ⟨V⟩ := EnergyBasis.exists_basis hH
  rw [V.trace_square,V.trace_square,V.trace_commutator]
  obtain ⟨w,hw⟩ : ∃ w : ι × ι → ℝ, w = fun x => Real.exp (-V.r x.1)+Real.exp (-V.r x.2) := ⟨_,rfl⟩
  have hw₀ (x : ι × ι) : 0 ≤ w x := by rw [hw]; positivity
  have h₁ : ‖∑ i, ∑ j, ((Real.exp (-V.r j)-Real.exp (-V.r i):ℝ):ℂ)*
      (conj (V.entry A i j)*V.entry B i j)‖ ≤
      ∑ x : ι × ι, (Real.sqrt (w x)*‖V.entry (H*A-A*H) x.1 x.2‖)*
        (Real.sqrt (w x)*‖V.entry B x.1 x.2‖) := by
    rw [← Fintype.sum_prod_type']
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,V.entry_energy,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    have h₂ := exp_difference (-V.r x.2) (-V.r x.1)
    rw [show -V.r x.2 - -V.r x.1 = V.r x.1-V.r x.2 by ring,add_comm (Real.exp _)] at h₂
    calc _ ≤ |V.r x.1-V.r x.2| *w x*(‖V.entry A x.1 x.2‖*‖V.entry B x.1 x.2‖) := by
          rw [hw]
          exact mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = |V.r x.1-V.r x.2| *(Real.sqrt (w x)*Real.sqrt (w x))*
          (‖V.entry A x.1 x.2‖*‖V.entry B x.1 x.2‖) := by rw [Real.mul_self_sqrt (hw₀ x)]
      _ = _ := by ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (le_of_eq ?_))
  rw [← Fintype.sum_prod_type' (f := fun i j => (Real.exp (-V.r i)+Real.exp (-V.r j))*
      ‖V.entry (H*A-A*H) i j‖^2),
    ← Fintype.sum_prod_type' (f := fun i j => (Real.exp (-V.r i)+Real.exp (-V.r j))*
      ‖V.entry B i j‖^2)]
  congr 1 <;> refine sum_congr rfl fun x _ => ?_ <;> rw [mul_pow,Real.sq_sqrt (hw₀ x),hw]

/-- **Detailed balance as an inequality.** The expectation of the commutator of `A*` and `B` in a
Gibbs state is controlled by the commutator of `A` with the Hamiltonian. -/
theorem gibbs_commutator [Nonempty ι] (hH : Hᴴ = H) (β : ℝ) (A B : Matrix ι ι ℂ) :
    ‖gibbs H β (Aᴴ*B-B*Aᴴ)‖^2 ≤ β^2*
      ((gibbs H β ((H*A-A*H)ᴴ*(H*A-A*H))).re + (gibbs H β ((H*A-A*H)*(H*A-A*H)ᴴ)).re)*
        ((gibbs H β (Bᴴ*B)).re + (gibbs H β (B*Bᴴ)).re) := by
  have hw : weight H β = weight (β•H) 1 := by
    unfold weight; rw [one_smul,smul_neg]
  have hH' : (β•H)ᴴ = β•H := by rw [conjTranspose_smul,hH,star_trivial]
  have hZ := partition_pos H β hH
  have hZ' : (((partition H β).re:ℝ):ℂ) = partition H β :=
    Complex.ext rfl (partition_im H β hH).symm
  have hre (X : Matrix ι ι ℂ) : (gibbs H β X).re = (trace (weight H β*X)).re/(partition H β).re := by
    rw [gibbs,← hZ',Complex.div_ofReal_re,Complex.ofReal_re]
  have hC : (β•H)*A-A*(β•H) = β•(H*A-A*H) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]
  have h := trace_bound hH' A B
  rw [← hw,hC] at h
  obtain ⟨C,hC'⟩ : ∃ C, C = H*A-A*H := ⟨_,rfl⟩
  rw [← hC'] at h ⊢
  have h₁ (X Y : Matrix ι ι ℂ) : trace (weight H β*((β•X)*(β•Y))) =
      ((β^2:ℝ):ℂ)*trace (weight H β*(X*Y)) := by
    rw [smul_mul_smul_comm,mul_smul_comm,trace_smul,← sq,Complex.real_smul]
  rw [conjTranspose_smul,star_trivial,h₁,h₁,← mul_add,Complex.re_ofReal_mul,Complex.add_re,
    Complex.add_re] at h
  rw [hre,hre,hre,hre,← add_div,← add_div,gibbs,norm_div,← hZ',Complex.norm_real,
    Real.norm_of_nonneg hZ.le,Complex.ofReal_re,div_pow,div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  field_simp

end Kpz.ThermalState
