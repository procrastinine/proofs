module

public import Squeezing.WardAbsolute

@[expose] public section

/-!
# A Hilbert–Schmidt commutator inequality for the absolute value

Let A = VS be a polar decomposition. In a basis diagonalizing S, each
matrix entry of [S,T] is a convex combination of the corresponding
entries of V* [A,T] and [A*,T] V, except when both eigenvalues vanish.
The entry is zero in that case. Summing removes the polar contraction
and gives a dimension-free bound.
-/

noncomputable section
namespace Squeezing.Ward
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Velocity
open scoped InnerProductSpace

variable {N : ℕ} {A B C S T : Op N}

private theorem blend {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {x y z : ℂ}
    (he : (p:ℂ)*x + (q:ℂ)*x = (p:ℂ)*y + (q:ℂ)*z)
    (hz : p = 0 → q = 0 → x = 0) :
    ‖x‖^2 ≤ ‖y‖^2 + ‖z‖^2 := by
  rcases eq_or_lt_of_le (add_nonneg hp hq) with h|h
  · rw [hz (by linarith) (by linarith),norm_zero,zero_pow (by decide : 2≠0)]
    positivity
  have hm : ‖x‖ ≤ max ‖y‖ ‖z‖ := by
    apply (mul_le_mul_iff_right₀ h).mp
    rw [←add_mul,←Complex.ofReal_add] at he
    have hh := norm_add_le ((p:ℂ)*y) ((q:ℂ)*z)
    rw [←he,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hp,abs_of_nonneg hq,abs_of_pos h] at hh
    rw [add_mul p q (max _ _)]
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hq))
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
  rcases le_total ‖y‖ ‖z‖ with h'|h'
  · rw [max_eq_right h']
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h']
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem hs_sylvester (h : 0 ≤ S)
    (he : S*comm S T + comm S T*S = S*B+C*S) :
    hs (comm S T)^2 ≤ hs B^2 + hs C^2 := by
  obtain ⟨b,p,hs,hp⟩ := positive_basis h
  have hx := (ContinuousLinearMap.nonneg_iff_isPositive.mp h).isSymmetric
  rw [hs_entries b,hs_entries b,hs_entries b,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hl (U : Op N) : inner ℂ (b j) ((S*U) (b i)) =
      (p j:ℂ)*inner ℂ (b j) (U (b i)) := by
    have hh : inner ℂ (S (b j)) (U (b i)) = inner ℂ (b j) (S (U (b i))) := hx _ _
    rw [mul_apply_eq_comp,←hh,hs,inner_smul_left,Complex.conj_ofReal]
  have hr (U : Op N) : inner ℂ (b j) ((U*S) (b i)) =
      (p i:ℂ)*inner ℂ (b j) (U (b i)) := by
    rw [mul_apply_eq_comp,hs,map_smul,inner_smul_right]
  have hh := congrArg (fun U : Op N => inner ℂ (b j) (U (b i))) he
  simp only [add_apply,inner_add_right,hl,hr] at hh
  refine blend (hp j) (hp i) hh ?_
  intro hj hi
  change inner ℂ (b j) ((S*T-T*S) (b i)) = 0
  rw [sub_apply,inner_sub_right,hl,hr,hj,hi]
  simp

namespace Absolute

theorem commutator (h : Absolute A S) (T : Op N) :
    hs (comm S T)^2 ≤ hs (comm A T)^2 + hs (comm (star A) T)^2 := by
  obtain ⟨V,hv,ha⟩ := h.polar
  have he : S*comm S T + comm S T*S =
      S*(star V*comm A T) + (comm (star A) T*V)*S := by
    have hs : S*star V = star A := by rw [←ha,star_mul,h.star_eq]
    rw [←mul_assoc S (star V),hs,mul_assoc _ V S,ha]
    change S*(S*T-T*S)+(S*T-T*S)*S =
      star A*(A*T-T*A)+(star A*T-T*star A)*A
    rw [mul_sub,sub_mul,mul_sub,sub_mul,←mul_assoc S S,h.square]
    simp only [mul_assoc,show ∀ X : Op N, X*(S*S) = X*(star A*A) by intro X; rw [h.square]]
    abel
  have hvs : ‖star V‖ ≤ 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]
    exact hv
  refine (hs_sylvester h.positive he).trans (add_le_add
    (pow_le_pow_left₀ hs_nonneg (hs_mul_left.trans ?_) 2)
    (pow_le_pow_left₀ hs_nonneg (hs_mul_right.trans ?_) 2))
  · exact mul_le_of_le_one_left hs_nonneg hvs
  exact mul_le_of_le_one_left hs_nonneg hv

theorem commute (h : Absolute A S) (hc : Commute T (star A*A)) : Commute T S := by
  obtain ⟨b,p,he,hp⟩ := positive_basis h.positive
  have hx : S*comm S T + comm S T*S = S*0+0*S := by
    change S*(S*T-T*S)+(S*T-T*S)*S = S*0+0*S
    rw [mul_sub,sub_mul,←mul_assoc S S,h.square,mul_assoc S T,mul_assoc T S,
      h.square,hc.eq,mul_zero,zero_mul]
    abel
  have hh := hs_sylvester h.positive hx
  rw [hs_entries b,hs_basis b] at hh
  have hz : comm S T = 0 := by
    apply Velocity.on_basis b
    intro i
    have hi : ‖comm S T (b i)‖^2 ≤ 0 := by
      rw [←b.sum_sq_norm_inner_right]
      refine (Finset.single_le_sum (f:=fun k => ∑ j,
        ‖inner ℂ (b j) (comm S T (b k))‖^2)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans ?_
      simpa using! hh
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (comm S T (b i))])
  exact (sub_eq_zero.mp (show S*T-T*S=0 from hz)).symm

end Absolute
end Squeezing.Ward
