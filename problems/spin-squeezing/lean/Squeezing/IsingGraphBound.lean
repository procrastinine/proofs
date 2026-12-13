module

public import Squeezing.IsingCoordination
public import Squeezing.IsingLimit

@[expose] public section

/-!
# Simultaneous limits from reach and coordination
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)
open GuardHilbert Protection Conjecture
open Complex (I)

theorem degree_bound (hn : 0 < N) (hw : squeezeWitness (schrodinger d.H t (plusX N)) q) :
    1 ≤ (2+d.degree)*q := by
  rw [d.quench] at hw
  obtain ⟨hq,a,u,v,h,b⟩ := (d.scale t).readout hn hw
  have he := b.determinant
  rw [one_pow,one_mul,Real.sq_sqrt hq] at he
  have h₀ := (sq_nonneg h).trans b.strength
  have hl := mul_le_of_le_one_right ((d.scale t).shift a).degree_nn
    (sub_le_self (1:ℝ) h₀)
  exact he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (hl.trans (d.degree_scale_le t))) hq)

theorem tradeoff (hn : 0 < N)
    (hw : squeezeWitness (schrodinger d.H t (plusX N)) q) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, 1 ≤ (2+d.degree*(1-z))*q ∧
      1 ≤ 3*Real.sqrt q+6*q+Real.sqrt N*(5*q+4*Real.sqrt q^3) +
        2*Real.sqrt 2/3*(N*z)*Real.sqrt q^3 := by
  rw [d.quench] at hw
  obtain ⟨hq,a,u,v,h,b⟩ := (d.scale t).readout hn hw
  let e := (d.scale t).shift a
  have hz := e.strength_le
  refine ⟨e.strength,⟨(sq_nonneg h).trans b.strength,hz⟩,?_,?_⟩
  · have he := b.determinant
    rw [one_pow,one_mul,Real.sq_sqrt hq] at he
    exact he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (d.degree_scale_le t) (sub_nonneg.mpr hz))) hq)
  have he := b.total
  simp only [one_pow,one_mul,Real.sq_sqrt hq] at he
  rw [strength,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  exact he

end Angles

end Squeezing.Ising
