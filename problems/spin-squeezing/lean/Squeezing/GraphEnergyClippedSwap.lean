module

public import Squeezing.GraphEnergyClippedField

@[expose] public section

/-!
# Oddness under interchanging the bond endpoints

The bias is exactly the correction needed to make the test odd.
The field and the test are evaluated on individual spin configurations.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]


section
variable [DecidableEq Γ]

omit [Fintype Γ] in
def switched (e : Γ) (z : Γ → ℝ) (i j : Γ) := z (Equiv.swap i (i+e) j)

omit [Fintype Γ] in
theorem switched_diff (e : Γ) (z : Γ → ℝ) (i : Γ) :
    diff e (switched e z i) i = -diff e z i := by simp [diff,switched]

theorem switched_transform (e : Γ) (z : Γ → ℝ) (i : Γ) (k : Mode Γ) :
    transform (switched e z i) k =
      transform z k - k i * (1-k e) * (diff e z i:ℂ) := by
  have he (j : Γ) :
      k j * (switched e z i j:ℂ) = k j * (z j:ℂ) -
        (if i=j then k i * (diff e z i:ℂ) else 0) +
        (if i+e=j then k (i+e) * (diff e z i:ℂ) else 0) := by
    by_cases h : i = j
    · subst j
      by_cases he : e = 0
      · simp [he,switched,diff]
      simp [switched,diff,he]
      ring
    by_cases h' : i+e = j
    · subst j
      simp [switched,diff,h]
      ring
    simp [switched,Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm h'),h,h']
  simp only [transform,he,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,
    ite_true,k.map_add_eq_mul]
  ring

theorem switched_field (e : Γ) (h : Mode Γ → ℝ) (z : Γ → ℝ) (i : Γ) :
    field e h (switched e z i) i = field e h z i - 2 * bias e h * diff e z i := by
  have he (k : Mode Γ) :
      conj (k i) * ((h k:ℂ)*transform (diff e (switched e z i)) k) =
        conj (k i) * ((h k:ℂ)*transform (diff e z) k) -
          2 * (↑(step e k * h k):ℂ) * (diff e z i:ℂ) := by
    have hu : k i * conj (k i) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,k.norm_apply]
      simp
    have hv : (1-k e)*(1-conj (k e)) = 2*(step e k:ℂ) := by
      rw [←show conj (1-k e) = 1-conj (k e) by simp,
        Complex.mul_conj,Complex.normSq_eq_norm_sq,step_sq]
      push_cast
      rfl
    rw [diff_transform,diff_transform,switched_transform,Complex.ofReal_mul]
    rw [mul_sub,mul_sub,mul_sub]
    congr 1
    calc
      _ = (h k:ℂ)*(diff e z i:ℂ) * (k i * conj (k i)) * ((1-k e)*(1-conj (k e))) := by ring
      _ = _ := by rw [hu,hv]; ring
  simp only [field,synthesize,he,sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,
    ←Complex.ofReal_sum,sub_div,Complex.sub_re]
  congr 1
  rw [bias]
  norm_cast
  ring

theorem switched_test (e : Γ) (h : Mode Γ → ℝ) (z : Γ → ℝ) (i : Γ) :
    test e h (switched e z i) i = -test e h z i := by
  rw [test,test,switched_diff,switched_field]
  ring

end


end Squeezing.GraphEnergy.Clipped
