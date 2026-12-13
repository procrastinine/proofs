import Gacs.OutputLaw

/-!
# Classical jump processes and drift

Two families of deterministic updates have rates one and `a` respectively.
The exponential gives a probability law, and drift inequalities for
point masses give bounds on its expectations.
-/

open Finset Set

noncomputable section

namespace Gacs.Readout

variable {X Y I R : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype R]

def total : Vec X →ₗ[ℂ] ℂ := ∑ x, LinearMap.proj x

omit [DecidableEq X] in
theorem total_eq (v : Vec X) : total v = ∑ x, v x := by simp [total, LinearMap.sum_apply]

@[simp] theorem total_atom (x : X) : total (atom x) = 1 := by
  simp [total_eq,atom,Pi.single_apply]

def mean (f : X → ℝ) : Vec X →ₗ[ℝ] ℝ :=
  ∑ x, f x • Complex.reLm.comp (LinearMap.proj x)

omit [DecidableEq X] in
theorem mean_eq (f : X → ℝ) (v : Vec X) : mean f v = ∑ x, f x * (v x).re := by
  simp [mean,LinearMap.sum_apply]

@[simp] theorem mean_atom (f : X → ℝ) (x : X) : mean f (atom x) = f x := by
  simp [mean_eq,atom,Pi.single_apply,apply_ite Complex.re]

omit [DecidableEq X] in
theorem Law.mean_norm {v : Vec X} (hv : Law v) (f : X → ℝ) :
    Gacs.Readout.mean f v = ∑ x, f x * ‖v x‖ := by
  simp_rw [mean_eq,hv.norm_eq]

theorem Law.average {v : Vec X} (hv : Law v) {f : X → ℝ} {b c : ℝ}
    (g : Vec X →ₗ[ℝ] ℝ) (h : ∀ x, g (atom x) ≤ b + c * f x) :
    g v ≤ b + c * mean f v := by
  conv => lhs; rw [← atom_decomp v,map_sum]
  rw [mean_eq]
  calc
    _ ≤ ∑ x, (b+c*f x) * (v x).re := by
      apply sum_le_sum
      intro x _
      have he : v x • atom x = (v x).re • atom x := by
        conv => lhs; rw [hv.entry x]
        exact Complex.coe_smul _ _
      rw [he,map_smul,smul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h x) (hv.nonneg x)
    _ = _ := by
      simp only [add_mul,sum_add_distrib,← mul_sum,mul_assoc,← Complex.re_sum,hv.total,
        Complex.one_re,mul_one]

theorem Law.average_mass [Fintype Y] {v : Vec X} (hv : Law v) {f : X → ℝ}
    {b c : ℝ} (D : Vec X →ₗ[ℂ] Vec Y) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (h : ∀ x, mass w (D (atom x)) ≤ b + c * f x) :
    mass w (D v) ≤ b + c * mean f v := by
  conv => lhs; rw [← atom_decomp v,map_sum]
  apply (mass_sum hw ..).trans
  rw [hv.mean_norm f]
  calc
    _ ≤ ∑ x, (b+c*f x) * ‖v x‖ := by
      apply sum_le_sum
      intro x _
      rw [map_smul,mass_scale,mul_comm]
      exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
    _ = _ := by simp only [add_mul,sum_add_distrib,← mul_sum,mul_assoc,hv.sum_norm,mul_one]

def jumps (F : I → X → X) : Op X := columns fun x => (∑ i, atom (F i x)) - (∑ _ : I, atom x)

theorem jumps_atom (F : I → X → X) (x : X) :
    jumps F (atom x) = ∑ i, (atom (F i x) - atom x) := by
  simp only [jumps,columns_atom,sum_sub_distrib]

theorem jumps_eq (F : I → X → X) (x : X) :
    jumps F (atom x) = (∑ i, atom (F i x)) - (Fintype.card I : ℝ) • atom x := by
  rw [jumps_atom,sum_sub_distrib,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

@[simp] theorem total_jumps (F : I → X → X) (x : X) :
    total (jumps F (atom x)) = 0 := by
  simp only [jumps_atom,map_sum,map_sub,total_atom,sub_self,sum_const_zero]

namespace Model

variable (m : Model X I R) {a : ℝ}

def classical (a : ℝ) : Op X := jumps m.write + a • jumps m.flip

theorem classical_atom (a : ℝ) (x : X) : m.classical a (atom x) =
    (∑ j, (atom (m.write j x) - atom x)) +
    a • ∑ i, (atom (m.flip i x) - atom x) := by
  simp only [classical,jumps_atom,LinearMap.add_apply,LinearMap.smul_apply]

theorem classical_positive (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) (x : X)
    (f : Vec X →ₗ[ℝ] ℝ) (hf : Test atom f) :
    0 ≤ f (evolution (m.classical a) (atom x) t) := by
  apply positive_evolution _ 0 atom _ ht f hf x
  intro d _
  refine ⟨(Fintype.card R:ℝ) + a * Fintype.card I,?_⟩
  intro g hg y
  have he : m.classical a (atom y) +
      ((Fintype.card R:ℝ) + a * Fintype.card I) • atom y =
      (∑ j, atom (m.write j y)) + a • ∑ i, atom (m.flip i y) := by
    rw [classical, LinearMap.add_apply,LinearMap.smul_apply,jumps_eq,jumps_eq,add_smul,
      smul_sub,mul_smul]
    abel
  simp only [add_apply,smul_apply,realMap_apply,LinearMap.zero_apply,one_apply_eq_self,smul_zero,
    add_zero,he,map_add,map_smul,smul_eq_mul,map_sum]
  exact add_nonneg (sum_nonneg fun _ _ => hg _) (mul_nonneg ha (sum_nonneg fun _ _ => hg _))

theorem classical_law (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Law (evolution (m.classical a) (atom x) t) := by
  have he (y) := pointwise_of_test atom _ y (m.classical_positive ha ht x) (by
    intro b
    by_cases h : y = b <;> simp [atom,h])
  refine ⟨fun y => (he y).1, fun y => (he y).2, ?_⟩
  rw [← total_eq, constant_mean, total_atom]
  intro i
  simp [classical,LinearMap.map_smul_of_tower]

theorem drift_eq (a : ℝ) (f : X → ℝ) (x : X) : mean f (m.classical a (atom x)) =
    (∑ j, (f (m.write j x) - f x)) + a * ∑ i, (f (m.flip i x) - f x) := by
  simp only [classical_atom,map_sum,map_add,map_sub,mean_atom,map_smul,smul_eq_mul]

end Model

theorem drift_bound (L : Op X) (f : X → ℝ) (x : X) {a b T : ℝ} (ht : 0 ≤ T)
    (h : ∀ t ∈ Ico 0 T, mean f (L (evolution L (atom x) t)) ≤ a+b*t) :
    mean f (evolution L (atom x) T) ≤ f x + a*T + b*T^2/2 := by
  let g := fun t => mean f (evolution L (atom x) t)
  let d := fun t => mean f (L (evolution L (atom x) t))
  have hd (t : ℝ) : HasDerivAt g (d t) t := by
    have he := (hasDerivAt_const t (mean f).toContinuousLinearMap).clm_apply
      (evolves L (atom x) t)
    rw [zero_apply,zero_add] at he
    exact he
  let B := fun t : ℝ => f x + a*t + b*t^2/2
  have hb (t : ℝ) : HasDerivAt B (a+b*t) t := by
    unfold B
    have he := (((hasDerivAt_id' t).const_mul a).const_add (f x)).add
      ((((hasDerivAt_id' t).pow 2).const_mul b).div_const 2)
    convert he using 1
    norm_num
    ring
  exact image_le_of_deriv_right_le_deriv_boundary
    (f := g) (B := B) (B' := fun t => a+b*t)
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) (by simp [g,B]) (by unfold B; fun_prop)
    (fun t _ => (hb t).hasDerivWithinAt) h (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩)

end Gacs.Readout
