module

public import Squeezing.LayerApproximation
public import Squeezing.AxialGaussian

@[expose] public section

/-!
# Comparison of the charge normalizations

The axial exponential moment bound compares two Gaussian penalties
with a constant independent of the volume and the exchange strength.
Consequently a pointwise error bounded by a multiple of any such
Gaussian survives normalization with only a fixed multiplicative
factor.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

variable {n : ℕ} {c C u α β κ : ℝ}

def q (i : Index n) := step n * axial i

def exchangeWeight (u : ℝ) (i : Index n) := Real.exp (u*radial i/volume n)

def gaussian (c t : ℝ) := Real.exp (-c*t^2)

def mass (n : ℕ) (u : ℝ) (f : ℝ → ℝ) :=
  ∑ i : Index n, exchangeWeight u i * f (q i)

def factor (c C : ℝ) := Real.sqrt ((c+C)/c) * Real.exp (C/4)

theorem exchange_pos (u : ℝ) (i : Index n) : 0 < exchangeWeight u i := Real.exp_pos _

theorem mass_pos (n : ℕ) (u : ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 < f t) :
    0 < mass n u f :=
  Finset.sum_pos (fun i _ => mul_pos (exchange_pos u i) (hf _)) Finset.univ_nonempty

theorem mass_mono (n : ℕ) (u : ℝ) {f g : ℝ → ℝ} (h : ∀ t, f t ≤ g t) :
    mass n u f ≤ mass n u g := Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (h _) (exchange_pos _ _).le

theorem mass_scalar (n : ℕ) (u a : ℝ) (f : ℝ → ℝ) :
    mass n u (fun x => a*f x) = a*mass n u f := by
  rw [mass,mass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem factor_pos (hc : 0 < c) (hC : 0 < C) : 0 < factor c C := by
  unfold factor
  positivity

theorem gaussian_pos (c t : ℝ) : 0 < gaussian c t := Real.exp_pos _

theorem gaussian_anti (h : c ≤ C) (t : ℝ) : gaussian C t ≤ gaussian c t := by
  rw [gaussian,gaussian,Real.exp_le_exp]
  linear_combination t^2*h

theorem mass_partition (n : ℕ) (u c : ℝ) : mass n u (gaussian c) =
    Axial.partition (levels n).m (fun i => u*(levels n).E i/volume n) (c/volume n) := by
  unfold mass Axial.partition
  apply Finset.sum_congr rfl
  intro i _
  rw [gaussian,q,mul_pow,step_sq,exchangeWeight,←Real.exp_add,axial,radial]
  ring_nf

theorem gaussian_comparison (hn : 0 < n) (u : ℝ) (hc : 0 < c) (hC : 0 < C) :
    mass n u (gaussian c) ≤ factor c C * mass n u (gaussian C) := by
  let s := levels n
  let a i := u*s.E i/volume n
  have h := volume_pos hn
  have h' := volume_one hn
  have hi : Axial.Inward s.d.normalize a := by
    intro i j hij
    unfold a
    rw [s.d.conserved i j hij,sub_self,mul_zero]
  have he := hi.monotone_partition s.d.charge_gap
    (Set.mem_Ioi.mpr (div_pos hc h))
    (Set.mem_Ioi.mpr (div_pos (add_pos hc hC) h))
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC.le) h.le)
  have ht : mass n u (gaussian c) ≤ factor c C*mass n u (gaussian (c+C)) := by
    have hp := mass_pos n u (gaussian_pos (c+C))
    have hf := factor_pos hc hC
    apply le_of_sq_le_sq _ (mul_pos hf hp).le
    rw [mass_partition,mass_partition,mul_pow,factor,mul_pow,Real.sq_sqrt (by positivity)]
    change Axial.partition s.m a (c/volume n)^2 ≤
      (c+C)/c*Real.exp (C/4)^2*Axial.partition s.m a ((c+C)/volume n)^2
    have hq : Real.exp ((c+C)/volume n/2) ≤
        Real.exp (c/volume n/2)*Real.exp (C/4)^2 := by
      rw [pow_two,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      field_simp
      nlinarith
    have ht := he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (by positivity)) (sq_nonneg _))
    apply le_of_mul_le_mul_left _
      (show 0 < c/volume n*Real.exp (c/volume n/2) by positivity)
    apply ht.trans_eq
    field_simp
  exact ht.trans (mul_le_mul_of_nonneg_left
    (mass_mono _ _ (gaussian_anti (by linarith))) (factor_pos hc hC).le)

namespace Form

variable (F : Form)

def denominator (n : ℕ) (u κ α : ℝ) := mass n u (F.w n κ α)

def multiplier (t C : ℝ) := factor t (C*F.a) * Real.exp (C*F.d)

def measured (n : ℕ) (u κ α : ℝ) (i : Index n) :=
  exchangeWeight u i * F.w n κ α (q i) / F.denominator n u κ α

theorem denominator_pos (n : ℕ) (u κ α : ℝ) : 0 < F.denominator n u κ α :=
  mass_pos _ _ (F.w_pos n κ α)

theorem measured_pos (n : ℕ) (u κ α : ℝ) (i : Index n) : 0 < F.measured n u κ α i :=
  div_pos (mul_pos (exchange_pos _ _) (F.w_pos _ _ _ _)) (F.denominator_pos _ _ _ _)

theorem sum_measured (n : ℕ) (u κ α : ℝ) : ∑ i, F.measured n u κ α i = 1 := by
  unfold measured
  rw [←Finset.sum_div]
  exact div_self (F.denominator_pos n u κ α).ne'

theorem multiplier_pos (hc : 0 < c) (hC : 0 < C) : 0 < F.multiplier c C :=
  mul_pos (factor_pos hc (mul_pos hC F.ha)) (Real.exp_pos _)

theorem gaussian_mass (hn : 0 < n) (u κ : ℝ) (ha : 0 < α) (hu : α ≤ C)
    (hc : 0 < c) : mass n u (Thermal.gaussian c) ≤
      F.multiplier c C * F.denominator n u κ α := by
  have hC := ha.trans_le hu
  have hg := mass_mono n u (F.w_lower hn κ ha.le hu)
  change mass n u (fun t => Real.exp (-(C*F.d))*Thermal.gaussian (C*F.a) t) ≤
    F.denominator n u κ α at hg
  rw [mass_scalar] at hg
  apply (gaussian_comparison hn u hc (mul_pos hC F.ha)).trans
  rw [multiplier,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (factor_pos hc (mul_pos hC F.ha)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le)
  rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem dominated (hn : 0 < n) (u κ : ℝ) (ha : 0 < α) (hu : α ≤ C)
    (hc : 0 < c) {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ t, |f t| ≤ A*Thermal.gaussian c t) :
    mass n u (fun t => |f t|) ≤ A*F.multiplier c C * F.denominator n u κ α := by
  apply (mass_mono n u hf).trans
  rw [mass_scalar,mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.gaussian_mass hn u κ ha hu hc) hA

theorem remainder_mass (hn : 0 < n) (u : ℝ) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hl : c ≤ α) (hu : α ≤ C) :
    |mass n u (F.remainder n κ α)| ≤ F.costBound κ c C * F.multiplier (F.rate c) C *
      F.denominator n u κ α := by
  apply le_trans _ (F.dominated hn u κ (hc.trans_le hl) hu (F.rate_pos hc)
    (F.costBound_pos hκ hc (hc.trans_le (hl.trans hu))).le (F.remainder_bound hn hκ hc hl hu))
  rw [mass,mass]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul,abs_of_pos (exchange_pos u i)]

end Form
end Squeezing.Layer.Thermal
