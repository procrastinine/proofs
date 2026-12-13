module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The period of a logarithmic pairing

Products of two logarithm ambiguities are multiples of four pi
squared. The additive quotient remembers every other part of the
answer, including the imaginary part. A complex exponential separates
its elements and will also permit passage to limits.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

def period : ℂ := 2 * Real.pi * I

theorem period_ne : period ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem period_sq : period^2 = -4 * (Real.pi : ℂ)^2 := by
  rw [period,mul_pow,I_sq]
  ring

abbrev Cylinder := ℂ ⧸ AddSubgroup.zmultiples (period^2)

def res : ℂ →+ Cylinder := QuotientAddGroup.mk' _

theorem res_eq_zero {z : ℂ} : res z = 0 ↔ ∃ k : ℤ, z = k * period^2 := by
  rw [res, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, eq_comm]

theorem res_eq {z w : ℂ} : res z = res w ↔ ∃ k : ℤ, z-w = k * period^2 := by
  rw [← sub_eq_zero, ← map_sub, res_eq_zero]

theorem res_exp {z w : ℂ} : res z = res w ↔ exp (z/period) = exp (w/period) := by
  rw [res_eq,exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  change _ ↔ z/period = w/period + k * period
  rw [← sub_eq_iff_eq_add', ← sub_div, div_eq_iff period_ne]
  rw [sq,mul_assoc]

theorem res_pair {a b : ℂ} (ha : exp a = 1) (hb : exp b = 1) : res (a*b) = 0 := by
  obtain ⟨m,hm⟩ := exp_eq_one_iff.mp ha
  obtain ⟨n,hn⟩ := exp_eq_one_iff.mp hb
  refine res_eq_zero.mpr ⟨m*n,?_⟩
  rw [hm,hn,Int.cast_mul,period]
  ring

theorem res_change {a b c d : ℂ} (ha : exp a = exp b) (hc : exp c = exp d) :
    res ((a-b)*(c-d)) = 0 :=
  res_pair (by rw [exp_sub,ha,div_self (exp_ne_zero _)])
    (by rw [exp_sub,hc,div_self (exp_ne_zero _)])

theorem res_congr_right {a b c : ℂ} (ha : exp a = 1) (hb : exp b = exp c) :
    res (a*b) = res (a*c) := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  exact res_pair ha (by rw [exp_sub,hb,div_self (exp_ne_zero _)])

theorem res_congr_left {a b c : ℂ} (ha : exp a = exp b) (hc : exp c = 1) :
    res (a*c) = res (b*c) := by
  rw [mul_comm a, mul_comm b]
  exact res_congr_right hc ha

theorem res_surjective : Function.Surjective res := by
  intro a
  exact QuotientAddGroup.induction_on a fun z => ⟨z,rfl⟩

def character (a : Cylinder) := exp ((res_surjective a).choose / period)

@[simp] theorem character_res (z : ℂ) : character (res z) = exp (z/period) :=
  res_exp.mp (res_surjective _).choose_spec

theorem character_injective : Function.Injective character := by
  intro a b hab
  obtain ⟨z,rfl⟩ := res_surjective a
  obtain ⟨w,rfl⟩ := res_surjective b
  rw [character_res,character_res] at hab
  exact res_exp.mpr hab

theorem res_limit {ι : Type*} {l : Filter ι} [l.NeBot] {f g : ι → ℂ} {x y : ℂ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (h : ∀ᶠ i in l, res (f i) = res (g i)) : res x = res y := by
  exact res_exp.mpr (tendsto_nhds_unique
    ((hf.div_const period).cexp.congr' (h.mono fun _ hi => res_exp.mp hi))
    (hg.div_const period).cexp)

end Quench.Potts.Contour
end
