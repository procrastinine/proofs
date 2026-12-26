import Kpz.Fluctuation.Overlap

/-!
# Joint characteristic functions at the trace

A fixed ordered product of prefix waves has a Gaussian limit. Its
exponent is minus one half of the integrated normalized trace of
the squared step function. This includes intervals whose endpoints
coincide in the limit, in either order at finite size.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open MeasureTheory

namespace Pulse

variable {K : ℕ → ℕ} {a : ℝ} {f : ℝ → Mat (Fin d)} {X : Mat (Fin d)}

lemma log_limit (l : List (Pulse d L)) (hf : Jet f X)
    (hK : Tendsto (scale K) atTop (𝓝 a)) :
    Tendsto (totalLog f l K) atTop (𝓝 (exponent l X a)) := by
  induction l generalizing f X K a with
  | nil =>
    have ha : 0 ≤ a := ge_of_tendsto hK (.of_forall fun N => by unfold scale; positivity)
    simp only [exponent,energy,profile,List.map_nil,List.sum_nil,smul_zero,
      add_zero,setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal ha,Complex.real_smul]
    refine (hK.ofReal.mul hf.limit.1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [totalLog,siteLog,localProduct,List.map_nil,List.prod_nil,mul_one,
      sum_const,card_range,nsmul_eq_mul,scale,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_pow]
    field_simp
  | cons p l ih =>
    rw [exponent_cons]
    have h := shorter hK p
    exact ((ih hf hK).add ((ih (hf.mul (Jet.spin p.centered)) h).sub
      (ih hf h))).congr' (.of_forall fun N => (totalLog_cons p l f K N).symm)

lemma nonzero (l : List (Pulse d L)) (hf : Jet f X) :
    ∀ᶠ N : ℕ in atTop, ∀ j, ntr (f (N:ℝ)⁻¹ * localProduct l N j) ≠ 0 := by
  induction l generalizing f X with
  | nil => simpa [localProduct] using hf.limit.2
  | cons p l ih =>
    filter_upwards [ih hf,ih (hf.mul (Jet.spin p.centered))] with N hn ht
    intro j
    change ntr (f _ * (p.localAct N j * localProduct l N j)) ≠ 0
    unfold localAct
    split
    · rw [← mul_assoc]; exact ht j
    · rw [one_mul]; exact hn j

def variance (l : List (Pulse d L)) (a : ℝ) :=
  ∫ y in Set.Ioc 0 a, ntr (profile l y * profile l y)

omit [NeZero d] in
lemma exponent_zero (l : List (Pulse d L)) (a : ℝ) :
    exponent l 0 a = -(variance l a)/2 := by
  unfold exponent variance
  simp only [energy,zero_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    ntr_smul,neg_one_mul,integral_div,integral_neg]

theorem characteristic (l : List (Pulse d L)) (hL : Tendsto (scale L) atTop (𝓝 a)) :
    Tendsto (fun N => ntr (product l N)) atTop
      (𝓝 (Complex.exp (-(variance l a)/2))) := by
  rw [← exponent_zero]
  refine (log_limit l Jet.one hL).cexp.congr' ?_
  filter_upwards [nonzero l Jet.one] with N hn
  rw [site_factorization,totalLog,Complex.exp_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [siteLog,Complex.exp_log (hn j),one_mul]

end Pulse

end Kpz.Fluctuation
