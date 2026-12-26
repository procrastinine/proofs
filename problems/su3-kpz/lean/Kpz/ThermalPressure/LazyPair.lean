import Kpz.ThermalPressure.LazyKeep

/-!
# Combining weak estimates on unequal rows
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Joint Real Kpz.Profile.Cut

variable {x y : G.form.H} {P D K L M H U : ℝ}


variable {C V : ℝ}

lemma WeakCut.enlarge (hx : WeakCut G x U C) (hC : 1 ≤ C) (hU : 1 ≤ U)
    (hdu : C*U ≤ D*V) : WeakCut G x V D := by
  refine ⟨hx.left,fun {L} hL hl => ?_⟩
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hu : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hh : 1 ≤ 1 + log L := by linarith [Real.log_nonneg hL]
  have hh' : 0 ≤ 1 + log L := le_trans zero_le_one hh
  apply (hx.weak hL (hdu.trans hl)).bigger (by positivity) hdu
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hh) hU)
  linarith only [mul_le_mul_of_nonneg_right hdu hh']

lemma WeakCut.sub (hx : WeakCut G x U C) (hy : WeakCut G y U C)
    (hC : 1 ≤ C) (hU : 1 ≤ U) : WeakCut G (x-y) U (2*C) := by
  refine ⟨(leftSpace G).sub_mem hx.left hy.left,fun {L} hL hl => ?_⟩
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hu : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hm : C*U ≤ L := by linarith [mul_pos hc hu]
  have hh : 1 ≤ 1 + log L := by linarith [Real.log_nonneg hL]
  have hf : 1 ≤ C*(1+log L)*U :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hh) hU
  exact ((hx.weak hL hm).sub (hy.weak hL hm)).bigger (by positivity)
    (by linarith) hf (by linarith)

/-- The allowed size of an increment of the rows. -/
def allowance (C L : ℝ) := C*(1+log L)^2
/-- The price of the cutoff that follows from this size. -/
def budget (C L : ℝ) := (32+Real.exp 2)*C^2*(1+log L)^5

lemma allowance_large (hC : 1 ≤ C) (hL : 1 ≤ L) : 1 ≤ allowance C L :=
  one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith [Real.log_nonneg hL]))

lemma budget_large (C : ℝ) (hL : 1 ≤ L) :
    allowance C L^2 * Real.exp 2 ≤ budget C L ∧
    32*(allowance C L)^2*(1+log L) ≤ budget C L := by
  have hl : 0 ≤ 1 + log L := by linarith [Real.log_nonneg hL]
  have hh : 1 ≤ 1 + log L := by linarith [Real.log_nonneg hL]
  unfold allowance budget
  constructor
  · calc
      _ = Real.exp 2*C^2*(1+log L)^4 := by ring
      _ ≤ _ := by gcongr <;> linarith
  · linarith only [show 0 ≤ Real.exp 2*C^2*(1+log L)^5 by positivity]

lemma WeakCut.scaled (hx : WeakCut G x U C) (hC : 1 ≤ C)
    (hU : 1 ≤ U) (hP : 1 ≤ P) (hL : 1 ≤ L) (hM : C*U ≤ L)
    (a : ℂ) (ha : ‖a‖*(C*U) ≤ L^2) (hn : ‖a • x‖ ≤ allowance C L*P) :
    Decays G.equilibrium (budget C L) U P (a • x) := by
  have hh := allowance_large hC hL
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hu : 0 < U := lt_of_lt_of_le zero_lt_one hU
  obtain ⟨h₁,h₂⟩ := budget_large C hL
  have hl : 1 ≤ 1+log L := by linarith [Real.log_nonneg hL]
  exact ((hx.weak hL hM).smul a).decays ((leftSpace G).smul_mem _ hx.left)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hl) hU) hU
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_self_pow₀ hl two_ne_zero) hc.le) hu.le)
    (by positivity) ha hL hP hh hn h₁ h₂

lemma WeakCut.decays (hx : WeakCut G x U C) (hC : 1 ≤ C)
    (hU : 1 ≤ U) (hP : 1 ≤ P) (hL : 1 ≤ L) (hM : C*U ≤ L)
    (hn : ‖x‖ ≤ allowance C L*P) :
    Decays G.equilibrium (budget C L) U P x := by
  simpa only [one_smul] using hx.scaled hC hU hP hL hM 1
    (by rw [norm_one,one_mul]; nlinarith) (by rwa [one_smul])

end HalfLine

end Kpz.ThermalPressure

