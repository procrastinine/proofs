import Kpz.ModeExclusion.BlockPulse

/-!
# Fourth cumulant of the difference of two block measurements

A power at the later time is paired with a power at the earlier
time in the trace state. This order gives the joint moments of
two measurements, without commuting the two time slices.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.ThermalState
variable {n k : ℕ}

variable {N i j t M : ℕ}
open Kpz.ModeExclusion.Microscopic.Interval

def blockProduct (q : Matrix (Fin d) (Fin d) ℂ) (N t i j k l : ℕ) :=
  (⟪forward (blockPower q N i k) N t,blockPower q N j l⟫_ℂ).re

def centerProduct (q : Matrix (Fin d) (Fin d) ℂ) (N t i j k l : ℕ) :=
  (⟪forward (blockCenter q N i k) N t,blockCenter q N j l⟫_ℂ).re

def differenceVariance (q : Matrix (Fin d) (Fin d) ℂ) (N t i j : ℕ) :=
  2*(blockMoment q N 2).re - 2*blockProduct q N t i j 1 1

def differenceFourth (q : Matrix (Fin d) (Fin d) ℂ) (N t i j : ℕ) :=
  2*(blockMoment q N 4).re - 4*blockProduct q N t i j 3 1 +
    6*blockProduct q N t i j 2 2 - 4*blockProduct q N t i j 1 3

def blockCumulant (q : Matrix (Fin d) (Fin d) ℂ) (N t i j : ℕ) :=
  differenceFourth q N t i j - 3*differenceVariance q N t i j ^ 2

def cumulantGrid (q : Matrix (Fin d) (Fin d) ℂ) (N t M : ℕ) :=
  (M:ℝ)⁻¹ * ∑ i ∈ range M, ∑ j ∈ range M, blockCumulant q N t i j

lemma constant_late (t : ℝ) (v : Hs d) :
    ⟪(swapBond d).U t Setting.one,v⟫_ℂ = ⟪Setting.one,v⟫_ℂ := by
  have hv := (swapBond d).inner_U t Setting.one ((swapBond d).U (-t) v)
  rw [← Bond.U_add,add_neg_cancel,Bond.U_zero,Bond.inner_one_U] at hv
  exact hv

lemma center_expansion (q : Matrix (Fin d) (Fin d) ℂ) (N t i j k l : ℕ) :
    centerProduct q N t i j k l =
      blockProduct q N t i j k l - (conj (blockMoment q N k) * blockMoment q N l).re := by
  have he : ⟪forward (blockPower q N i k) N t,Setting.one⟫_ℂ = conj (blockMoment q N k) := by
    rw [← inner_conj_symm,forward,Bond.inner_one_U,block_mean]
  rw [centerProduct,blockCenter,forward,map_sub,map_smul,inner_sub_left,inner_smul_left,
    constant_late,center_mean,mul_zero,sub_zero,blockCenter,inner_sub_right,inner_smul_right]
  rw [forward] at he
  rw [he,mul_comm (blockMoment q N l),Complex.sub_re]
  rfl

lemma first_product (ht : trace q = 0) (N t i j : ℕ) :
    centerProduct q N t i j 1 1 = blockCorr q N t i j := by
  rw [centerProduct,center_first ht,center_first ht,blockCorr]

lemma cumulant_expand (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hN : 0 < N) (t i j : ℕ) :
    blockCumulant q N t i j = 2*((blockMoment q N 4).re - 3) +
      6*centerProduct q N t i j 2 2 - 4*centerProduct q N t i j 3 1 -
      4*centerProduct q N t i j 1 3 + 24*centerProduct q N t i j 1 1 -
      12*(blockCorr q N t i j)^2 := by
  have he : blockMoment q N 1 = 0 := by rw [blockMoment,degree_one ht,mul_zero]
  rw [← first_product ht]
  simp only [blockCumulant,differenceVariance,differenceFourth,center_expansion,
    unit_second hh ht hn hN,he,map_zero,map_one,mul_zero,zero_mul,one_mul,Complex.one_re,
    Complex.zero_re]
  ring

end Kpz.ModeExclusion.Microscopic
