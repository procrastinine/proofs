import Kpz.ThermalCurrent.VertexShiftSums
import Kpz.ThermalCurrent.VertexLaurentAverage

/-!
# Averaging thermal cut observables and their translated waves
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


open Laurent.Network

def advanceLinear (R : Gate α d) : CutSeries α d →ₗ[ℂ] CutSeries α d where
  toFun := nextCut R
  map_add' X Y := by
    funext n
    simp only [nextCut,advanceCut,turnBy,Pi.add_apply,map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    funext n
    simp only [nextCut,advanceCut,turnBy,Pi.smul_apply,map_smul,Matrix.mul_smul,
      Matrix.smul_mul,RingHom.id_apply]

lemma advanceLinear_pow (R : Gate α d) (A : CutSeries α d) (j : ℕ) :
    ((advanceLinear R)^j) A = shiftCut R A j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ']
    change advanceLinear R ((advanceLinear R ^ j) A) = shiftSide true R A (j+1)
    rw [ih,shiftSide_succ]
    rfl

def waveLinear (R : Gate α d) (k : ℝ) (N : ℕ) : CutSeries α d →ₗ[ℂ] CutSeries α d :=
  ∑ j ∈ Finset.range N, ph k j • (advanceLinear R)^j

lemma waveLinear_apply (R : Gate α d) (A : CutSeries α d) (k : ℝ) (N : ℕ) :
    waveLinear R k N A = waveCut R A k N := by
  funext n
  simp only [waveLinear,LinearMap.sum_apply,LinearMap.smul_apply,advanceLinear_pow,
    Finset.sum_apply,Pi.smul_apply,waveCut]

lemma waveCut_sub (R : Gate α d) (A Y : CutSeries α d) (k : ℝ) (N : ℕ) :
    waveCut R (A-Y) k N = waveCut R A k N - waveCut R Y k N := by
  rw [← waveLinear_apply,map_sub,waveLinear_apply,waveLinear_apply]

def avgCut (K : ℕ) (X : ℕ → CutSeries α d) : CutSeries α d :=
  (K:ℂ)⁻¹ • ∑ i ∈ Finset.range K, X i

lemma avgCut_apply (K : ℕ) (X : ℕ → CutSeries α d) (n : ℕ) :
    avgCut K X n = avg K (fun i => X i n) := by
  rw [avgCut,Pi.smul_apply,Finset.sum_apply,avg]

lemma avgCut_sub (K : ℕ) (X Y : ℕ → CutSeries α d) :
    avgCut K (fun i => X i - Y i) = avgCut K X - avgCut K Y := by
  rw [avgCut,sum_sub_distrib,smul_sub,avgCut,avgCut]

lemma waveCut_avg (R : Gate α d) (K : ℕ) (X : ℕ → CutSeries α d) (k : ℝ) (N : ℕ) :
    waveCut R (avgCut K X) k N = avgCut K (fun i => waveCut R (X i) k N) := by
  simp only [← waveLinear_apply,avgCut,map_smul,map_sum]

lemma Middle.avg {K : ℕ} {X : ℕ → CutSeries α d}
    (h : ∀ i < K, ∀ᶠ n in atTop, Middle n r (X i n)) :
    ∀ᶠ n in atTop, Middle n r (avgCut K X n) := by
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr
    (fun i hi => h i (mem_range.mp hi))] with n hn b j hj
  rw [avgCut_apply,Laurent.Network.avg]
  exact (SU α j).comm_smul _ ((SU α j).comm_sum _ fun i hi => hn i hi b j hj)

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {X : ℕ → CutSeries α d}
    {M : ℝ} {K : ℕ} {b : Bool}

lemma NormBound.average (hK : 0 < K) (h : ∀ i < K, U.NormBound β (X i) M) :
    U.NormBound β (avgCut K X) M := by
  have hs := (NormBound.sum (f:=fun _ => M) (X:=X) (Finset.range K)
    (fun i hi => h i (mem_range.mp hi))).smul (K:ℂ)⁻¹
  rw [norm_inv,Complex.norm_natCast,sum_const,card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)] at hs
  intro ε hε
  simpa only [avgCut,Pi.smul_apply,Finset.sum_apply] using hs ε hε

lemma HalfBound.average (hK : 0 < K) (h : ∀ i < K, U.HalfBound β b (X i) M) :
    U.HalfBound β b (avgCut K X) M := by
  have hs := (HalfBound.sum (f:=fun _ => M) (X:=X) (Finset.range K)
    (fun i hi => h i (mem_range.mp hi))).smul (K:ℂ)⁻¹
  rw [norm_inv,Complex.norm_natCast,sum_const,card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)] at hs
  intro ε hε
  simpa only [avgCut,Pi.smul_apply,Finset.sum_apply] using hs ε hε

end Train
end Kpz.ThermalTransport
