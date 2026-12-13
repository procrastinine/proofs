import Kpz.Profile.JetDeficit
import Kpz.Profile.JetCost
import Kpz.Profile.JetIntegrated
import Kpz.Profile.JetHarmonic

/-!
# The harmonic estimate for the physical joint spectrum

We apply a single comparison with a reference angle. For the source
the angle is zero, while at an interior point it is the angle of
that row at the indicated real rapidity. This gives the boundary
value and its derivative as well as all the local defects.
-/
noncomputable section
open Real Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate Topology
namespace Kpz.Profile.Cut
open Kpz.LaxFamily Scatter.Cell Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {J : JointRows hS q Q κ}

namespace JointRows.Continuation
open Jet
variable (A : J.Continuation)

variable {k L C B M V N x : ℝ} {i : RowIndex d} {φ : Ω → ℝ}

def multiplier (d : ℕ) (V M L C B : ℝ) := Jet.loss L C B * V + M + (2+d)*V

lemma multiplier_ge (d : ℕ) (hl : 0 < L) (hc : 0 < C) (hb : 0 < B)
    (hm : 1 ≤ M) (hV : 0 < V) : 1 ≤ multiplier d V M L C B := by
  have hp := loss_pos hl hc hb
  unfold multiplier
  exact hm.trans ((le_add_of_nonneg_left (mul_pos hp hV).le).trans
    (le_add_of_nonneg_right (by positivity)))

private lemma compare_cost (d : ℕ) (hn : 2 ≤ N) (hV : 0 < V) (hm : 1 ≤ M)
    (D s x : ℝ) (hs : 1 ≤ s) :
    Jet.loss L C B * allowance N D * (s+|x|)^2 * V +
    M * (1+x^2) * (N^(-125:ℝ) + D^2) + (2+d)*(V*(1-gap N)) ≤
      multiplier d V M L C B * allowance N D * (s+|x|)^2 := by
  have hx := abs_nonneg x
  have hX : 1+x^2 ≤ (s+|x|)^2 := by
    nlinarith [sq_abs x,mul_nonneg (by linarith : 0 ≤ s) hx]
  have hY : 1 ≤ (s+|x|)^2 := by linarith [sq_nonneg x]
  have hN : 0 < N := by linarith
  have ha := allowance_nonneg hn D
  have hb := allowance_large hn D
  have hc : 1 - gap N ≤ allowance N D :=
    (gap_bounds hn).2.2.trans ((le_add_of_nonneg_right (sq_nonneg D)).trans hb)
  have hm' : 0 < M := by linarith
  have hw : 1 - gap N ≤ allowance N D * (s+|x|)^2 :=
    hc.trans (le_mul_of_one_le_right ha hY)
  calc
    _ ≤ Jet.loss L C B * allowance N D * (s+|x|)^2 * V +
        M * (s+|x|)^2 * allowance N D + (2+d)*(V*(allowance N D * (s+|x|)^2)) := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul (by gcongr) hb
        (by positivity) (by positivity))) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw hV.le) (by positivity))
    _ = _ := by unfold multiplier; ring

variable {A}

theorem Regular.compare (h : A.Regular k) (hl : A.LiftBound L k)
    (hr : A.RiskEstimate B k) (hv : A.Variation C k i x φ)
    (hd : A.Smoothed M N k) (cost : Strip.Costs V)
    (hL : 0 < L) (hC : 0 < C) (hB : 0 < B) (hm : 1 ≤ M)
    (hn : 2 ≤ N) (hs : (i.2:ℝ)+1 ≤ 3*N)
    (hφ : Measurable φ) (hi : Integrable φ (κ k)) (Z : Test Ω) (j : Fin 2) :
    |(∫ u, Strip.density j (gap N) (u-x) * Strip.sides (A.affineTest k i Z φ) (gap N) u) -
      ∫ u, initial j (u-x) * (A.realRows.response k Z).outward i.1 i.2 u| ≤
      multiplier d V M L C B * allowance N (Dk k) * ((i.2:ℝ)+1+|x|)^2 := by
  obtain ⟨ht,ht',_⟩ := gap_bounds hn
  have ht₀ : 0 < gap N := by linarith
  have hs₀ : 1 ≤ (i.2:ℝ)+1 := by simp
  obtain ⟨_,hf⟩ := h.affine Z hφ ht₀ ht' i
  obtain ⟨hz,he⟩ := hd i hs j x (pairTest Z φ) (pairTest_measurable Z hφ) (pairTest_bound Z φ)
  have hp := loss_pos hL hC hB
  have ha := allowance_nonneg hn (Dk k)
  refine le_trans ?_ (compare_cost d hn cost.pos hm (Dk k) _ x hs₀)
  refine cost.compare (r := A.discrepancy k i Z φ (gap N)) ht ht'.le j hf.sides_cont
    (A.realRows.response k Z) i hz he (by positivity) (fun u => ?_)
  exact (h.channel hl hr hv hφ hi ht₀ ht' Z u).trans
    (channel_cost hL hC hB hn hs₀ hs _ _ _)

variable (A) [NeZero (d-1)]

theorem harmonic (hJ : J.Physical) (hP : S.h = swapM) (hq : trace q = 0) :
    A.realRows.HarmonicEstimate := by
  obtain ⟨L,hL,hl⟩ := A.lift hJ hq
  obtain ⟨C,hC,hc⟩ := A.increments
  obtain ⟨B,hB,hb⟩ := A.risk_estimate hJ
  obtain ⟨M,hm,hd⟩ := A.smoothed hJ hq
  obtain ⟨V,hV⟩ := Strip.costs
  let K := multiplier d V M L (2*C+16) B
  have hC' : 0 < 2*C+16 := by positivity
  refine ⟨K,multiplier_ge d hL hC' hB hm hV.pos,?_⟩
  filter_upwards [hd,eventually_ge_atTop (2:ℝ)] with N hN hn
  filter_upwards [A.regular hJ,hl,hc,hb,hN,A.origin hJ hP,ae_brillouin]
    with k h hl' hc' hb' hd' ho hk hk'
  obtain ⟨ht,ht',_⟩ := gap_bounds hn
  have ht₀ : 0 < gap N := by linarith
  constructor
  · intro j Z
    have hz : (((0:ℕ):ℝ)+1) ≤ 3*N := by push_cast; linarith
    have he := h.compare hl' hb' (hc'.at_origin hC ho hk.2) (hd' hk') hV
      hL hC' hB hm hn hz measurable_const (integrable_const _) Z j
    rw [h.at_origin ho Z ht₀ ht' j] at he
    simpa only [sub_zero,Nat.cast_zero,zero_add,abs_zero,add_zero,one_pow,mul_one,
      Response.start,allowance] using he
  · intro Z m hs a u
    have he := h.compare hl' hb' (hc'.angle hC (a,m) u) (hd' hk') hV
      hL hC' hB hm hn hs (A.measurable_angle k (a,m) u) (h.angle_int Z (a,m) u) Z 0
    rw [h.at_angle Z ht₀ ht' (a,m) u] at he
    simpa only [initial,ite_true,strip_symm _ u,Response.defect,Jet.extend,allowance] using he


end JointRows.Continuation
end Kpz.Profile.Cut
