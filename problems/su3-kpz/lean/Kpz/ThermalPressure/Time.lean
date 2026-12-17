import Kpz.ThermalPressure.Inputs

/-!
# Strict concavity of the physical time coefficient on each finite flow line
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

variable {site : RowIndex k} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {rows : RowIndex k → SpectralRow Q} {b : ℂ}
    {T : ∀ i, Fin N → Mat (rows i).Aux}

def endEnergy (L : Line Q m) (b : ℂ) :=
  energy (Q.cellEnergy L.base) (Q.cellEnergy L.direction) b
    (endSpin Q m L.a) (endSpin Q m L.b)

def endValue (L : Line Q m) (b : ℂ) (t : ℝ) := (endEnergy L b t).re

def speed (site : RowIndex k) (L : Line Q m) (b : ℂ) (t : ℝ) :=
  (ratio k (site.1.val+1) (site.2+1)).re * (L.interaction t) 0 -
    2 / (k:ℝ) * endValue L b t

lemma energy_analytic {ι : Type} [Fintype ι] (η θ : Bond d) (b : ℂ) (A B : ι → One d)
    (t : ℝ) : AnalyticAt ℝ (energy η θ b A B) t := by
  obtain ⟨_,_,h⟩ := common_disk (affineBond η θ t) θ
  have hs := density_line b A B h
  have hx : AnalyticAt ℝ (fun x : ℝ => ((x-t:ℝ):ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hg := (hs.holomorphic.restrictScalars (𝕜:=ℝ)).comp_of_eq hx (by simp)
  exact hg.congr (Eventually.of_forall fun u => by
    rw [Function.comp_apply,hs.values,add_sub_cancel])

lemma end_analytic (L : Line Q m) (b : ℂ) (t : ℝ) :
    AnalyticAt ℝ (endEnergy L b) t :=
  energy_analytic _ _ _ _ _ _

lemma end_real_analytic (L : Line Q m) (b : ℂ) (t : ℝ) :
    AnalyticAt ℝ (endValue L b) t :=
  (Complex.reCLM.analyticAt _).comp (end_analytic L b t)

lemma speed_analytic (site : RowIndex k) (L : Line Q m) (b : ℂ) (t : ℝ) :
    AnalyticAt ℝ (speed site L b) t := by
  unfold speed
  simp only [Line.interaction,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  exact (analyticAt_const.fun_mul (analyticAt_const.fun_add
    (analyticAt_id.fun_mul analyticAt_const))).fun_sub
      (analyticAt_const.fun_mul (end_real_analytic L b t))

lemma real_first (L : Line Q m) (b : ℂ) (t : ℝ) :
    HasDerivAt (endValue L b) (deriv (endEnergy L b) t).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
    (end_analytic L b t).differentiableAt.hasDerivAt

lemma real_second (L : Line Q m) (b : ℂ) (t : ℝ) :
    HasDerivAt (deriv (endValue L b)) (deriv (deriv (endEnergy L b)) t).re t := by
  rw [show deriv (endValue L b) = fun x => (deriv (endEnergy L b) x).re from
    funext fun x => (real_first L b x).deriv]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
    (end_analytic L b t).deriv.differentiableAt.hasDerivAt

lemma speed_first (site : RowIndex k) (L : Line Q m) (b : ℂ) (t : ℝ) :
    deriv (speed site L b) t = (ratio k (site.1.val+1) (site.2+1)).re * L.b 0 -
      2/(k:ℝ) * (deriv (endEnergy L b) t).re := by
  have ha : HasDerivAt (fun u => (L.interaction u) 0) (L.b 0) t := by
    simpa only [Line.interaction,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,one_mul] using
      (((hasDerivAt_id' t).mul_const (L.b 0)).const_add (L.a 0))
  exact ((ha.const_mul _).sub ((real_first L b t).const_mul _)).deriv

lemma speed_second (site : RowIndex k) (L : Line Q m) (b : ℂ) (t : ℝ) :
    deriv (deriv (speed site L b)) t = -(2/(k:ℝ)) * (deriv (deriv (endEnergy L b)) t).re := by
  let p := (ratio k (site.1.val+1) (site.2+1)).re
  rw [show deriv (speed site L b) = fun u => p * L.b 0 - 2/(k:ℝ) * deriv (endValue L b) u
    from funext fun u => by rw [speed_first site L b u,(real_first L b u).deriv]]
  rw [(((real_second L b t).const_mul (2/(k:ℝ))).const_sub (p * L.b 0)).deriv,neg_mul]

theorem RateBound.asymptotic (h : RateBound rows T m)
    (ht : ∀ i j l, ntr (T i j * T i l) = if j=l then (variance i:ℂ)*b else 0)
    {M : Family k} (hl : SiteLaw rows M) (L : Line Q m) (t : ℝ) :
    ExpansionAlong (ratios L rows) (endEnergy L b) t :=
  (h.control L t).expand ht (hl.regular L)

theorem RateBound.concavity (h : RateBound rows T m)
    (ht : ∀ i j l, ntr (T i j * T i l) = if j=l then (variance i:ℂ)*b else 0)
    (hm : SourceModel site atoms edge) (hl : SiteLaw rows (siteSource site atoms edge))
    (L : Line Q m) (hb : L.b ≠ 0) (t : ℝ) :
    0 < deriv (deriv (endValue L b)) t ∧ deriv (deriv (speed site L b)) t < 0 := by
  have hJ := (h.asymptotic ht hl L t).strict (hl.regular L) hm hb (hl.equation L)
  have hk : 0 < k := (Nat.zero_le _).trans_lt (Kpz.Profile.Scatter.Cell.height_lt site.1)
  rw [(real_second L b t).deriv,speed_second]
  exact ⟨hJ,mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hJ⟩

end Kpz.ThermalPressure
