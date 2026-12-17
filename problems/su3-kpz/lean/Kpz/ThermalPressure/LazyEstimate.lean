import Kpz.ThermalPressure.LazyTest

/-!
# Relaxation against all left thermal observables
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

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}
variable {Q : Matrix α α ℂ} {v : Loc d} {x : G.form.H}

lemma Tested.norm (h : Tested T G V x v) (g : T.NormBound β V M) :
    ‖⟪G.form.embed v,x⟫_ℂ‖ ≤ ‖G.form.embed v‖ * M := by
  have ht := Train.centred_norm (G:=G) (X:=physicalLeft R v) (T.centre_left G v v)
  unfold Tested at h
  refine ge_of_tendsto (f:=fun ε : ℝ => ‖G.form.embed v‖ * (M+ε))
    (x:=𝓝[>] (0:ℝ)) ?_ ?_
  · have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (tendsto_const_nhds (x:=‖G.form.embed v‖)).mul
      ((tendsto_const_nhds (x:=M)).add hi)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply le_of_tendsto_of_tendsto h.norm (ht.mul_const (M+ε))
  filter_upwards [g ε hε] with n hn
  exact (deviation_cauchy _ _ _ _ (T.centre_herm n)).trans (mul_le_mul_of_nonneg_left
    ((deviation_le _ _ _ (T.centre_herm n)).trans hn) (Real.sqrt_nonneg _))

def Relaxed (G : GibbsLimit η β) (x : G.form.H) (M L : ℝ) : Prop :=
  ∀ j : ℕ, ∀ z ∈ leftSpace G,
    ‖⟪z,(Joint.meanShift G.equilibrium ^ j) x⟫_ℂ‖ ≤ ‖z‖*(decay L^j*M)

theorem relax (h : T.FixedEnds) (g : Estimate T β Q M L)
    (hc : ∀ w ∈ leftLocal d, Tested T G (Train.register d Q) x w) :
    Relaxed G x M L := by
  intro j z hz
  let y := (Joint.meanShift G.equilibrium ^ j) x
  have ht (v : Loc d) (hv : v ∈ leftLocal d) :
      ‖⟪G.form.embed v,y⟫_ℂ‖ ≤ ‖G.form.embed v‖*(decay L^j*M) := by
    obtain ⟨r,hr⟩ := (iterate_test h g hc j hv).exists
    exact hr.norm (g.bounds r j).2
  have hs : IsClosed {w : G.form.H | ‖⟪w,y⟫_ℂ‖ ≤ ‖w‖*(decay L^j*M)} :=
    isClosed_le (continuous_id.inner continuous_const).norm
      (continuous_id.norm.mul continuous_const)
  exact closure_minimal (fun w hw => by
    obtain ⟨v,hv,rfl⟩ := hw
    exact ht v hv) hs hz

lemma Relaxed.sub {y : G.form.H} {N : ℝ} (h : Relaxed G x M L)
    (g : Relaxed G y N L) : Relaxed G (x-y) (M+N) L := by
  intro j z hz
  rw [map_sub,inner_sub_right,mul_add,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (h _ _ hz) (g _ _ hz))

lemma Relaxed.smul (h : Relaxed G x M L) (a : ℂ) :
    Relaxed G (a • x) (‖a‖*M) L := by
  intro j z hz
  rw [map_smul,inner_smul_right,norm_mul]
  exact (mul_le_mul_of_nonneg_left (h _ _ hz) (norm_nonneg a)).trans (le_of_eq (by ring))

lemma Relaxed.exp (h : Relaxed G x M L) (hL : 1 ≤ L) (hM : 0 ≤ M) (j : ℕ)
    {z : G.form.H} (hz : z ∈ leftSpace G) :
    ‖⟪z,(Joint.meanShift G.equilibrium ^ j) x⟫_ℂ‖ ≤
      ‖z‖*M * Real.exp (-(j:ℝ)/(32*L^2)) := by
  have hl : 0 ≤ decay L := by linarith [decay_ge hL]
  have he : decay L ≤ Real.exp (-(1/(32*L^2))) := by
    unfold decay
    linarith [Real.add_one_le_exp (-(1/(32*L^2)))]
  have hh := pow_le_pow_left₀ hl he j
  rw [← Real.exp_nat_mul] at hh
  rw [show -(j:ℝ)/(32*L^2) = (j:ℝ) * -(1/(32*L^2)) by ring]
  exact (h j z hz).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh hM) (norm_nonneg z)).trans (le_of_eq (by ring)))

end HalfLine

end Kpz.ThermalPressure

