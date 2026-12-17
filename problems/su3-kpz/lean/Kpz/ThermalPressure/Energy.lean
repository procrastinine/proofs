import Kpz.ThermalPressure.Line
import Kpz.ThermalState.FusionExpansion

/-!
# The physical end coefficient and its derivatives on real flow lines
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion

variable {ι : Type} [Fintype ι] {k : ℕ}
variable (η θ : Bond d) (b : ℂ) (A B : ι → One d) (t : ℝ)

def offset {E : Type} [AddCommGroup E] [Module ℂ E] (A B : ι → E) (t : ℝ) :=
  fun i => A i + (t:ℂ) • B i

def density (z : ℂ) :=
  b * ∑ i, bare (affineBond η θ t) θ z (offset A B t i) (B i)

def energy := density η θ b A B t 0

lemma bare_shift (X Y : One d) (u : ℝ) :
    bare (affineBond η θ t) θ u (X + (t:ℂ) • Y) Y = bare η θ (t+u:ℝ) X Y := by
  unfold bare quad
  refine congrArg (secondCoeff (E:=ℂ)) ?_
  funext w
  rw [test,test, map_add,map_smul,smul_add,smul_comm w (t:ℂ),gauge_shift]

lemma density_real (u : ℝ) :
    density η θ b A B t u = energy η θ b A B (t+u) := by
  unfold energy density offset
  refine congrArg (b * ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bare_shift,←Complex.ofReal_zero, bare_shift,add_zero]

variable {η θ t} {r C : ℝ}

lemma density_line (h : Disk (affineBond η θ t) θ r C) :
    LocalLine (energy η θ b A B) t (density η θ b A B t) := by
  refine ⟨?_,density_real η θ b A B t⟩
  exact (analyticAt_const (v := b)).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    h.bare_analytic (mem_ball_self h.radius) (offset A B t i) (B i))

lemma energy_first :
    deriv (energy η θ b A B) t = deriv (density η θ b A B t) 0 := by
  obtain ⟨_,_,h⟩ := common_disk (affineBond η θ t) θ
  exact (density_line b A B h).derivative.deriv

lemma energy_second :
    deriv (deriv (energy η θ b A B)) t = deriv (deriv (density η θ b A B t)) 0 := by
  obtain ⟨_,_,h⟩ := common_disk (affineBond η θ t) θ
  exact (density_line b A B h).second.deriv

variable {b A B} [DecidableEq ι] {i : RowIndex k} {T : ι → Mat α}

def principal (i : RowIndex k) (u : ℂ) (T : ι → Mat α) (A : ι → One d) :=
  (quadratic i u)⁻¹ • coupled T A

lemma density_leading (h : Disk (affineBond η θ t) θ r C)
    (ht : ∀ j l, ntr (T j * T l) = if j=l then (variance i:ℂ)*b else 0)
    (u : ℂ) {z : ℂ} (hz : z ∈ ball (0:ℂ) r) :
    quad (affineBond η θ t) θ z
      (principal i u T (offset A B t)) (principal i u T B) =
        density η θ b A B t z * leading i u := by
  rw [principal,principal,h.quad_scale hz,h.quad_tensor hz ht,density,leading]
  ring

lemma density_eq (h : Disk (affineBond η θ t) θ r C)
    (ht : ∀ j l, ntr (T j * T l) = if j=l then (variance i:ℂ)*b else 0)
    (u : ℂ) :
    let q := fun z => quad (affineBond η θ t) θ z
      (principal i u T (offset A B t)) (principal i u T B)
    q 0 = energy η θ b A B t * leading i u ∧
    deriv q 0 = deriv (energy η θ b A B) t * leading i u ∧
    deriv (deriv q) 0 = deriv (deriv (energy η θ b A B)) t * leading i u := by
  have he : (fun z => quad (affineBond η θ t) θ z
      (principal i u T (offset A B t)) (principal i u T B)) =ᶠ[𝓝 (0:ℂ)]
        (fun z => density η θ b A B t z * leading i u) :=
    (eventually_mem_set.mpr (ball_mem_nhds _ h.radius)).mono fun _ hz => density_leading h ht u hz
  have ha := (density_line b A B h).holomorphic
  have hd : (deriv fun z => density η θ b A B t z * leading i u) =ᶠ[𝓝 (0:ℂ)]
      fun z => deriv (density η θ b A B t) z * leading i u :=
    ha.eventually_analyticAt.mono fun z hz => (hz.differentiableAt.hasDerivAt.mul_const _).deriv
  refine ⟨he.self_of_nhds,?_,?_⟩
  · rw [energy_first]
    exact he.deriv_eq.trans hd.self_of_nhds
  · rw [energy_second]
    exact (he.deriv.trans hd).deriv_eq.trans
      (ha.deriv.differentiableAt.hasDerivAt.mul_const _).deriv

end Kpz.ThermalPressure
