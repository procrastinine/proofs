import Kpz.Ballistic.Signal

/-!
# A ballistic test in terms of finite chains

In the absence of a current atom the overlap per cut tends to zero.
Indeed the fixed-time bound passes to infinite volume first. We
then let the observation time increase, at which point only a
possible atom could contribute.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalOrder
namespace Jet
variable (J : Jet η R)

private lemma divide_overlap {r t z y B A V D u : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hi : r^4*z ≤ y+B*r^2)
    (he : t*y ≤ (A*r^2*u)*(V*r^2)+(A*r^2*u*D+V*r^2)*t) :
    z ≤ A*V*(u/t)+(A*u*D+V+B)/r^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < t*r^4 by positivity)
  rw [mul_assoc t (r^4) z]
  refine (mul_le_mul_of_nonneg_left hi ht.le).trans ?_
  rw [mul_add t y]
  refine (add_le_add_left he _).trans_eq ?_
  field_simp
  ring

theorem vanishing (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q) (hs : J.Sufficient ψ Q)
    (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q)
    (h₀ : ((G.charge q hq.physical.conserved hχ).spectrum.symm.I 0).real {0} = 0) :
    Tendsto (fun r => J.response β P ψ Q q (volume r)) atTop (𝓝 0) := by
  let X := (G.charge q hq.physical.conserved hχ).spectrum.symm
  obtain ⟨B,_,hi⟩ := J.initial_bound hp hq hs β
  obtain ⟨A,V,_,_,he⟩ := J.block_evolution hp hq hs G hχ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (((amplitude_limit X h₀).const_mul (A*V)).eventually_lt_const
      (show A*V*0 < ε/2 by rw [mul_zero]; positivity))).exists
  let D := ‖J.E true‖ + ‖J.E false‖
  have hl : Tendsto (fun r : ℕ => (A*amplitude X t*D+V+B)/(r:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [hi,he t ht,hl.eventually_lt_const (half_pos hε),eventually_gt_atTop 0]
    with r hr hre hrl hrr
  rw [dist_zero_right]
  exact lt_of_le_of_lt (divide_overlap (by exact_mod_cast hrr : (0:ℝ) < r)
    (zero_lt_one.trans_le ht) hr hre) ((add_lt_add ht' hrl).trans_eq (add_halves ε))

theorem positive_atom (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q) (hs : J.Sufficient ψ Q)
    (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q)
    (h : ¬ Tendsto (fun r => J.response β P ψ Q q (volume r)) atTop (𝓝 0)) :
    0 < ((G.charge q hq.physical.conserved hχ).spectrum.symm.I 0).real {0} :=
  lt_of_le_of_ne (MeasureTheory.measureReal_nonneg) (fun h₀ => h (J.vanishing hp hq hs G hχ h₀.symm))

end Jet

end Kpz.Ballistic
