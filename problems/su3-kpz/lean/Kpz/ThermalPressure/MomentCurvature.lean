import Kpz.ThermalPressure.SpeedMoment
import Kpz.ThermalPressure.Rectangles

/-!
# The Hessian of the static cut moment in every finite-flow direction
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
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}

open Kpz.Yangian.RationalSquare
variable (hc : width c + 1 ≤ m)

open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots
variable {k D : ℕ} {site : RowIndex k} {b : ℂ} {Q : RationalSquare V} (hv : V.act v ≠ 0)
    {X : Line Q m}

include hv

lemma weighted_line (X : Line Q m) (b : ℂ) (t : ℝ) :
    endValue X b t = (b*N).re*G.Cadj/4 * V.cT * (X.a 0 + t * X.b 0) +
      ((b*N).re * G.Cadj^2 / (8 * (∑ i, (v i)^2))) * Q.moment v (X.a + t • X.b) := by
  have ha := X.base
  have hb := X.direction
  have hc : Periodic.width (X.interaction t) + 1 ≤ m := by
    have hh := width_line (show Periodic.width X.a ≤ m - 1 from by omega)
      (show Periodic.width X.b ≤ m - 1 from by omega) t
    change Periodic.width (X.a + t • X.b) + 1 ≤ m
    omega
  rw [endValue,← full_energy_line X b t hc,weighted_moment Q v hc hv]
  simp only [Line.interaction,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  ring

theorem weighted_hessian (X : Line Q m) (b : ℂ) (t : ℝ) :
    deriv (deriv (endValue X b)) t = ((b*N).re * G.Cadj^2 / (8 * (∑ i, (v i)^2))) *
      deriv (deriv (fun u : ℝ => Q.moment v (X.a + u • X.b))) t := by
  let M := fun u : ℝ => Q.moment v (X.a + u • X.b)
  let a := (b*N).re*G.Cadj/4 * V.cT
  let r := ((b*N).re * G.Cadj^2 / (8 * (∑ i, (v i)^2)))
  have hM (u : ℝ) : AnalyticAt ℝ M u := Q.moment_analytic v X.a X.b u (Set.mem_univ _)
  have h (u : ℝ) : deriv (endValue X b) u = a * X.b 0 + r * deriv M u := by
    have he := (((((hasDerivAt_id' u).mul_const (X.b 0)).const_add (X.a 0)).const_mul a).fun_add
      ((hM u).differentiableAt.hasDerivAt.const_mul r)).deriv
    rw [funext (weighted_line v hv X b)]
    simpa only [one_mul] using he
  rw [funext h]
  exact (((hM t).deriv.differentiableAt.hasDerivAt.const_mul r).const_add _).deriv

theorem moment_hessian_of_end (he : deriv (deriv (endValue X b)) t ≠ 0) :
    0 < deriv (deriv (fun u : ℝ => Q.moment v (X.a + u • X.b))) t := by
  let H := (Q.statics v hv).potential
  have h : Monotone (deriv (fun u : ℝ => Q.moment v (X.a + u • X.b))) :=
    fun _ _ hst => (H.line X.a X.b).monotoneOn_deriv (fun t _ => H.line_diff X.a X.b t)
      (Set.mem_univ _) (Set.mem_univ _) hst
  rw [weighted_hessian v hv] at he
  exact lt_of_le_of_ne h.deriv_nonneg (right_ne_zero_of_mul he).symm

variable {rows : RowIndex k → SpectralRow Q}
    {T : ∀ i, Fin N → Mat (rows i).Aux} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}

theorem RateBound.hessian (h : RateBound rows T m)
    (ht : ∀ i j l, ntr (T i j * T i l) = if j=l then (variance i:ℂ)*b else 0)
    (hm : SourceModel site atoms edge) (hl : SiteLaw rows (siteSource site atoms edge))
    (X : Line Q m) (hx : X.b ≠ 0) (t : ℝ) :
    0 < deriv (deriv (fun u : ℝ => Q.moment v (X.a + u • X.b))) t :=
  moment_hessian_of_end v hv (h.concavity ht hm hl X hx t).1.ne'

variable {F : PhysicalFamily Q site} {A : ∀ i, Rep G (F.rows i).Aux}

/-- The curvature is strictly positive at all finite interactions. The
common cell can grow with the supports of the base and the direction. -/
theorem rectangular_hessian (h : ∀ i, Chart (F.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i))
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (x y : Flows) (hy : y ≠ 0) (t : ℝ) :
    0 < deriv (deriv (fun u : ℝ => Q.moment v (x + u • y))) t := by
  let m := Periodic.width x + Periodic.width y + 1
  let _ : NeZero m := ⟨by unfold m; omega⟩
  let X : Line Q m := ⟨x,y,by unfold m; omega,by unfold m; omega⟩
  have hh : deriv (deriv (endValue X b)) t ≠ 0 := (rectangular_curvature h g ht X (show X.b ≠ 0 from hy) t).1.ne'
  exact moment_hessian_of_end (X:=X) (b:=b) (t:=t) v hv hh

end Kpz.ThermalPressure
