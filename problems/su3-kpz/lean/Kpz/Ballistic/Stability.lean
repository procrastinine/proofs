import Kpz.Ballistic.EndDerivative

/-!
# Continuity of the boundary response

For a fixed interaction and charge, the derivative is continuous as
the coupling and the observed matrix change together. First truncate
to one length using the uniform estimate for derivatives, then take
the ordinary matrix limit at that length.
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
open Kpz.ThermalHierarchy
namespace Boundary

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {S : Type*} {l : Filter S} {H A : Matrix ι ι ℂ}
  {h a : S → Matrix ι ι ℂ}

lemma gibbs_limit (hh : Hᴴ = H) (ht : Tendsto h l (𝓝 H)) (ha : Tendsto a l (𝓝 A)) :
    Tendsto (fun s => gibbs (h s) 1 (a s)) l (𝓝 (gibbs H 1 A)) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have hw : Tendsto (fun s => weight (h s) 1) l (𝓝 (weight H 1)) := by
    simp only [ThermalState.weight,one_smul]
    exact ht.neg.exp
  let T := (traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  exact ((T.continuous.tendsto _).comp (hw.mul ha)).div
    ((T.continuous.tendsto _).comp hw) (partition_ne_zero _ 1 hh)

lemma connected_limit (hh : Hᴴ = H) (ht : Tendsto h l (𝓝 H)) (ha : Tendsto a l (𝓝 A))
    (B : Matrix ι ι ℂ) :
    Tendsto (fun s => connected (h s) 1 B (a s)) l (𝓝 (connected H 1 B A)) :=
  (gibbs_limit hh ht (ha.const_mul B)).sub
    ((gibbs_limit hh ht (tendsto_const_nhds (x:=B))).mul (gibbs_limit hh ht ha))
end

variable {S : Type*} {l : Filter S} {x e : S → Term α d}

lemma fixed_limit (η : Bond d) (Q : Matrix α α ℂ) (q : One d) (hx : Xᴴ = X)
    (ht : Tendsto x l (𝓝 X)) (he : Tendsto e l (𝓝 E)) (n : ℕ) :
    Tendsto (fun s => derivative η (x s) (e s) Q q n 0) l
      (𝓝 (derivative η X E Q q n 0)) := by
  have hL : Continuous (thA (α:=α) (d:=d) (0 : Fin (n+1))) :=
    (thA _).toLinearMap.continuous_of_finiteDimensional
  simp only [derivative_zero]
  exact connected_limit (herm η hx n)
    (tendsto_const_nhds.add ((hL.tendsto X).comp ht)) ((hL.tendsto E).comp he) _

theorem stable (h : Conserved η X Q q)
    (hx : ∀ᶠ s in l, Conserved η (x s) Q q)
    (ht : Tendsto x l (𝓝 X)) (he : Tendsto e l (𝓝 E)) :
    Tendsto (fun s => response η (x s) (e s) Q q) l (𝓝 (response η X E Q q)) := by
  let K := ‖X‖ + ‖E‖ + 1
  obtain ⟨M,hM⟩ := derivative_steps η Q h.spin K (by unfold K; positivity)
  have hk : ‖X‖ + ‖E‖ < K := lt_add_one _
  have h₀ := hM X E h hk.le 0 (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop 2).and
    (M.tail_limit.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  have hf := Metric.tendsto_nhds.mp (fixed_limit η Q q h.hermitian ht he n) (ε/3)
    (by positivity)
  filter_upwards [hx,(ht.norm.add he.norm).eventually_lt_const hk,hf] with s hs hK hst
  have h₁ := (hM (x s) (e s) hs hK.le 0 (by norm_num)).error hn
  have h₂ := h₀.error hn
  unfold response
  rw [dist_comm] at h₁
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _) (by
    refine lt_of_lt_of_eq (add_lt_add (add_lt_add (lt_of_le_of_lt h₁ hn') hst)
      (lt_of_le_of_lt h₂ hn')) ?_
    ring)

end Boundary

end Kpz.Ballistic
