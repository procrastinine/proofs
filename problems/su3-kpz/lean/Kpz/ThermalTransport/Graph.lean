import Kpz.ThermalTransport.BoundaryNorm

/-!
# Passing the tracial graph identity to finite temperature

Suppose an observable and its weak tracial commutator each have
convergent local restrictions in the centered Gibbs norm. The two
limits belong to the graph of the thermal generator. The argument
uses successive differences of the restrictions and requires no rate
of convergence.
-/

noncomputable section
open Filter Kpz.Setting Kpz.Rows Kpz.Singlet
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

namespace InvariantForm

variable (F : InvariantForm η)

theorem isGen (v : Loc d) : IsGen F.U (F.embed v) (F.embed (η.Kloc v)) := by
  have h := F.deriv v 0
  rw [F.group.zero,one_apply_eq_self] at h
  exact h

theorem dense_gen : Dense {x : F.H | ∃ y, IsGen F.U x y} := by
  refine Dense.mono (s₁ := Set.range F.embed) ?_ F.dense
  rintro _ ⟨v,rfl⟩
  exact ⟨_,F.isGen v⟩

end InvariantForm

namespace GibbsLimit

variable (G : GibbsLimit η β)

theorem erase_tendsto_zero (x : ℕ → ℤ) (v : ℕ → Loc d)
    (h : Tendsto (fun n => G.form.embed (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => G.form.embed (eraseSite (x n) (v n))) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => G.erase_bound (x n) (v n)) ?_
  simpa only [norm_zero,mul_zero] using h.norm.const_mul (Weighted.siteCost η β)

theorem ends_tendsto_zero (v : ℕ → Loc d)
    (h : Tendsto (fun n => G.form.embed (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => G.form.embed (Boundary.ends η (n+1) (v n))) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => G.ends_bound (n+1) (v n)) ?_
  simpa only [norm_zero,mul_zero] using h.norm.const_mul (2*Weighted.bondCost η β)

variable {G} {y z : Hs d} {a b : G.form.H}
open Boundary

theorem ProjectsTo.box (h : G.ProjectsTo y a) :
    Tendsto (fun n => G.form.embed (P n y)) atTop (𝓝 a) := by
  simpa only [P_eq] using h 0

theorem ProjectsTo.tail (h : G.ProjectsTo y a) (k : ℕ) :
    Tendsto (fun n => G.form.embed (P (n+k) y - P n y)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,sub_self,map_sub] using
    (h.box.comp (tendsto_add_atTop_nat k)).sub h.box

theorem ProjectsTo.graph (hy : G.ProjectsTo y a) (hz : G.ProjectsTo z b)
    (h : ∀ v ∈ Loc d, ⟪η.Kfun v,y⟫_ℂ = ⟪v,z⟫_ℂ) :
    Tendsto (fun n => G.form.embed (η.Kloc (P (n+1) y))) atTop (𝓝 b) := by
  have h₁ := G.ends_tendsto_zero _ (hy.tail 1)
  have h₂ := G.ends_tendsto_zero _ (hy.tail 2)
  have h₃ := G.erase_tendsto_zero (fun n => (↑(n+1):ℤ)+1) _ h₂
  have h₄ := G.erase_tendsto_zero (fun n => -(↑(n+1):ℤ)-1) _ h₃
  have he : Tendsto (fun n => G.form.embed (P (n+1) z - η.Kloc (P (n+1) y))) atTop
      (𝓝 0) := by
    simp_rw [Boundary.error η h]
    simpa only [map_sub,sub_zero] using h₄.sub h₁
  simpa only [Function.comp_def,map_sub,sub_zero,sub_sub_cancel] using
    (hz.box.comp (tendsto_add_atTop_nat 1)).sub he

/-- Passing to the thermal graph requires convergence of the two
finite sweeps alone. -/
theorem ProjectsTo.generator (hy : G.ProjectsTo y a) (hz : G.ProjectsTo z b)
    (h : ∀ v ∈ Loc d, ⟪η.Kfun v,y⟫_ℂ = ⟪v,z⟫_ℂ) :
    IsGen G.form.U a b :=
  IsGen.of_tendsto G.form.group G.form.dense_gen
    (fun n => G.form.isGen (P (n+1) y)) (hy.box.comp (tendsto_add_atTop_nat 1)) (hy.graph hz h)

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}

theorem Row.generator (A : G.Row R) (hs : SuthGate R η) (v : Loc d) :
    IsGen G.form.U (A.op (G.form.embed v)) (A.op (G.form.embed (η.Kloc v))) :=
  (A.project v).generator (A.project (η.Kloc v)) (fun _ hw => R.inner_K_Trow η hs.telescopes hw v.2)

end GibbsLimit
end Kpz.ThermalTransport
