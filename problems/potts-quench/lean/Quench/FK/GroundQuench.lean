module

public import Quench.FK.Cold

/-!
# Monotone relaxation in a pure ground-state preparation

Let the initial state be the positive ground vector of one Potts
Hamiltonian. Evolve it on both sides of a measurement with another
Hamiltonian with stronger exchange and weaker fields. The normalized
measurement increases from the initial value to the new ground-state
value. The two imaginary times can grow independently.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Network.Ground

open Matrix Filter Topology Set

variable {E J C : Type*} [Fintype E] [Fintype J] [DecidableEq J]
  [Fintype C] [DecidableEq C] [Nonempty C]
  {A B : Network J E} (Ω : Ground B C) (Ψ : Ground A C)
  {F X : Matrix (J → C) (J → C) ℝ}

theorem initial (A : Network J E) (a : ℝ) (F : Matrix (J → C) (J → C) ℝ) :
    Ω.evolved A a 0 0 F = Ω.value F := by
  rw [evolved, heat_zero, Matrix.one_mul, Matrix.mul_one, Ω.expectation_eq]

theorem evolved_mono (hb : ∀ j, 0 < B.field j) (a : ℝ)
    (h : Oriented (B.H C - A.H C)) (hf : Oriented F)
    {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ u') (hv' : v ≤ v') :
    Ω.evolved A a u v F ≤ Ω.evolved A a u' v' F := by
  apply le_of_tendsto_of_tendsto (Ω.inside_limit hb A a hu hv F)
    (Ω.inside_limit hb A a (hu.trans hu') (hv.trans hv') F)
  filter_upwards [eventually_ge_atTop (u'+v')] with β hβ using
    inside_mono h hf hu hv hu' hv' hβ

theorem evolved_control (hb : ∀ j, 0 < B.field j) (a : ℝ)
    (h : Oriented (B.H C - A.H C)) (hf : Controls X F)
    {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ u') (hv' : v ≤ v') :
    |Ω.evolved A a u' v' F - Ω.evolved A a u v F| ≤
      Ω.evolved A a u' v' X - Ω.evolved A a u v X := by
  have h₁ := Ω.inside_limit hb A a hu hv
  have h₂ := Ω.inside_limit hb A a (hu.trans hu') (hv.trans hv')
  apply le_of_tendsto_of_tendsto ((h₂ F).sub (h₁ F)).abs ((h₂ X).sub (h₁ X))
  filter_upwards [eventually_ge_atTop (u'+v')] with β hβ using
    inside_control h hf hu hv hu' hv' hβ

theorem evolved_bounds (ha : ∀ j, 0 < A.field j) (hb : ∀ j, 0 < B.field j)
    (a : ℝ) (h : Oriented (B.H C - A.H C)) (hf : Oriented F)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Ω.value F ≤ Ω.evolved A a u v F ∧ Ω.evolved A a u v F ≤ Ψ.value F := by
  have hi := Ω.inside_limit hb A a hu hv F
  constructor
  · refine le_of_tendsto_of_tendsto (Ω.gibbs_limit hb F) hi ?_
    filter_upwards [eventually_ge_atTop (u+v)] with β hβ using (inside_bounds h hf hu hv hβ).1
  · refine le_of_tendsto_of_tendsto hi (Ψ.gibbs_limit ha F) ?_
    filter_upwards [eventually_ge_atTop (u+v)] with β hβ using (inside_bounds h hf hu hv hβ).2

theorem ground_comparison (ha : ∀ j, 0 < A.field j) (hb : ∀ j, 0 < B.field j)
    (h : Oriented (B.H C - A.H C)) (hf : Oriented F) :
    Ω.value F ≤ Ψ.value F :=
  (Ω.evolved_bounds Ψ ha hb 0 h hf le_rfl le_rfl).1.trans
    (Ω.evolved_bounds Ψ ha hb 0 h hf le_rfl le_rfl).2

theorem overlap : 0 < trace (Perron.projection Ψ.x * Perron.projection Ω.x) :=
  Heat.trace_pair_pos (fun i j => (Perron.projection_positive Ψ.pos i j).le)
    (fun i j => (Perron.projection_positive Ω.pos i j).le)
    (fun i => Perron.projection_positive Ψ.pos i i) (fun i => Perron.projection_positive Ω.pos i i)

theorem evolved_limit {α : Type*} {l : Filter α} {u v : α → ℝ}
    (ha : ∀ j, 0 < A.field j) (hu : Tendsto u l atTop) (hv : Tendsto v l atTop)
    (F : Matrix (J → C) (J → C) ℝ) :
    Tendsto (fun s => Ω.evolved A Ψ.energy (u s) (v s) F) l (𝓝 (Ψ.value F)) := by
  have h₁ := ((Ψ.heat_limit ha).comp hu).mul_const (Perron.projection Ω.x)
  have h₂ := h₁.mul ((Ψ.heat_limit ha).comp hv)
  rw [Perron.projection_product] at h₂
  have hp : 0 < trace ((trace (Perron.projection Ψ.x * Perron.projection Ω.x)) •
      Perron.projection Ψ.x) := by
    rw [trace_smul, smul_eq_mul, Perron.trace_one Ψ.pos, mul_one]
    exact Ω.overlap Ψ
  have h := expectation_limit h₂ hp F
  rw [expectation_shift (Ω.overlap Ψ).ne', Ψ.expectation_eq] at h
  exact h

/-- Symmetric evolution of a pure state, with normalization at time t. -/
def profile (F : Matrix (J → C) (J → C) ℝ) (t : ℝ) := Ω.evolved A Ψ.energy t t F

theorem profile_formula (F : Matrix (J → C) (J → C) ℝ) (t : ℝ) :
    Ω.profile Ψ F t =
      let v := A.heat C Ψ.energy t *ᵥ Ω.x
      (v ⬝ᵥ (F *ᵥ v)) / (v ⬝ᵥ v) := Ω.evolved_eq _ _ _ _ _

theorem relaxation (ha : ∀ j, 0 < A.field j) (hb : ∀ j, 0 < B.field j)
    (h : Oriented (B.H C - A.H C)) (hf : Oriented F) :
    Ω.profile Ψ F 0 = Ω.value F ∧ MonotoneOn (Ω.profile Ψ F) (Ici 0) ∧
    Tendsto (Ω.profile Ψ F) atTop (𝓝 (Ψ.value F)) := by
  refine ⟨Ω.initial _ _ _, ?_, Ω.evolved_limit Ψ ha tendsto_id tendsto_id F⟩
  exact fun _ hs _ _ hst => Ω.evolved_mono hb Ψ.energy h hf hs hs hst hst

end Quench.FK.Network.Ground
