module

public import Quench.FK.MatrixMixing
public import Quench.FK.Products
public import Quench.FK.Cold

/-!
# Collective spin comparison along a changing quantum evolution

On either arc we may use a product of heat kernels with independent
ferromagnetic couplings. Taking the cold limit on one arc gives the
same comparison with the projection on the ground state.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix Potts Filter Topology

variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {L R : Matrix (J → C) (J → C) ℝ} {σ : C → ℝ}

namespace SpinControl

theorem scale (h : SpinControl σ L R) (d e : ℝ) : SpinControl σ (d • L) (e • R) := by
  have he (F G : Matrix (J → C) (J → C) ℝ) :
      bracket (d • L) (e • R) F G = d * e * bracket L R F G := by
    simp only [bracket, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  refine ⟨by rw [he, h.left, mul_zero], by rw [he, h.right, mul_zero], ?_⟩
  intro f g A B ha hb hf hg
  rw [fluctuation_scale, fluctuation_scale, abs_mul, abs_of_nonneg (sq_nonneg _),
    mul_left_comm (spinVariance σ), mul_left_comm (_ * A * B)]
  exact mul_le_mul_of_nonneg_left (h.bound ha hb hf hg) (sq_nonneg _)

theorem limit {α : Type*} {l : Filter α} [NeBot l]
    {A B : α → Matrix (J → C) (J → C) ℝ}
    (hA : Tendsto A l (𝓝 L)) (hB : Tendsto B l (𝓝 R))
    (h : ∀ᶠ i in l, SpinControl σ (A i) (B i)) : SpinControl σ L R := by
  refine ⟨?_,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (bracket_limit hA hB _ _)
      tendsto_const_nhds (h.mono fun _ hi => hi.left)
  · exact tendsto_nhds_unique_of_eventuallyEq (bracket_limit hA hB _ _)
      tendsto_const_nhds (h.mono fun _ hi => hi.right)
  intro f g F G hf hg hf' hg'
  exact le_of_tendsto_of_tendsto ((fluctuation_limit hA hB _ _).abs.const_mul _)
    ((fluctuation_limit hA hB _ _).const_mul _)
    (h.mono fun _ hi => hi.bound hf hg hf' hg')

end SpinControl

namespace Network

variable [Fintype E] [Nonempty C]

theorem DiscretePair.control (h : DiscretePair E L R)
    (hq : 2 ≤ q C) (hσ : ∑ a, σ a = 0) : SpinControl σ L R := by
  classical
  obtain ⟨n,p,z,d,e,rfl,rfl⟩ := h
  exact ((path_represents (C := C) ![p,z]).control rfl hq hσ).scale d e

theorem PairLimit.control (h : PairLimit E L R)
    (hq : 2 ≤ q C) (hσ : ∑ a, σ a = 0) : SpinControl σ L R := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  exact SpinControl.limit ha hb (Eventually.of_forall fun n => (hp n).control hq hσ)

theorem Evolution.control (h : Evolution E L) (g : Evolution E R)
    (hq : 2 ≤ q C) (hσ : ∑ a, σ a = 0) : SpinControl σ L R := by
  simpa only [mul_one, one_mul] using (h.left.mul g.right).control hq hσ

namespace Ground

variable {P : Network J E} (Ω : Ground P C)

theorem control (hp : ∀ j, 0 < P.field j) (h : Evolution E R)
    (hq : 2 ≤ q C) (hσ : ∑ a, σ a = 0) :
    SpinControl σ (Perron.projection Ω.x) R := by
  apply SpinControl.limit (Ω.heat_limit hp) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (Evolution.single P Ω.energy ht).control h hq hσ

theorem heat_control (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q C) (hσ : ∑ a, σ a = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    SpinControl σ (Perron.projection Ω.x) (P.heat C Ω.energy t) :=
  Ω.control hp (.single P Ω.energy ht) hq hσ

end Ground

end Network

end Quench.FK
