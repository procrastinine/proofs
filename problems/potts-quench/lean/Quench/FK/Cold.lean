module

public import Quench.FK.Ground
public import Quench.Matrices.PositiveProjection
public import Quench.FK.Envelope

/-!
# The zero-temperature limit on a finite Potts network

Strictly positive site fields give a rank-one limit of the heat
semigroup shifted by its lowest energy. Here the couplings need not
be critical. We also take this limit when a fixed time interval has
already been changed to a different Hamiltonian.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench

open Matrix Filter Topology

namespace Perron

variable {X : Type*} [Fintype X]

theorem projection_product (x : X → ℝ) (A : Matrix X X ℝ) :
    projection x * A * projection x = trace (projection x * A) • projection x := by
  simp only [projection, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul,
    Matrix.vecMul_vecMulVec, Matrix.trace_smul, Matrix.trace_vecMulVec,
    Matrix.vecMulVec_smul, smul_eq_mul, smul_smul]
  rw [dotProduct_comm x (x ᵥ* A)]
  congr 1
  ring

end Perron

namespace FK.Network

variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype E] [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
theorem expectation_shift {d : ℝ} (hd : d ≠ 0) (M F : Matrix (J → C) (J → C) ℝ) :
    expectation (d • M) F = expectation M F := by
  rw [expectation, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hd, expectation]

omit [DecidableEq C] in
theorem expectation_limit {α : Type*} {l : Filter α} {M : α → Matrix (J → C) (J → C) ℝ}
    {D : Matrix (J → C) (J → C) ℝ} (h : Tendsto M l (𝓝 D)) (hp : 0 < trace D)
    (F : Matrix (J → C) (J → C) ℝ) :
    Tendsto (fun x => expectation (M x) F) l (𝓝 (expectation D F)) :=
  (Heat.trace_limit (h.mul_const F)).div (Heat.trace_limit h) hp.ne'

variable [Nonempty C] {A B : Network J E}

theorem rescale (A : Network J E) (E₀ t : ℝ) :
    A.heat C 0 t = Real.exp (-t * E₀) • A.heat C E₀ t := by
  rw [heat_eq, heat_eq, smul_smul, ← Real.exp_add]
  congr 2
  ring

theorem inside_shift (A B : Network J E) (a b β u v : ℝ)
    (F : Matrix (J → C) (J → C) ℝ) :
    inside A B β u v F =
      expectation (A.heat C a u * B.heat C b (β-(u+v)) * A.heat C a v) F := by
  rw [inside, rescale A a u, rescale B b, rescale A a v]
  simp only [Matrix.smul_mul, Matrix.mul_smul, expectation_shift (Real.exp_pos _).ne']

namespace Ground

variable (Ω : Ground B C)

def value (F : Matrix (J → C) (J → C) ℝ) := (Ω.x ⬝ᵥ (F *ᵥ Ω.x)) / (Ω.x ⬝ᵥ Ω.x)

theorem expectation_eq (F : Matrix (J → C) (J → C) ℝ) :
    expectation (Perron.projection Ω.x) F = Ω.value F := by
  rw [expectation, Perron.trace_one Ω.pos, div_one, Perron.projection_trace, value]

theorem heat_limit (hb : ∀ j, 0 < B.field j) :
    Tendsto (B.heat C Ω.energy) atTop (𝓝 (Perron.projection Ω.x)) :=
  Perron.semigroup_limit _ Ω.pos (B.heat_zero Ω.energy) (B.heat_add Ω.energy)
    (fun _ ht => B.heat_nonneg Ω.energy ht) (B.heat_positive hb Ω.energy one_pos)
    Ω.stationary (fun t => by rw [B.heat_symm, Ω.stationary])

theorem gibbs_limit (hb : ∀ j, 0 < B.field j) (F : Matrix (J → C) (J → C) ℝ) :
    Tendsto (fun β => B.gibbs β F) atTop (𝓝 (Ω.value F)) := by
  rw [← Ω.expectation_eq]
  apply (expectation_limit (Ω.heat_limit hb) (by rw [Perron.trace_one Ω.pos]; exact one_pos)
    F).congr
  intro β
  change expectation (B.heat C Ω.energy β) F = expectation (B.heat C 0 β) F
  rw [rescale B Ω.energy, expectation_shift (Real.exp_pos _).ne']

/-- Propagate the pure initial state on the two sides of the measurement. -/
def evolved (A : Network J E) (a u v : ℝ) (F : Matrix (J → C) (J → C) ℝ) :=
  expectation (A.heat C a u * Perron.projection Ω.x * A.heat C a v) F

theorem evolved_eq (A : Network J E) (a u v : ℝ) (F : Matrix (J → C) (J → C) ℝ) :
    Ω.evolved A a u v F =
      let x := A.heat C a u *ᵥ Ω.x
      let y := A.heat C a v *ᵥ Ω.x
      (y ⬝ᵥ (F *ᵥ x)) / (y ⬝ᵥ x) := by
  dsimp only [evolved, expectation]
  rw [Perron.projection, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, A.heat_symm a v,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (inv_ne_zero (Perron.norm_positive Ω.pos).ne'),
    vecMulVec_mul, trace_vecMulVec, trace_vecMulVec, dotProduct_comm,
    ← dotProduct_mulVec, dotProduct_comm (A.heat C a u *ᵥ Ω.x)]

theorem inside_limit (hb : ∀ j, 0 < B.field j) (A : Network J E)
    (a : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (F : Matrix (J → C) (J → C) ℝ) :
    Tendsto (fun β => inside A B β u v F) atTop (𝓝 (Ω.evolved A a u v F)) := by
  have ht : Tendsto (fun β : ℝ => β - (u+v)) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [eventually_ge_atTop (r + (u+v))] with β hβ using le_sub_iff_add_le.mpr hβ
  have he := (Ω.heat_limit hb).comp ht
  have h := (he.const_mul (A.heat C a u)).mul_const (A.heat C a v)
  have hp : 0 < trace (A.heat C a u * Perron.projection Ω.x * A.heat C a v) := by
    rw [trace_mul_cycle, ← heat_add]
    exact Heat.trace_pair_pos (A.heat_nonneg a (add_nonneg hv hu))
      (fun i j => (Perron.projection_positive Ω.pos i j).le)
      (A.heat_diagonal a (add_nonneg hv hu)) (fun i => Perron.projection_positive Ω.pos i i)
  exact (expectation_limit h hp F).congr (fun β => (inside_shift A B a Ω.energy β u v F).symm)

end Ground
end FK.Network

end Quench
