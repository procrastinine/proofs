module

public import Quench.Potts.Columns.ArcSource
public import Quench.Kubo.ArcLimit

/-!
# The real segment and the analytic family use the same microscopic matrices
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

open Kubo NormedSpace Protocol
open scoped Matrix.Norms.Operator
variable [Nonempty C] {s r F M : ℝ} {u g h : Fin n → C → ℝ}

def base (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (β : ℝ) :=
  embed (Fin n → C) (β • G (finRotate n))

def bias (β : ℝ) (g : Fin n → C → ℝ) :=
  embed X (β • G (finRotate n) + spinField g)

def detector (u : Fin n → C → ℝ) := embed X (probe u)

omit [Nonempty C] in
theorem base_hermitian (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (β : ℝ) :
    (base C n β).IsHermitian := by
  rw [base,G,map_smul,map_sub,map_smul,map_one]
  have hh : (embed (Fin n → C) (H (finRotate n))).IsHermitian := H_conjTranspose _ _
  exact ((isHermitian_one.smul (by rfl)).sub hh).smul (by rfl)

omit [Nonempty C] in
theorem bias_hermitian (β : ℝ) (g : Fin n → C → ℝ) : (bias β g).IsHermitian := by
  rw [bias,map_add,source_matrix]
  exact (base_hermitian _ _ _).add (diagonal_hermitian _)

omit [Nonempty C] in
theorem mass_base (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) (β : ℝ) :
    massTrace (base C n β) = ring C 2 β n := by
  rw [massTrace,base,← embed_exp,embed_trace,Complex.ofReal_re,bare_eq]
  rfl

theorem arc_reading (β : ℝ) (u g : Fin n → C → ℝ) (r s : ℝ) :
    arcRatio (base C n β) (bias β g) (detector u) r s =
      (blockMean ((r+s)*β) ((1-2*r)*β) ((r-s)*β) (1-2*r) u g : ℂ) := by
  rw [arcRatio,arc_real,blockMean,traceBlock,
    show (r+s)*β+((1-2*r)*β+(r-s)*β) = β by ring,mass_base,base,bias,detector,
    ← map_smul,← map_smul,← map_smul,← embed_exp,← embed_exp,← embed_exp,
    ← map_mul,← map_mul,← map_mul,embed_trace,Complex.ofReal_div]
  simp only [segment,smul_add,smul_smul,zero_smul,add_zero]

omit [Nonempty C] in
theorem bias_factor (β : ℝ) (hM : 0 < M) (hg : ∀ x, |source g x| ≤ M) :
    TraceBound (toEuclideanLin (bias β g-base C n β)) 0 M := by
  rw [bias,base,map_add,add_sub_cancel_left,source_matrix]
  exact real_factor hM hg

omit [Nonempty C] in
theorem bias_diff (β : ℝ) (hM : 0 < M) (hg : ∀ x, |source g x-source h x| ≤ M) :
    TraceBound (toEuclideanLin (bias β g-bias β h)) 0 M := by
  rw [bias,bias,← map_sub,add_sub_add_left_eq_sub,source_matrix,source_matrix,
    Matrix.diagonal_sub]
  exact real_factor hM hg

omit [Nonempty C] in
theorem detector_factor (hF : 0 < F) (hu : ∀ x : X, |∏ i, u i (x i)| ≤ F) :
    TraceBound (toEuclideanLin (detector u)) 0 F := real_factor hF hu

def signal (β : ℝ) (u g : Fin n → C → ℝ) (t : ℝ) :=
  freeReading (base C n β) (bias β g) (detector u) (Complex.I*t)

end Quench.Potts.Spatial.Arcs
end
