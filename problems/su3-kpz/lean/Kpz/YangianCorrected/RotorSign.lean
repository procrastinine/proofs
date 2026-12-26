import Kpz.YangianCorrected.RotorFit
import Kpz.YangianCorrected.RotorObserve

/-!
# A second register for the central sign

A flip of two states on each doublet gives an exact rotation with zero
error parameter. Combining it with a rotor leaves all products of two
entries unchanged. On a window of one parity it acts on the second
register alone.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor
open Pencil

def flip : Mat (Fin 2) := !![0,1;1,0]

theorem flip_star : flipᴴ = flip := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip]

theorem flip_sq : flip*flip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip,Matrix.mul_apply,Fin.sum_univ_two]

theorem flip_pow (n : ℕ) : flip^n = if Even n then 1 else flip := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih]
    by_cases h : Even n <;> simp [h,Nat.even_add_one,flip_sq]

theorem flip_pow_star (n : ℕ) : (flip^n)ᴴ = flip^n := by rw [conjTranspose_pow,flip_star]

theorem flip_pow_unit (n : ℕ) : flip^n*flip^n = 1 := by
  rw [flip_pow]
  split <;> simp [flip_sq]

theorem flip_pow_norm (n : ℕ) : ‖flip^n‖ ≤ 1 :=
  norm_of_unit (by rw [flip_pow_star,flip_pow_unit])

def flipSeries (n : ℕ) : Block (Mat (Fin 2)) := if n = 0 then Fundamental.scalar flip else 0

theorem flip_value (v : ℂ) : value flipSeries 0 v = Fundamental.scalar flip := by simp [value,flipSeries]

def sign (K : ℝ) : Rotor (Fin 2) K 0 where
  degree := 0
  coefficient := flipSeries
  scale _ := 1
  decay n := by
    by_cases hn : n = 0
    · subst n
      simp only [flipSeries,↓reduceIte,flatten_scalar,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
      exact (Probe.aux_bound _).trans (norm_of_unit (by rw [flip_star,flip_sq]))
    · simp [flipSeries,hn]
  unit := by
    simp only [flipSeries,↓reduceIte,flatten_scalar,conjTranspose_auxHom,flip_star,← map_mul,flip_sq,map_one]
  exchange v w i j k l := by
    rw [flip_value,flip_value,sub_self,smul_zero]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Fundamental.scalar,Ring.lie_def]
  crossing w := by rw [flip_value,flip_value,sharp_scalar,← scalar_product,flip_sq,scalar_one,one_smul]
  scale_near w := by simp
  commutator := by simp [flipSeries,flatten_scalar,thA_aux]

theorem sign_at (K : ℝ) (w : ℂ) : (sign K).at' w = Fundamental.scalar flip := flip_value w

variable {K δ : ℝ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

def doubled (G : Rotor α K δ) (hδ : 0 ≤ δ) : Rotor (α × Fin 2) K δ :=
  (add_zero δ) ▸ G.combine (sign K) hδ le_rfl

theorem doubled_at (G : Rotor α K δ) (hδ : 0 ≤ δ) (w : ℂ) (i j : Fin 2) :
    (G.doubled hδ).at' w i j = G.at' w i j ⊗ₖ flip := by
  have cast_at {u v : ℝ} (D : Rotor (α × Fin 2) K u) (e : u = v) :
      (e ▸ D : Rotor (α × Fin 2) K v).at' w = D.at' w := by subst v; rfl
  have hu : (G.doubled hδ).at' w = (G.at' w).map (auxStar α (Fin 2))*((sign K).at' w).map (siteStar α (Fin 2)) := by
    rw [doubled,cast_at,← lift_at,← lift_at]
    exact value_multiply _ _ _ _ _
  rw [hu,sign_at]
  have hs : (Fundamental.scalar flip).map (siteStar α (Fin 2)) = Fundamental.scalar (siteHom α _ flip) := by
    ext1 k l
    fin_cases k <;> fin_cases l <;> simp [Fundamental.scalar] <;> rfl
  rw [hs,mul_scalar,Matrix.map_apply]
  change (G.at' w i j ⊗ₖ (1:Mat (Fin 2)))*((1:Mat α) ⊗ₖ flip) = _
  rw [← mul_kronecker_mul,mul_one,one_mul]

end Rotor
end Kpz.Yangian.Corrected
