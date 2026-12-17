import Kpz.ThermalRegister.PhysicalExchange

/-!
# First and second coefficients of the register commutator

Two gate entries at different sites give a commutator of order
`ε t²`. Replacing both entries by their first-order parts leaves
a remainder of order `ε t³`. The same bounds apply when the
first entry comes from the inverse gate.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable {W : Obs d n} {q : One d} {j : Fin n}

namespace ResponsePair
variable {U D : PairM α (Fin d)}


def interaction (d : ℕ) (C : ℝ) := (Fintype.card (Index d):ℝ) * C^2

lemma interaction_nonneg (d : ℕ) (C : ℝ) : 0 ≤ interaction d C := by
  unfold interaction
  positivity

lemma both_sub (i j : Fin n) (F G : Index d → Mat α) :
    both i j F - both i j G = both i j (F-G) := by
  simp only [both,Pi.sub_apply,map_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

omit [Fintype α] [DecidableEq α] in
lemma diagonal_add (W : Obs d n) (q : One d) (i : Fin n) (F G : Index d → Mat α) :
    diagonal W q i F + diagonal W q i G = diagonal W q i (F+G) := by
  simp only [diagonal,Pi.add_apply,smul_add,Finset.sum_add_distrib]

variable [NeZero d] {F : Index d → Mat α}

lemma both_norm (i j : Fin n) (h : ∀ p, ‖F p‖ ≤ a) :
    ‖both i j F‖ ≤ (Fintype.card (Index d):ℝ) * a := by
  have h' (p : Index d) :
      ‖auxHom α _ (F p) * siteHom α _ (loc i (unit p.1) * loc j (unit p.2))‖ ≤ a := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      ((norm_register _).trans (h p)))
    refine (norm_siteHom _ _).trans ((norm_mul_le _ _).trans ?_)
    exact (mul_le_mul ((Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le _ _))
      ((Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le _ _)) (norm_nonneg _) zero_le_one
      |>.trans_eq (one_mul _))
  exact (norm_sum_le_of_le univ fun p _ => h' p).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

lemma diagonal_norm (hp : 0 ≤ W) (hn : ntr W = 1) (q : One d) (i : Fin n)
    (h : ∀ p, ‖F p‖ ≤ a) :
    ‖diagonal W q i F‖ ≤ (Fintype.card (Index d):ℝ) * (‖q‖ * a) := by
  have h' (p : Index d) :
      ‖ntr (W * loc i (unit p.1 * q * unit p.2)) • F p‖ ≤ ‖q‖ * a := by
    rw [norm_smul]
    refine mul_le_mul ?_ (h p) (norm_nonneg _) (norm_nonneg _)
    refine (state_estimate hp hn _).trans ((Kpz.Experiment.norm_loc_op_le _ _).trans ?_)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_eu_le _ _)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_eu_le _ _))))
  exact (norm_sum_le_of_le univ fun p _ => h' p).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

end ResponsePair

open ResponsePair
namespace Expansion

variable (hex : Expansion L ε t C R A)
include hex

lemma inverse_pair (p : Index d) :
    ‖entryBracket (R.Rᴴ-1) (R.R-1) p‖ ≤ ε * (2*C*t) * (2*C*t) := by
  rw [entryBracket,ad_skew,norm_neg]
  exact (hex.shift _ _).acts (hex.reverse _ _).toRegular

lemma main_pair (p : Index d) :
    ‖entryBracket ((t:ℂ) • A) ((t:ℂ) • A) p‖ ≤ ε * (C*t) * (C*t) :=
  (hex.leading _ _).acts (hex.leading _ _).toRegular

lemma shift_error (p : Index d) :
    ‖(entryBracket (R.R-1) (R.R-1) - entryBracket ((t:ℂ) • A) ((t:ℂ) • A) : Index d → Mat α) p‖ ≤
      3 * ε * C^2 * t^3 := by
  let D := (t:ℂ) • A
  have he : (entryBracket (R.R-1) (R.R-1) - entryBracket D D : Index d → Mat α) p =
      entryBracket (R.R-1-D) (R.R-1) p + entryBracket D (R.R-1-D) p := by
    simp only [Pi.sub_apply,entryBracket,map_sub,ad_apply,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add
    ((hex.rest _ _).acts (hex.shift _ _).toRegular)
    ((hex.leading _ _).acts (hex.rest _ _).toRegular)).trans_eq (by ring))

lemma inverse_error (p : Index d) :
    ‖(entryBracket (R.Rᴴ-1) (R.R-1) + entryBracket ((t:ℂ) • A) ((t:ℂ) • A) : Index d → Mat α) p‖ ≤
      3 * ε * C^2 * t^3 := by
  let D := (t:ℂ) • A
  have he : (entryBracket (R.Rᴴ-1) (R.R-1) + entryBracket D D : Index d → Mat α) p =
      -entryBracket (R.R-1) (R.Rᴴ-1+D) p.swap - entryBracket D (R.R-1-D) p := by
    simp only [Pi.add_apply,entryBracket,map_sub,map_add,ad_apply,Matrix.sub_mul,Matrix.mul_sub,
      Prod.fst_swap,Prod.snd_swap]
    abel
  rw [he]
  refine (norm_sub_le ..).trans ((add_le_add (b := ε * (2*C*t) * (C*t^2)) ?_
    ((hex.leading _ _).acts (hex.rest _ _).toRegular)).trans_eq ?_)
  · rw [norm_neg,entryBracket,map_add,show D = (t:ℂ) • A from rfl,map_smul]
    exact (hex.shift _ _).acts (hex.reverse_error _ _).toRegular
  · ring

end Expansion
end Kpz.ThermalRegister.Response

