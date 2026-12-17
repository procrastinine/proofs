import Kpz.ThermalPressure.LazyDistance
import Kpz.ThermalRegister.CutImagBlocks
import Kpz.ThermalRegister.CutTrace

/-!
# One-site comparison for the tracial register gap
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

lemma norm_register (η : Bond d) (β : ℝ) (n : ℕ) (Q : Matrix α α ℂ) :
    thermalNorm (splitFree η α n) β (Train.register d Q n) = normalizedHS Q := by
  apply (sq_eq_sq₀ (thermalNorm_nonneg _ _ _) (normalizedHS_nonneg _)).mp
  rw [thermalNorm_sq _ _ _ (splitFree_herm _ _),Train.register,
    gibbs_halves η β (Half.aux false (n+2) (edges n+1) Q).star
      (Half.aux true (n+2) (edges n+1) Q),
    registerMean_star,registerMean_aux,normalizedHS_sq]
  rfl

lemma register_le (T : Train η R) (β : ℝ) (hB : T.B ≤ B) (n : ℕ) (Q : Matrix α α ℂ) :
    T.rms β n (Train.register d Q n) ≤ splitCost η β B * normalizedHS Q := by
  apply (T.split_to_rms β n _).trans
  rw [norm_register]
  exact mul_le_mul_of_nonneg_right (splitCost_mono η β hB) (normalizedHS_nonneg _)

lemma initial_mass (T : Train η R) (β : ℝ) (hB : T.B ≤ B) (Q : Matrix α α ℂ) :
    T.NormBound β (Train.register d Q) (splitCost η β B * normalizedHS Q) :=
  fun _ hε => Eventually.of_forall fun n => (register_le T β hB n Q).trans
    (le_add_of_nonneg_right hε.le)

omit [Nonempty α] in
lemma singleton (η : Bond d) (β : ℝ) (X : Joint α d 1) :
    thermal η β X = normalizedHS X := by
  have hf : free η α 0 = 0 := by
    rw [free,show η.HZ 0 (0+1) = 0 from ?_, map_zero]
    exact Finset.sum_eq_zero (fun i _ => ite_eq_right (by omega))
  change thermalNorm (free η α 0) β X = _
  rw [← thermalNorm_zero (free η α 0) X,hf]
  simp only [thermalNorm,gibbs,partition,ThermalState.weight,neg_zero,smul_zero]

lemma norm_one_site (T : Train η R) (β : ℝ) (hB : T.B ≤ B)
    (i : Fin (edges n+1)) (X : PairM α (Fin d)) :
    normalizedHS X ≤ correctionBound η (β/2)^4 * freeCost η β B * T.rms β n (thA i X) := by
  let f : PairM α (Fin d) →⋆ₐ[ℂ] Joint α d 1 :=
    { thA 0 with map_star' := thA_conjTranspose 0 }
  have hm : pad (edges n+1) i.val (f X) = thA i X := by
    have he {l : ℕ} (j : Fin l) (a b : α) : block a b (thA j X) = loc j (block a b X) := rfl
    change pad (edges n+1) i.val (thA (0:Fin 1) X) = _
    refine ext_blocks fun a b => ?_
    rw [block_pad,he,he,padL_loc (show i.val+1 ≤ edges n+1 by omega) 0 _ i (by simp)]
  have ht := thermal_pad_rev η β (show i.val+(0+1) ≤ edges n+1 by omega) (f X)
  rw [singleton, normalizedHS_hom,hm] at ht
  rw [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (T.rms_to_thermal β hB _ _) (by positivity))

/-- A normalized one-site displacement, measured with a tracial input. -/
def defect (R : Gate α d) (Q : Matrix α α ℂ) :=
  R.Rᴴ * auxHom α (Fin d) Q * R.R - auxHom α (Fin d) Q

omit [Nonempty α] in
lemma register_shift (R : Gate α d) (n : ℕ) (Q : Matrix α α ℂ) :
    advanceCut R n (Train.register d Q n) - Train.register d Q n =
      thA (cutIndex n) (defect R Q) := by
  have hh : advanceJoint α d (edges n) (Train.register d Q n) = Train.register d Q n := by
    rw [Train.register,← thA_aux (cutIndex n),advance_thA,thA_aux,thA_aux]
  rw [advanceCut,hh,turnBy,conjTranspose_conjTranspose,Gate.Rg,defect,
    map_sub,map_mul,map_mul,thA_conjTranspose,thA_aux,Train.register]

def sitePrice (η : Bond d) (β B : ℝ) :=
  splitCost η β B * (correctionBound η (β/2)^4 * freeCost η β B)

lemma sitePrice_pos (η : Bond d) (β B : ℝ) : 0 < sitePrice η β B :=
  mul_pos (splitCost_pos _ _ _) (mul_pos (pow_pos (zero_lt_one.trans_le
    (one_le_correctionBound _ _)) _) (freeCost_pos _ _ _))

lemma register_gap (T : Train η R) (β : ℝ) (hB : T.B ≤ B) (n : ℕ) {Q : Matrix α α ℂ}
    (hD : 0 ≤ D) (hg : normalizedHS Q ≤ D * normalizedHS (defect R Q)) :
    T.rms β n (Train.register d Q n) ≤ sitePrice η β B * D *
      T.rms β n (advanceCut R n (Train.register d Q n) - Train.register d Q n) := by
  rw [register_shift]
  have ht := norm_one_site T β hB (cutIndex n) (defect R Q)
  exact (register_le T β hB n Q).trans ((mul_le_mul_of_nonneg_left (hg.trans
    (mul_le_mul_of_nonneg_left ht hD)) (splitCost_pos _ _ _).le).trans
      (le_of_eq (by unfold sitePrice; ring)))

end HalfLine

end Kpz.ThermalPressure

