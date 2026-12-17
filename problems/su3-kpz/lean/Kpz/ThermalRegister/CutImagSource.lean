import Kpz.ThermalRegister.CutImagLayers
import Kpz.ThermalRegister.CutBoxInsertion
import Kpz.ThermalRegister.CutWeightedMean
import Kpz.ThermalTransport.StackLimit

/-!
# Imaginary time for a two-site source

A two-site matrix centered at the physical cut is evolved in finite
open intervals. Identifying the embedded smaller evolution with the
corresponding truncation in a larger interval gives uniform control of
every weighted mean with weight bounded by one.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] (η : Bond d) (β : ℝ) (J : Obs d 2) {r : ℕ} {q : ℝ} {w : ℝ → ℂ}

def centralPair (r : ℕ) := padL d 0 (2*r+1) r 2 J

def sourceMatrix (w : ℝ → ℂ) (r : ℕ) :=
  weightedMean w (η.HZ 0 (2*r+1)) β (centralPair J r)

def sourceBox (w : ℝ → ℂ) (r : ℕ) : Loc d :=
  boxVector r (sourceMatrix η β J w r)

def sourcePrice (q : ℝ) :=
  ‖J‖ * Real.exp (2 * (|β| * (2 * ‖η.h‖)) +
    q * (4 * |β| * ‖η.h‖) * Real.exp (4 * |β| * ‖η.h‖)) * q

lemma sourcePrice_nonneg (hq : 0 ≤ q) : 0 ≤ sourcePrice η β J q := by
  unfold sourcePrice
  positivity

lemma centralPair_bound (hr : 1 ≤ r) : ‖centralPair J r‖ ≤ ‖J‖ :=
  Experiment.norm_padL_le (by omega) _ _

lemma centralPair_middle [Nonempty α] (n : ℕ) :
    Middle n 1 (siteHom α (Cfg d (edges n+1)) (centralPair J (n+1))) := by
  intro b j hj
  apply comm_siteHom_of
  exact comm_padL (by unfold edges; omega) 0 J j
    (by cases b <;> simp at hj <;> omega)
    (by cases b <;> simp at hj <;> omega)

lemma centralPair_pad (hr : 1 ≤ r) (hrn : r ≤ n+1) :
    padL d 0 (edges n+1) (n+1-r) (2*r+1) (centralPair J r) =
      centralPair J (n+1) := by
  rw [centralPair,pad_nested (by unfold edges; omega) (by omega),Nat.sub_add_cancel hrn]
  rfl

lemma inBox_vector (A : Obs d (2*r+1)) (hr : r ≤ n+1) :
    inBox n 0 (boxVector r A) = padL d 0 (edges n+1) (n+1-r) (2*r+1) A := by
  rw [← Bond.padL_shift 0 (0-((n:ℤ)+1)),padL_apply]
  rw [show 0+(0-((n:ℤ)+1))+((n+1-r:ℕ):ℤ) = -(r:ℤ) by omega]
  rfl

lemma embed_source (hw : UnitWeight w) (hr : 1 ≤ r) (hrn : r ≤ n+1) :
    inBox n 0 (sourceBox η β J w r) =
      weightedMean w (nearH η (centreSite n) r) β (centralPair J (n+1)) := by
  rw [sourceBox,inBox_vector _ hrn,sourceMatrix,central_energy η hrn,← centralPair_pad J hr hrn]
  exact hw.hom (Experiment.padStar (d:=d) (show n+1-r+(2*r+1) ≤ edges n+1 by unfold edges; omega) 0).toAlgHom _ _ _

lemma source_step {t : ℝ} (ht : |t| ≤ |β|) (hq : 2 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ n+1) :
    ‖imaginary (chainH η n) t (centralPair J (n+1)) -
      imaginary (nearH η (centreSite n) r) t (centralPair J (n+1))‖ ≤
      sourcePrice η β J q * (1/q)^r := by
  have ha := centralPair_middle (α:=Unit) J n
  have hz : Middle n 1 (0 : Joint Unit d (edges n+1)) := by
    intro _ _ _ _ _
    rw [Matrix.mul_zero,Matrix.zero_mul]
  have he := (ha.layers_with η β hz ht).scaled_tail hq
    (show r-1 ≤ n by omega)
  have h₀ : ‖t • patch η (centreSite n) (0 : Joint Unit d (edges n+1)) (1+0)‖ ≤
      |β| * (2*‖η.h‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul ht ?_ (norm_nonneg _) (abs_nonneg _)
    simpa using patch_size η (show ‖(0 : Joint Unit d (edges n+1))‖ ≤ 0 from norm_zero.le) 1
  have hb := centralPair_bound J (Nat.succ_pos n)
  have hf (U : Obs d (edges n+1)) : ‖siteHom Unit _ U‖ = ‖U‖ :=
    le_antisymm (norm_siteHom _ _) (by simpa only [Gate.ptrA_siteHomG] using norm_ptrA (siteHom Unit _ U))
  rw [show 1+n=n+1 by omega,show 1+(r-1)=r by omega,imaginary_scale,imaginary_scale] at he
  simp only [patch,add_zero,central_full,← imaginary_hom,← map_sub,hf] at he
  have hp : 0 < q := by linarith
  refine he.trans ?_
  rw [show r=(r-1)+1 by omega]
  simp only [Nat.add_sub_cancel,pow_succ,sourcePrice]
  rw [mul_assoc _ q,show q * ((1/q)^(r-1) * (1/q))=(1/q)^(r-1) by field_simp]
  simp only [patch,add_zero] at h₀
  gcongr

end Auxiliary
end Kpz.ThermalTransport
