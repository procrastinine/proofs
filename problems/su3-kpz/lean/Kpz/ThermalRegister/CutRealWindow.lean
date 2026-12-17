import Kpz.ThermalRegister.CutPrimitiveWindow
import Kpz.ThermalState.RealWindow

/-!
# Centered open intervals for real time

Using the same support radius for both signs of time is useful
when the two-site input belongs to a translation packet. Replacing
the finite Hamiltonians by their negatives preserves every layer bound.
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

open Kpz.Singlet

lemma real_tail_abs {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {K : ℝ}
    (h : Layers H A K) (hh : ∀ r, (H r)ᴴ = H r) (hk : 0 < K)
    {r : ℕ} (hr : r ≤ n) (t : ℝ) :
    ‖evo (H n) t A - evo (H r) t A‖ ≤ ‖A‖ * (1/2:ℝ)^r * Real.exp (2*K*|t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact h.real_tail hh hk hr ht
  have hn : Layers (fun j => -H j) A K := by
    constructor
    · intro j
      rw [neg_sub_neg,norm_sub_rev]
      exact h.step j
    · intro j
      rw [neg_sub_neg,← neg_sub]
      exact (h.outer j).neg_left
    · intro j
      rw [neg_sub_neg,← neg_sub]
      exact (h.inner j).neg_left.neg_right
  have he (X : Matrix ι ι ℂ) : evo (-X) (-t) A = evo X t A := by
    simp only [evo,expI,smul_neg,neg_smul,neg_neg]
  rw [abs_of_nonpos ht]
  simpa only [he] using hn.real_tail (fun j => by rw [conjTranspose_neg,hh]) hk hr (neg_nonneg.mpr ht)

variable [NeZero d] (η : Bond d) (J : Obs d 2) {r : ℕ} {t K : ℝ}

lemma centralPair_at (n : ℕ) :
    SupportedAt (centreSite n) 1 (centralPair J (n+1)) := by
  intro i hi
  by_cases hl : i.val < n+1
  · exact pad_after J i hl
  refine pad_before J i ?_
  simp only [offset,centreSite] at hi
  omega

def realMatrix (r : ℕ) (t : ℝ) : Obs d (2*r+1) :=
  evo (η.HZ 0 (2*r+1)) t (centralPair J r)

def realBox (r : ℕ) (t : ℝ) : Loc d := boxVector r (realMatrix η J r t)

lemma inBox_real (hr : 1 ≤ r) (hrn : r ≤ n+1) (t : ℝ) :
    inBox n 0 (realBox η J r t) =
      evo (nearH η (centreSite n) r) t (centralPair J (n+1)) := by
  rw [realBox,inBox_vector _ hrn,realMatrix,pad_evo (by unfold edges; omega),
    centralPair_pad J hr hrn,central_energy η hrn]

lemma real_error (hk : 0 < K) (hc : 4 * ‖η.h‖ ≤ K) (hrn : r ≤ n)
    (ht : (2*K / Real.log (3/2))*|t| ≤ r) :
    ‖evo (chainH η n) t (inBox n 0 (pairVector J)) - inBox n 0 (realBox η J (r+1) t)‖ ≤
      ‖J‖ * (3/4:ℝ)^r := by
  have he := real_tail_abs ((centralPair_at J n).layers hc)
    (fun _ => bondEnergy_herm η _) hk hrn t
  rw [show 1+n=n+1 by omega,show 1+r=r+1 by omega,central_full,mul_assoc] at he
  rw [inBox_real η J (Nat.succ_pos r) (by omega),← centralPair_box J (Nat.succ_pos n),
    inBox_zero,boxMatrix_vector]
  exact he.trans (mul_le_mul (centralPair_bound J (Nat.succ_pos n))
    (cone_decay ht) (by positivity) (norm_nonneg _))

end Auxiliary
end Kpz.ThermalTransport
