import Kpz.ThermalRegister.Rising
import Kpz.ThermalCurrent.VertexQuadraticScaled
import Kpz.ThermalCurrent.VertexNorm

/-!
# All commutator orders for a quadratic gate

Measure derivatives using T and J/s. On the two normalized couplings
the action of these derivatives is either linear or cubic, with
fixed coefficients on the physical spin space. The increase of
radius in the derivative estimate pays for the two extra factors
even in the cubic case.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

/-- Infinitesimal generators for estimating a sparse sweep. -/
def directions (τ : Type) [Fintype τ] [DecidableEq τ] (i : Bool × Fin N) :
    Mat (α × τ) := auxHom α τ ((s:ℂ) • P.letter i.1 i.2)

lemma directions_herm (i : Bool × Fin N) :
    (P.directions τ i)ᴴ = P.directions τ i := by
  rcases i with ⟨i,a⟩
  cases i <;> simp [directions,letter,conjTranspose_auxHom,P.hermT,P.hermJ]

def baseRadius (V : Rep G (Fin d)) (h : ℝ) := 1 + 2*‖V.T‖*(1 + 2*(size h)^2)

lemma baseRadius_one (V : Rep G (Fin d)) (h : ℝ) : 1 ≤ baseRadius V h :=
  le_add_of_nonneg_right (by positivity)

lemma baseRadius_pos (V : Rep G (Fin d)) (h : ℝ) : 0 < baseRadius V h :=
  lt_of_lt_of_le zero_lt_one (baseRadius_one V h)

variable [NeZero d] [Nonempty α]

lemma size_one (hh : 0 < h) : 1 ≤ size h := by unfold size; nlinarith

private lemma even_rising (hs : 1 ≤ s)
    (hw : Rising (P.directions (Fin d)) (2*baseRadius V h) n
      (baseRadius V h) (size h) (P.scaled false)) :
    Rising (P.directions (Fin d)) (2*baseRadius V h) n
      (2*baseRadius V h) (2*(size h)^2) P.even := by
  let Z := (1/2:ℂ) • (P.scaled false * P.scaled false)
  have hZ : Rising (P.directions (Fin d)) (2*baseRadius V h) n
      (2*baseRadius V h) ((size h)^2/2) Z := by
    refine ((hw.mul hw).smul (1/2)).mono (by linarith) ?_
    rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
    exact le_of_eq (by ring)
  have hC : Rising (P.directions (Fin d)) (2*baseRadius V h) n
      (2*baseRadius V h) (size h+(size h)^2/2) (P.even+Z) := by
    refine Rising.constant _ hw.rate hw.rate
      ((norm_add_le ..).trans (add_le_add (P.norm_even hs) hZ.norm)) ?_
    intro i
    unfold Z
    rw [P.even_eq,sub_add_cancel]
    exact ((Commute.one_right _).smul_right _).smul_right _
  simpa only [add_sub_cancel_right] using (hC.sub hZ).mono le_rfl
    (show size h+(size h)^2/2+(size h)^2/2 ≤ 2*(size h)^2 by nlinarith [size_one P.pos])

private lemma scaled_rising (hs : 1 ≤ s) (n : ℕ) (i : Bool) :
    Rising (P.directions (Fin d)) (2*baseRadius V h) n (baseRadius V h) (size h)
      (P.scaled i) := by
  have hd := baseRadius_pos V h
  have hb := size_pos P.pos
  induction n generalizing i with
  | zero => exact ⟨by positivity,hd.le,P.norm_scaled hs i⟩
  | succ n ih =>
    refine ⟨⟨by positivity,hd.le,P.norm_scaled hs i⟩,?_⟩
    rintro ⟨j,a⟩
    have ho : ‖siteR (ι:=α) V a‖ ≤ ‖V.T‖ := (norm_siteHom α _).trans (norm_le_pi_norm _ _)
    have hV := Rising.constant (n:=n) (P.directions (Fin d)) (ih i).rate
      (le_refl (0:ℝ)) ho (fun _ => aux_site_comm _ _)
    change Rising _ _ _ _ _ (adM (auxHom α (Fin d) ((s:ℂ) • P.letter j a)) _)
    rw [map_smul,ad_smul_left,ad_skew,smul_neg,P.scaled_action]
    split
    · have he := P.even_rising hs (ih false)
      have hm := hV.ad (ih false)
      rw [neg_smul,neg_neg]
      refine (((he.mul hm).add ((hm.mul he).mono (by linarith) le_rfl)).smul (1/2)).mono
        (by linarith) ?_
      rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
      unfold baseRadius
      nlinarith [mul_nonneg (norm_nonneg V.T) hb.le]
    · rw [← neg_one_smul ℂ]
      refine ((hV.ad (ih _)).smul (-1)).mono (by linarith) ?_
      rw [show ‖(-1:ℂ)‖ = 1 by norm_num,one_mul]
      apply mul_le_mul_of_nonneg_right _ hb.le
      unfold baseRadius
      nlinarith [mul_nonneg (norm_nonneg V.T) (sq_nonneg (size h))]

theorem growth_scaled (hs : 1 ≤ s) (i : Bool) :
    Growth (P.directions (Fin d)) (2*baseRadius V h) (baseRadius V h) (size h) (P.scaled i) :=
  fun n => P.scaled_rising hs n i

theorem growth_even (hs : 1 ≤ s) :
    Growth (P.directions (Fin d)) (2*baseRadius V h) (2*baseRadius V h)
      (2*(size h)^2) P.even :=
  fun n => P.even_rising hs (P.scaled_rising hs n false)

end Kpz.ThermalCurrent.Quadratic

