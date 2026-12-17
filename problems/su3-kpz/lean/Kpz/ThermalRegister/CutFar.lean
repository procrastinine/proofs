import Kpz.ThermalRegister.CutHalfEnergy
import Kpz.ThermalRegister.CutSlide
import Kpz.ThermalRegister.CutPull

/-!
# Cancelling a distant endpoint in a relative exponential

The same endpoint is added to a cut Hamiltonian and to the split
reference Hamiltonian. Both left ratios are approximated by the same
operator on that half, with an error smaller than any exponential.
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

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

lemma turnBy_norm_eq (hu : Uᴴ * U = 1) (X : Matrix ι ι ℂ) : ‖turnBy U X‖ = ‖X‖ := by
  have hv : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]
  exact le_antisymm (turnBy_norm hu _) ((congrArg norm (turnBy_remove hu X)).symm.le.trans
    (turnBy_norm hv _))

omit [DecidableEq ι] in
lemma turnBy_sub (U X Y : Matrix ι ι ℂ) : turnBy U (X-Y) = turnBy U X - turnBy U Y := by
  rw [turnBy,turnBy,turnBy,Matrix.mul_sub,Matrix.sub_mul]

lemma turnBy_weight (hu : Uᴴ * U = 1) (X : Matrix ι ι ℂ) (β : ℝ) :
    turnBy U (weight X β) = weight (turnBy U X) β :=
  (weight_hom (turnHom U hu).toAlgHom X β).symm

lemma turnBy_relative (hu : Uᴴ * U = 1) (X Y : Matrix ι ι ℂ) (β : ℝ) :
    turnBy U (relative X Y β) = relative (turnBy U X) (turnBy U Y) β := by
  rw [relative,turnBy_mul hu,turnBy_weight hu,turnBy_weight hu,relative]

end
end Auxiliary

namespace Train

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    {T : Train η R} (W : Train η S) (β : ℝ) (b : Bool)

lemma FixedEnds.far_difference (h : T.FixedEnds) {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    let X := eA2 γ (T.C (edges n) b)
    let F := splitFree η (α × γ) n
    let K := eB2 α (W.centre n)
    ‖relative K (K+X) β - relative F (F+X) β‖ ≤
      rapidCost η (-β) T.B W.B q * (1/q)^n := by
  have hx := T.local_term (edges n) b
  have hy := W.local_term (edges n) (!b)
  have hz := (remote_ratio_at η β hq (hx.left γ) (hy.right α) (endpoint_distance b _)
    (endpoint_comm hx.site hy.site)
    (show halfEdges b n ≤ edges n by unfold edges halfEdges; split <;> omega)).2.2
  rw [ratio_first] at hz
  have hh : relative (splitFree η (α × γ) n) (splitFree η (α × γ) n +
      eA2 γ (T.C (edges n) b)) β =
      eA2 γ (ratio η (endSite b (edges n)) 0 (T.C (edges n) b) (-β) (halfEdges b n)) := by
    rw [← eA2_splitFree γ,← map_add,relative,weight_hom,weight_hom,← map_mul,
      ← relative,← h.padded,relative_half]
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  have hu := right_unit (α:=α) (outward_unit (n:=edges n+1) S (!b) (n+2))
  have hc := outward_other S hk (b:=b)
    (show Half b (n+2) (T.C (edges n) b) by rw [← h.padded]; exact padHalf_half _ _ _)
  have hd := outward_other S hk (Half.half_patch b n hx.site η β)
  dsimp only
  rw [hh,← turnBy_norm_eq hu,turnBy_sub,turnBy_relative hu,turnBy_add,centre,
      W.other_separate b hk,turnBy_move (mul_eq_one_comm.mp hu) hc,
      turnBy_move (mul_eq_one_comm.mp hu) hd,
      add_right_comm _ (eB2 α (W.C _ _)) (eA2 γ (T.C _ _))]
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact pow_le_pow_of_le_one (one_div_nonneg.mpr (by linarith))
    ((div_le_iff₀ (by linarith : 0 < q)).mpr (by linarith))
    (by unfold halfEdges; split <;> omega)

end Train
end Kpz.ThermalTransport
