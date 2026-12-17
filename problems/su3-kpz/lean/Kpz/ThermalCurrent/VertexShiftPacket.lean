import Kpz.ThermalCurrent.VertexShiftPhysical

/-!
# Passing a finite wave estimate to the physical thermal space
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {A Y : CutSeries α d} {D M : ℝ} {b : Bool}


variable {G : GibbsLimit η β} {x : G.form.H}

def advanceHom (R : Gate α d) (n : ℕ) :
    Joint α d (edges n+1) →⋆ₐ[ℂ] Joint α d (edges n+1) :=
  (turnHom (R.Rg (cutIndex n))ᴴ (by
    rw [conjTranspose_conjTranspose,(R.Rg_unitary _).2])).comp
    (advanceJoint α d (edges n)).toStarAlgHom

lemma DevBound.next (h : U.DevBound β A M) (hu : U.FixedEnds) (ha : LocalCut A) :
    U.DevBound β (nextCut R A) M :=
  h.transfer (advanceHom R) (fun hx hm => hm.shift hu hx true 1) ha

lemma Approximates.next (h : U.Approximates G A x D) (hu : U.FixedEnds)
    (ha : LocalCut A) : U.Approximates G (nextCut R A) (G.form.T 1 x) D := by
  apply Approximates.of_dense
  intro ε hε
  obtain ⟨v,hv,hh⟩ := h.dense hε
  refine ⟨translate 1 v,?_,?_⟩
  · rwa [← G.form.T_embed,← map_sub,LinearIsometry.norm_map]
  have hp : U.DevBound β (nextCut R A - nextCut R (physicalLeft R v)) (D+ε) := by
    have hm := hh.next hu (ha.sub (physicalLeft_site R v))
    exact (show advanceLinear R (A - physicalLeft R v) =
      nextCut R A - nextCut R (physicalLeft R v) from map_sub _ _ _) ▸
        (show U.DevBound β (advanceLinear R (A - physicalLeft R v)) (D+ε) from hm)
  intro δ hδ
  filter_upwards [hp δ hδ,advance_physical R v] with n hn he
  simpa only [Pi.sub_apply,he] using hn

lemma Approximates.shift (h : U.Approximates G A x D) (hu : U.FixedEnds)
    (ha : LocalCut A) (j : ℕ) : U.Approximates G (shiftCut R A j) (G.form.T j x) D := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,G.form.T_zero]
    exact h
  | succ j ih =>
    have ht := ih.next hu (ha.shift true R j)
    rw [G.form.T_add,add_comm] at ht
    rw [Nat.cast_succ,shiftCut,shiftSide_succ]
    exact ht

lemma Approximates.wave (h : U.Approximates G A x D) (hu : U.FixedEnds)
    (ha : LocalCut A) (k : ℝ) (N : ℕ) :
    U.Approximates G (waveCut R A k N)
      (∑ j ∈ Finset.range N, ph k j • G.form.T j x) (N*D) := by
  have ht := Approximates.sum (Finset.range N)
    (fun j _ => (h.shift hu ha j).smul (ph k j))
  have he : (∑ j ∈ Finset.range N, ph k j • shiftCut R A j) = waveCut R A k N := by
    funext n
    simp only [Finset.sum_apply,Pi.smul_apply,waveCut]
  simpa only [he,norm_ph,one_mul,sum_const,card_range,nsmul_eq_mul] using ht

theorem Approximates.wave_norm (h : U.Approximates G A x D) (hu : U.FixedEnds)
    (ha : LocalCut A) (k : ℝ) (N : ℕ) (hm : U.NormBound β (waveCut R A k N) M) :
    ‖∑ j ∈ Finset.range N, ph k j • G.form.T j x‖ ≤ M + N*D :=
  (h.wave hu ha k N).norm hm

end Train
end Kpz.ThermalTransport
