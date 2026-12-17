import Kpz.YangianCorrected.PairAdjoint

/-!
# Ordinary auxiliary interchange in increasing spin order

Pieri's selection rule supplies the bandwidth of the spin operator.
The splitting operator agrees with the total spin Casimir up to a scalar.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}


open PowerSeries Doublet Jet

def sector (s t : ℕ) (i : Fin (t+1)) := P2 2 s t (Fin.revPerm i).val

def offset (s t : ℕ) : ℂ :=
  ((s:ℂ) * (s+2) + (t:ℂ)*(t+2) - 2*s*t)/4

lemma reverse_index (i : Fin (t+1)) : (Fin.revPerm i).val = t-i.val := by
  change i.rev.val = _
  rw [Fin.val_rev]
  omega

lemma sector_valid (hs : t ≤ s) (i : Fin (t+1)) : (Fin.revPerm i).val ∈ icS s t :=
  mem_icS.mpr ⟨le_trans (Nat.le_of_lt_succ (Fin.revPerm i).isLt) hs,
    Nat.le_of_lt_succ (Fin.revPerm i).isLt⟩

lemma sector_shift (s t : ℕ) (i : Fin (t+1)) :
    omC s t (Fin.revPerm i).val + offset s t =
      (totalCas ((s:ℝ)-t) i:ℂ) := by
  unfold omC omZ offset totalCas totalSpin
  rw [reverse_index,Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  push_cast
  ring

lemma sector_resolution (hs : t ≤ s) : Resolution (sector s t) where
  complete := by
    refine (Equiv.sum_comp Fin.revPerm (fun i : Fin (t+1) => P2 2 s t i.val)).trans ?_
    rw [Fin.sum_univ_eq_sum_range]
    have h := (spec2 2 s t).sum
    change ∑ j ∈ icS s t, P2 2 s t j = 1 at h
    rw [show icS s t = range (t+1) by rw [icS,min_eq_right hs]] at h
    exact h
  orth i j := by
    rw [sector,sector,P2,P2,(spec2 2 s t).mul (sector_valid hs j)]
    simp only [Fin.val_inj,(Fin.revPerm (n:=t+1)).injective.eq_iff]

lemma sector_hermitian (hs : t ≤ s) (i : Fin (t+1)) :
    star (sector s t i) = sector s t i := by
  have hA : StarG (LA2 2 s t) := fun a b => by
    rw [GlRel.map_g, GlRel.map_g, star_auxHom, symRep_star]
  have hB : StarG (LB2 2 s t) := fun a b => by
    rw [GlRel.map_g, GlRel.map_g, star_siteHom, symRep_star]
  exact star_spP (separated s t) (spec2 2 s t) hA hB (sector_valid hs i)

lemma block (hs : t ≤ s) (i j : Fin (t+1)) (a : Axis) :
    sector s t i * twist (symA s t) (symB s t) a * sector s t j =
    ((totalCas ((s:ℝ)-t) j:ℂ)-(totalCas ((s:ℝ)-t) i:ℂ)) •
      (sector s t i * symA s t a * sector s t j) := by
  have hL := (spec2 2 s t).eig' (sector_valid hs i)
  have hR := (spec2 2 s t).eig (sector_valid hs j)
  rw [symA,symB,ic_cross (separated s t),Ring.lie_def,mul_sub,sub_mul,
    ← mul_assoc,← mul_assoc,mul_assoc (_ * generators _ a),
    ← sector_shift,← sector_shift,add_sub_add_right_eq_sub,sub_smul,sector,sector,P2,P2,
    hL,hR,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]

theorem sector_ladder (hs : t ≤ s) :
    Ladder (symA s t) (symB s t) ((s:ℝ)-t) (sector s t) where
  toResolution := sector_resolution hs
  comm _ a := commute_spP (total_comm (separated s t) a) _ _ _
  block := block hs
  selection i j a h₀ h₁ h₂ := by
    have h (x y : Fin 2) := sel_sym 2 s t (sector_valid hs i) (sector_valid hs j)
      (by rw [reverse_index,reverse_index];omega) (by rw [reverse_index,reverse_index];omega)
      (by rw [reverse_index,reverse_index];omega) x y
    cases a <;> simp only [symA,generators,sector,mul_sub,sub_mul,h,sub_zero]

theorem sector_sends (hs : t < s) :
    Sends (symA s t+symB s t) (rate (symA s t) (symB s t) (Braid.slope s) (Braid.slope t))
      (twist (symA s t) (symB s t)) (-twist (symA s t) (symB s t))
      (exchangeSeries (sector s t) ((s:ℝ)-t) 1) := by
  apply (sector_ladder hs.le).sends (sub_pos.mpr (by exact_mod_cast hs))
  unfold Braid.slope
  push_cast
  ring

end Kpz.Yangian.Corrected.Symmetric.Pair

