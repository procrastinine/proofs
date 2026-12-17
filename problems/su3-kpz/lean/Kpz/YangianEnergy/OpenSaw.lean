import Kpz.YangianEnergy.SawCost
import Kpz.YangianEnergy.SawSpin
import Kpz.YangianEnergy.OpenCut
import Kpz.Yangian.Cut

/-!
# Boosts with the origin at the last bond

The weight of the closing bond is zero. For every passing exchange,
the commutator of this boost with the ordered charge is a conserved
total spin plus a single spin at the origin.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

omit [NeZero d] in
lemma last_neg (n : ℕ) : Fin.last n = (-1 : Fin (n+1)) :=
  Fin.ext (Fin.coe_neg_one.symm)

variable (hL : 4 ≤ L) (hh : hᴴ = h) (hi : Invariant V h)
    (ht : Test V h σ (V.act v))

include hh hi ht

theorem Test.link_away (hL : 4 ≤ L) {i : Fin L} (hi' : i ≠ -1) :
    adM (ordered V (V.act v) L) (link hL h i) =
      (Complex.I * σ) • (loc i (V.act v) - loc (i+1) (V.act v)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [← last_neg] at hi'
  obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr hi'
  have hq := ht.bond (η := openBond hh) rfl hi j
  have he : j.castSucc + 1 = j.succ := by
    apply Fin.ext
    rw [Fin.val_add_one, ite_eq_right (Fin.castSucc_ne_last j)]
    rfl
  rw [link_open,place_apply,← bond_at (η := openBond hh) (h := h) rfl,
    he, mul_smul, ← hq, smul_smul, Complex.I_mul_I,neg_one_smul,ad_skew,ad_apply]

theorem Test.open_away (hL : 4 ≤ L) :
    adM (ordered V (V.act v) L) (hamiltonian hL h - link hL h (-1)) =
      (Complex.I * σ) • (loc 0 (V.act v) - loc (-1) (V.act v)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [Periodic.hamiltonian,Fin.sum_univ_castSucc,← last_neg,add_sub_cancel_right,map_sum,
    ← spin_telescope (fun x => loc x (V.act v)),Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : i.castSucc + 1 = i.succ := by
    apply Fin.ext
    rw [Fin.val_add_one, ite_eq_right (Fin.castSucc_ne_last i)]
    rfl
  rw [ht.link_away hh hi hL (by rw [← last_neg]; exact Fin.castSucc_ne_last i),he]

theorem Test.open_saw (hL : 4 ≤ L) :
    adM (ordered V (V.act v) L) (saw hL h (-1)) =
      (Complex.I * σ) • (charge (V.act v) - (L:ℂ) • loc 0 (V.act v)) := by
  let P := fun i : Fin L => loc i (V.act v)
  let f := ramp (-1 : Fin L)
  have hs : ∑ i, f i • P (i+1) = ∑ i, f (i-1) • P i := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
    change _ = f (i+1-1) • P (i+1)
    rw [add_sub_cancel_right]
  have he : (∑ i, f i • (P i - P (i+1))) = charge (V.act v) - (L:ℂ) • P 0 := by
    simp only [smul_sub, sum_sub_distrib,hs]
    rw [← sum_sub_distrib]
    simp only [← sub_smul]
    simp only [f,ramp_diff,sub_smul,one_smul,sum_sub_distrib,ite_smul,zero_smul,
      sum_ite_eq',mem_univ,↓reduceIte]
    rfl
  rw [saw,map_sum,← he,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi' : i = -1
  · subst i
    simp [f,ramp]
  rw [map_smul,ht.link_away hh hi hL hi',smul_comm]

end Kpz.Yangian
