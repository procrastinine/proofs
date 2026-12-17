import Kpz.YangianEnergy.Probe

/-!
# Translation invariance of spin and current means

Spin-current response on a periodic chain can be evaluated at the
cut furthest from the boost seam. Rotation also preserves a Gibbs
weight with an extra field in any uniform Lie direction.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Cells

namespace Periodic

variable {d L : ℕ} [NeZero L] (k : Fin L)

def rotation (d : ℕ) (k : Fin L) := reindexAlgEquiv ℂ ℂ (rotate d k)

theorem rotation_charge (q : One d) :
    rotation d k (charge q) = charge q := by
  rw [charge, map_sum]
  exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun i => rotate_loc k i q

theorem rotation_arc (q : One d) (i j : Fin L) :
    rotation d k (arcSpin i j q) = arcSpin (i+k) (j+k) q := by
  rw [arcSpin, map_sum, arcSpin]
  refine sum_bij (fun l _ => l+k) ?_ (fun _ _ _ _ => add_right_cancel) ?_
    (fun l _ => rotate_loc k l q)
  · intro l hl
    simpa only [mem_arc, add_sub_add_right_eq_sub] using hl
  · intro l hl
    refine ⟨l-k, ?_, sub_add_cancel _ _⟩
    rw [mem_arc, add_sub_add_right_eq_sub, ← sub_sub] at hl
    rw [mem_arc]
    simpa only [sub_right_comm l] using hl

theorem rotation_smul (u : ℝ) (A : ChainOp d L) :
    rotation d k (u • A) = u • rotation d k A := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

def TranslationInvariant (H : ChainOp d L) := ∀ k, rotation d k H = H

lemma TranslationInvariant.tilt {H W : ChainOp d L} (hh : TranslationInvariant H)
    (hw : TranslationInvariant W) (β s : ℝ) :
    TranslationInvariant (ThermalHierarchy.tilt H β W s) := by
  intro k
  rw [ThermalHierarchy.tilt, map_add, rotation_smul, rotation_smul, hh, hw]

lemma translation_charge (q : One d) : TranslationInvariant (L := L) (charge q) :=
  fun k => rotation_charge k q

lemma TranslationInvariant.mean {H : ChainOp d L} (hh : TranslationInvariant H)
    (β : ℝ) (A : ChainOp d L) (k : Fin L) :
    gibbs H β (rotation d k A) = gibbs H β A := by
  conv_lhs => arg 1; rw [← hh k]
  exact gibbs_change _ _ _ _

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d] [NeZero L] {c : Flows}

theorem rotate_density (hc : width c ≤ L) (i k : Fin L) :
    rotation d k (Q.flowDensity i c) = Q.flowDensity (i+k) c := by
  refine (Q.localTerm hc).natural (rotation d k).toAlgHom (AlgHom.id ℂ _)
    i (i+k) le_rfl le_rfl ?_
  intro j _ A
  change reindex (rotate d k) (rotate d k) (loc (i+j) A) = _
  rw [rotate_loc, add_right_comm]
  rfl

theorem translation_flow (hc : width c ≤ L) : TranslationInvariant (Q.flow L c) := by
  intro k
  rw [Q.flow_density_sum, map_sum]
  exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun i => Q.rotate_density hc i k

theorem rotate_read (v : Fin N → ℝ) (p : Probe) (hp : p.width ≤ L) (i k : Fin L) :
    rotation d k (Q.read v p i) = Q.read v p (i+k) := by
  cases p with
  | spin => exact rotate_loc k i _
  | current c =>
    change width c + 1 ≤ L at hp
    rw [read, read, currentAt, currentAt, cutCurrent, cutCurrent, map_sum]
    refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun j => ?_
    rw [contribution, contribution, map_smul, ad_apply, ad_apply, map_sub, map_mul, map_mul,
      Q.rotate_density (by omega : width c ≤ L), rotation_arc]
    rfl

theorem read_mean (v : Fin N → ℝ) (p : Probe) (hp : p.width ≤ L)
    {H : ChainOp d L} (hh : TranslationInvariant H) (β : ℝ) (i : Fin L) :
    gibbs H β (Q.extensive v L p) = (L:ℂ) * gibbs H β (Q.read v p i) := by
  have he (j : Fin L) : gibbs H β (Q.read v p j) = gibbs H β (Q.read v p i) := by
    rw [← hh.mean β (Q.read v p j) (i-j), Q.rotate_read v p hp, add_sub_cancel]
  rw [extensive, gibbs_sum, sum_congr rfl (fun j _ => he j), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem read_product (v : Fin N → ℝ) (p : Probe) (hp : p.width ≤ L)
    {H A : ChainOp d L} (hh : TranslationInvariant H) (ha : TranslationInvariant A)
    (β : ℝ) (i : Fin L) :
    gibbs H β (A * Q.extensive v L p) = (L:ℂ) * gibbs H β (A * Q.read v p i) := by
  have he (j : Fin L) : gibbs H β (A * Q.read v p j) = gibbs H β (A * Q.read v p i) := by
    rw [← hh.mean β (A * Q.read v p j) (i-j), map_mul, ha, Q.rotate_read v p hp, add_sub_cancel]
  rw [extensive, Finset.mul_sum, gibbs_sum, sum_congr rfl (fun j _ => he j), sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]

end RationalSquare
end Kpz.Yangian
