import Kpz.YangianRange.PairCasimir

/-!
# Passing the ordered-pair test to a larger symmetry algebra

If two simple Lie images are nested, the Casimir of the larger
simultaneous action applied to the smaller ordered spin produces
the ordered spin for the larger image. Every commutator used in
this operation preserves the endpoint equation.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {H : LieAlg n} {W : Rep H (Fin d)} {X Y : One d}

namespace Tensor

omit [NeZero d] in
lemma pair_action (L : ℕ) (hx : X ∈ lieImage W) (hy : Y ∈ lieImage W) :
    (∑ b, adM (sumSpin (W.T b) L) (adM (sumSpin (W.T b) L) (pairSum d L X Y))) =
      ((2:ℂ) * H.Cadj) • pairSum d L X Y + (2:ℂ) • split W (pairSum d L) X Y := by
  simp only [rotate_twice,Finset.sum_add_distrib,split_apply,← Finset.smul_sum]
  rw [← LinearMap.sum_apply,← map_sum,← map_sum,casimir hx,casimir hy,map_smul,map_smul,
    LinearMap.smul_apply,← two_smul ℂ,smul_smul]

omit [NeZero d] in
lemma inserted_action (L : ℕ) (hi : lieImage V ≤ lieImage W) (hx : X ∈ lieImage V) :
    (∑ b, adM (sumSpin (W.T b) L)
      (adM (sumSpin (W.T b) L) (insertSpin V (pairSum d L) X))) =
      ((2:ℂ) * H.Cadj) • insertSpin V (pairSum d L) X -
        (G.Cadj:ℂ) • insertSpin W (pairSum d L) X := by
  simp only [insertSpin_apply,map_sum]
  rw [Finset.sum_comm]
  have hh (a : Fin N) := pair_action L (hi (lieImage_ad (spin_mem V a) hx)) (hi (spin_mem V a))
  simp only [hh,Finset.sum_add_distrib,← Finset.smul_sum]
  rw [← insertSpin_apply V (split W (pairSum d L)),split_spin _ hi hx,neg_smul,sub_eq_add_neg]
  rfl

end Tensor

omit [NeZero d] in
theorem ordered_action (L : ℕ) (hi : lieImage V ≤ lieImage W) (hx : X ∈ lieImage V) :
    (∑ b, adM (sumSpin (W.T b) L) (adM (sumSpin (W.T b) L) (ordered V X L))) =
      ((2:ℂ) * H.Cadj) • ordered V X L - (G.Cadj:ℂ) • ordered W X L := by
  simp only [ordered_pairSum,← Tensor.insertSpin_apply,map_smul,← Finset.smul_sum]
  rw [Tensor.inserted_action L hi hx,smul_sub,smul_comm (-Complex.I),smul_comm (-Complex.I)
    (G.Cadj:ℂ)]

namespace Difference

lemma sum {ι : Type*} (s : Finset ι) (Z : ι → Obs d (m+1))
    (h : ∀ i ∈ s, Difference (Z i)) : Difference (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma sub {A B : Obs d (m+1)} (ha : Difference A) (hb : Difference B) : Difference (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using ha.add (hb.smul (-1))

end Difference

theorem transfer_difference {A : Obs d (m+1)} (hi : lieImage V ≤ lieImage W)
    (ha : SpinInvariant W A) (hx : X ∈ lieImage V)
    (ht : Difference (adM A (ordered V X (m+1)))) :
    Difference (adM A (ordered W X (m+1))) := by
  have hh : Difference (adM A (∑ b, adM (sumSpin (W.T b) (m+1))
      (adM (sumSpin (W.T b) (m+1)) (ordered V X (m+1))))) := by
    rw [map_sum]
    apply Difference.sum
    intro b _
    rw [ad_comm (ha b).eq,ad_comm (ha b).eq]
    exact (ht.rotate _).rotate _
  rw [ordered_action _ hi hx,map_sub,map_smul,map_smul] at hh
  have he := (ht.smul ((2:ℂ) * H.Cadj)).sub hh
  rw [sub_sub_cancel] at he
  have hn : (G.Cadj:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne'
  simpa only [inv_smul_smul₀ hn] using he.smul (G.Cadj:ℂ)⁻¹

end Kpz.Yangian.Range
