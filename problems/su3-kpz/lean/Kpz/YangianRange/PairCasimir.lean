import Kpz.YangianRange.OrderedBilinear

/-!
# The split Casimir and the bracket

Contracting an alternating pair of generators against the split
Casimir is equivalent to first taking their bracket, then inserting
the bracket in the invariant tensor. We test this identity against
an arbitrary bilinear map.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Tensor

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

abbrev Pairing (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] :=
  One d →ₗ[ℂ] One d →ₗ[ℂ] E

def insertSpin (V : Rep G (Fin d)) (P : Pairing d E) : One d →ₗ[ℂ] E where
  toFun X := ∑ a, P (adM (V.T a) X) (V.T a)
  map_add' X Y := by simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' z X := by simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum,RingHom.id_apply]

lemma insertSpin_apply (V : Rep G (Fin d)) (P : Pairing d E) (X : One d) :
    insertSpin V P X = ∑ a, P (adM (V.T a) X) (V.T a) := rfl

lemma insertSpin_basis (V : Rep G (Fin d)) (P : Pairing d E) (b : Fin N) :
    insertSpin V P (V.T b) = -insertSpin V P.flip (V.T b) := by
  simp only [insertSpin_apply,LinearMap.flip_apply,ad_apply,V.comm,map_smul,map_sum,
    LinearMap.smul_apply,LinearMap.sum_apply,Finset.smul_sum,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by
    rw [G.f_cyc a c b,G.f_anti23 a c b,Complex.ofReal_neg,neg_smul,smul_neg]

lemma insertSpin_skew (P : Pairing d E) {X : One d} (hx : X ∈ lieImage V) :
    insertSpin V P X = -insertSpin V P.flip X := by
  obtain ⟨v,rfl⟩ := hx
  rw [Rep.lc_apply,map_sum,map_sum,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun b _ => by rw [map_smul,map_smul,insertSpin_basis,smul_neg]

def split (V : Rep G (Fin d)) (P : Pairing d E) : Pairing d E :=
  ∑ a, ((P.comp (adM (V.T a))).flip.comp (adM (V.T a))).flip

lemma split_apply (V : Rep G (Fin d)) (P : Pairing d E) (X Y : One d) :
    split V P X Y = ∑ a, P (adM (V.T a) X) (adM (V.T a) Y) := by
  simp only [split,LinearMap.sum_apply,LinearMap.flip_apply,LinearMap.comp_apply]

lemma move_leg (P : Pairing d E) (X : One d) {Y : One d} (hy : Y ∈ lieImage V) :
    split V P X Y = ∑ b, P (adM X (adM (V.T b) Y)) (V.T b) := by
  have hh := insertSpin_skew (P.comp (adM X)) hy
  simp only [insertSpin_apply,LinearMap.comp_apply,LinearMap.flip_apply] at hh
  rw [hh,split_apply,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun b _ => by rw [ad_skew (V.T b) X,map_neg,LinearMap.neg_apply]

lemma split_comm (P : Pairing d E) {X Y : One d} (hx : X ∈ lieImage V) (hy : Y ∈ lieImage V) :
    split V P X Y - split V P Y X = insertSpin V P (adM X Y) := by
  rw [move_leg P X hy,move_leg P Y hx,← Finset.sum_sub_distrib,insertSpin_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [← LinearMap.sub_apply,← map_sub,ad_derivation (V.T b) X Y,
    ad_skew (adM (V.T b) X) Y,neg_add_eq_sub]


lemma casimir {X : One d} (hx : X ∈ lieImage V) :
    (∑ b, adM (V.T b) (adM (V.T b) X)) = (G.Cadj:ℂ) • X := by
  obtain ⟨v,rfl⟩ := hx
  exact V.cas_lc v

variable {H : LieAlg n} {W : Rep H (Fin d)}

lemma split_spin (P : Pairing d E) (hi : lieImage V ≤ lieImage W)
    {X : One d} (hx : X ∈ lieImage V) :
    (2:ℂ) • insertSpin V (split W P) X = -(G.Cadj:ℂ) • insertSpin W P X := by
  have he : (2:ℂ) • insertSpin V (split W P) X =
      insertSpin V (split W P) X - insertSpin V (split W P).flip X := by
    rw [two_smul,sub_eq_add_neg,← insertSpin_skew _ hx]
  have hh (a : Fin N) := split_comm P (hi (lieImage_ad (spin_mem V a) hx)) (hi (spin_mem V a))
  rw [he,insertSpin_apply,insertSpin_apply,← Finset.sum_sub_distrib]
  simp only [LinearMap.flip_apply,hh]
  rw [← map_sum,show (∑ i, adM (adM (V.T i) X) (V.T i)) = -(G.Cadj:ℂ) • X from by
    simp_rw [ad_skew (adM _ X)]
    rw [Finset.sum_neg_distrib,casimir hx,neg_smul],map_smul]

end Tensor
end Kpz.Yangian.Range
