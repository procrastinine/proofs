import Kpz.ThermalCurrent.VertexChange
import Kpz.ThermalCurrent.VertexNorm
import Kpz.Yangian.Ordering

/-!
# A normalized pair of spins

The coupling commutes with simultaneous rotations. Its powers
therefore have a derivative bound independent of the exponent,
with the operator norm contributing a geometric factor.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

def scaledPair (A : Rep G α) (V : Rep G (Fin d)) (s : ℝ) :=
  (s:ℂ)⁻¹ • pairX A V

theorem scaledPair_herm (A : Rep G α) (V : Rep G (Fin d)) (s : ℝ) :
    (scaledPair A V s)ᴴ = scaledPair A V s := by
  simp only [scaledPair,pairX,conjTranspose_sum,conjTranspose_kronecker,
    A.herm,V.herm,conjTranspose_smul,Complex.star_def,map_inv₀,Complex.conj_ofReal]

theorem scaledPair_comm (A : Rep G α) (V : Rep G (Fin d)) (s : ℝ) (a : Fin N) :
    Commute (scaledPair A V s) (auxHom α _ (A.T a) + siteHom α _ (V.T a)) := by
  have h : adM (pairX A V) (siteL A a + siteR V a) = 0 := by
    rw [map_add,pair_ad_left,pair_ad_right]
    simp only [neg_mul,neg_smul,Finset.sum_neg_distrib,neg_add_cancel]
  change scaledPair A V s * _ = _ * scaledPair A V s
  rw [scaledPair,smul_mul_assoc,mul_smul_comm]
  exact congrArg ((s:ℂ)⁻¹ • ·) (sub_eq_zero.mp h)

theorem scaledPair_linear (A : Rep G α) (V : Rep G (Fin d)) (s : ℝ) (n : ℕ) :
    Linear A V (s:ℂ)⁻¹ 0 (fun i : Fin n => thA i (scaledPair A V s)) := by
  intro i
  simp only [scaledPair,pairX,map_smul,map_sum,thA_kron,Finset.smul_sum,
    smul_mul_assoc,zero_smul,add_zero]

theorem scaledPair_power [NeZero d] [Nonempty α] {s B : ℝ}
    (hb : ‖scaledPair A V s‖ ≤ B) (i : Fin n) (j : ℕ) :
    Regular (gen A d n) (deg V) (B^j) ((thA i (scaledPair A V s))^j) := by
  refine (regular_of_covariant i ?_).mono le_rfl ((norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_vertex i _).trans hb) _))
  intro a
  have h := (scaledPair_comm A V s a).map (thA i)
  rw [map_add,thA_aux,thA_site] at h
  exact h.pow_left j

end Sparse
end Kpz.ThermalCurrent
