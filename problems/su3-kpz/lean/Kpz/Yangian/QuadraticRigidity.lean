import Kpz.Yangian.QuadraticRow

/-!
# The local rigidity test for a quadratic row

The coefficient of the spectral parameter forces anticommutation
with W. The remaining equality then forces anticommutation with Y.
A change of basis on the auxiliary space commuting with T preserves
W, so only its commutator with Y has to be prescribed.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open Kpz.ThermalTransport.Auxiliary
open scoped Kronecker

namespace Kpz.ThermalCurrent.Quadratic

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {N d s t : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

variable (P : Quadratic V α s h)

def Rigid : Prop :=
  ∀ Z : PairM α (Fin d), (∀ a, Commute Z (Mixed.pair (P.T a) (V.T a))) →
    P.W * Z + Z * P.W = 0 → P.Y * Z + Z * P.Y = 0 →
      ∃ X : Mat α, (∀ a, Commute X (P.T a)) ∧ Z = adM (auxHom α _ X) P.Y

lemma dual_condition {Z : PairM α (Fin d)} (he : ∀ x, (P.L x)ᴴ * Z = Z * P.L x) :
    P.W * Z + Z * P.W = 0 ∧ P.Y * Z + Z * P.Y = 0 := by
  have hw : P.W * Z + Z * P.W = 0 := by
    have e : (P.L 1 - P.L 0)ᴴ * Z = Z * (P.L 1 - P.L 0) := by
      rw [conjTranspose_sub,sub_mul,mul_sub,he,he]
    rw [P.L_diff,conjTranspose_add,conjTranspose_smul,conjTranspose_one,
      Complex.star_def,Complex.conj_I,P.hermW,add_mul,smul_mul_assoc,one_mul,
      mul_add,mul_smul_comm,mul_one] at e
    apply (smul_right_injective _ Complex.I_ne_zero)
    simp only [smul_zero]
    linear_combination (norm := module) -e
  have hsq : P.W^2 * Z = Z * P.W^2 := by
    have f := eq_neg_of_add_eq_zero_left hw
    rw [sq,mul_assoc,f,mul_neg,← mul_assoc,f,neg_mul,neg_neg,mul_assoc]
  have e := he 0
  simp only [L,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_add,zero_smul,
    zero_sub,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,conjTranspose_neg,
    conjTranspose_one,conjTranspose_pow,P.hermW,P.hermY,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_I,map_div₀,map_one,map_ofNat,add_mul,sub_mul,
    mul_add,mul_sub,neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    hsq] at e
  refine ⟨hw,?_⟩
  apply (smul_right_injective _ Complex.I_ne_zero)
  simp only [smul_zero]
  linear_combination (norm := module) e

lemma fixed_W {X : Mat α} (hc : ∀ a, Commute X (P.T a)) :
    Commute (auxHom α (Fin d) X) P.W := by
  unfold W shift
  refine Commute.add_right ?_ ((Commute.one_right _).smul_right _)
  rw [auxHom_apply,coupling,Commute,SemiconjBy,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun a _ => by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,(hc a).eq,mul_one,one_mul]

theorem asRow_rigid (hv : 0 < V.cT) (hr : P.Rigid) : (P.asRow hv).Rigid := by
  intro Z hc he
  obtain ⟨hw,hy⟩ := P.dual_condition he
  obtain ⟨X,hx,hz⟩ := hr Z hc hw hy
  refine ⟨Complex.I • X,fun a => (hx a).smul_left _,fun x => ?_⟩
  have h := P.fixed_W hx
  change Z = adM (auxHom α (Fin d) (Complex.I • X)) (P.L x)
  rw [map_smul,show ∀ M, adM (Complex.I • auxHom α (Fin d) X) M =
    Complex.I • adM (auxHom α (Fin d) X) M by
      intro M; rw [ad_apply,ad_apply,smul_mul_assoc,mul_smul_comm,smul_sub]]
  rw [L,map_add,map_sub,map_smul,map_smul,ad_eq_zero (h.pow_right 2).eq,
    ad_apply _ 1,mul_one,one_mul,sub_self,smul_zero,smul_zero,sub_zero,zero_add,
    map_smul,map_sub,map_smul,ad_eq_zero h.eq,smul_zero,zero_sub,
    ← hz,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

variable [Nonempty α] [Nonempty β] [NeZero d]

theorem auxiliary_exchange (D : Quadratic V β t h) (hv : 0 < V.cT) (Q : RationalSquare V)
    (hp : P.Rigid) (hd : D.Rigid) (u v : ℝ) :
    ∃ M : PairM α β, Mᴴ*M=1 ∧ M*Mᴴ=1 ∧
      (∀ a, Commute M (auxHom α β (P.T a) + siteHom α β (D.T a))) ∧
      ∀ z : ℝ, emb12 M * emb13 (P.L (u+z)) * emb23 (D.L (v+z)) =
        emb23 (D.L (v+z)) * emb13 (P.L (u+z)) * emb12 M :=
  (P.common_exchange D hv Q).braid (P.asRow_rigid hv hp) (D.asRow_rigid hv hd) u v

end Kpz.ThermalCurrent.Quadratic
