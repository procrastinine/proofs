import Kpz.Yangian.Words
import Kpz.Yangian.MovingPairs

/-!
# Trace pairings and the adjoint Casimir

A functional annihilating the identity and the image of the adjoint
Casimir must vanish. For trace pairings against a two-site operator
this criterion can be applied in either leg independently.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker ComplexOrder

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} (V : Rep G (Fin d))

lemma trace_ad (A B C : Matrix ι ι ℂ) [Fintype ι] [DecidableEq ι] :
    trace (A * adM B C) = -trace (adM B A * C) := by
  rw [ad_apply, ad_apply, mul_sub, sub_mul, trace_sub, trace_sub, neg_sub,
    mul_assoc, mul_assoc, trace_mul_comm B, mul_assoc]

lemma trace_ad_zero {A B : Matrix ι ι ℂ} [Fintype ι] [DecidableEq ι]
    (hc : A * B = B * A) (C : Matrix ι ι ℂ) : trace (A * adM B C) = 0 := by
  rw [trace_ad, ad_eq_zero hc.symm, zero_mul, trace_zero, neg_zero]

theorem dual_zero_of_cas (f : Module.Dual ℂ (One d)) (h1 : f 1 = 0)
    (hc : ∀ M, f (V.cas M) = 0) (M : One d) : f M = 0 := by
  obtain ⟨A,hA⟩ := trace_dual f
  have he (a : Fin N) :
      trace (A * adM (V.T a) (adM (V.T a) Aᴴ)) =
      trace ((adM (V.T a) Aᴴ)ᴴ * adM (V.T a) Aᴴ) := by
    rw [trace_ad]
    have hx : (adM (V.T a) Aᴴ)ᴴ = -adM (V.T a) A := by
      rw [ad_apply, ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
        V.herm, conjTranspose_conjTranspose, neg_sub]
    rw [hx, neg_mul, trace_neg]
  have hz : ∑ a, trace ((adM (V.T a) Aᴴ)ᴴ * adM (V.T a) Aᴴ) = 0 := by
    simp only [← he, ← hA]
    rw [← map_sum]
    exact hc Aᴴ
  have hh (a : Fin N) : Aᴴ * V.T a = V.T a * Aᴴ := by
    have hpos (b : Fin N) := (posSemidef_conjTranspose_mul_self
      (adM (V.T b) Aᴴ)).trace_nonneg
    symm
    rw [← sub_eq_zero, ← ad_apply, ← trace_conjTranspose_mul_self_eq_zero_iff]
    exact le_antisymm ((Finset.single_le_sum (fun b _ => hpos b)
      (Finset.mem_univ a)).trans_eq hz) (hpos a)
  obtain ⟨z,hz⟩ := V.irred Aᴴ hh
  have hA0 : A = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, hz, smul_mul_assoc, one_mul, trace_smul]
    rw [hA, mul_one] at h1
    rw [h1, smul_zero]
  rw [hA, hA0, zero_mul, trace_zero]

theorem dual_zero_of_ad (f : Module.Dual ℂ (One d)) (h1 : f 1 = 0)
    (hc : ∀ b M, f (adM (V.T b) M) = 0) (M : One d) : f M = 0 := by
  refine dual_zero_of_cas V f h1 (fun U => ?_) M
  unfold Rep.cas
  rw [map_sum]
  exact Finset.sum_eq_zero fun b _ => hc b _

/-- The bilinear trace pairing with a pair of one-site observables. -/
def probe (h : Two d) : One d →ₗ[ℂ] Module.Dual ℂ (One d) where
  toFun U :=
    { toFun := fun W => trace (h * (U ⊗ₖ W))
      map_add' := fun _ _ => by rw [kronecker_add, mul_add, trace_add]
      map_smul' := fun _ _ => by rw [kronecker_smul, mul_smul_comm, trace_smul, RingHom.id_apply] }
  map_add' U W := by ext; simp [add_kronecker, mul_add, trace_add]
  map_smul' c U := by ext; simp [smul_kronecker, trace_smul]

lemma probe_apply (h : Two d) (U W : One d) : probe h U W = trace (h * (U ⊗ₖ W)) := rfl

variable {V} {h : Two d}

lemma Invariant.probe_ad (hi : Invariant V h) (b : Fin N) (U W : One d) :
    probe h U (adM (V.T b) W) = -probe h (adM (V.T b) U) W := by
  have he := trace_ad_zero (hi b) (U ⊗ₖ W)
  rw [ad_kron, mul_add, trace_add] at he
  exact eq_neg_of_add_eq_zero_right he

lemma Invariant.probe_one (hi : Invariant V h) (hz : trace h = 0) (W : One d) :
    probe h 1 W = 0 := by
  apply dual_zero_of_ad V
  · rw [probe_apply, one_kronecker_one, mul_one, hz]
  · intro b M
    rw [hi.probe_ad]
    simp [ad_apply]

lemma eq_zero_of_probe (he : ∀ U W, probe h U W = 0) : h = 0 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simpa [probe_apply, single_kronecker_single, trace_mul_single] using
    he (single j i 1) (single l k 1)

end Kpz.Yangian
