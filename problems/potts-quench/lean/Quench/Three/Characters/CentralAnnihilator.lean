module

public import Quench.Three.Characters.CentralBlocks

/-!
# A polynomial killing each projected central translation

The corner identities suppress every passage through a third phase
after multiplication by a common polynomial. With two remaining
phases, the inversion formulas and the involution fix a further
factor. Only a single phase then remains on the diagonal.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.FourPhase.Central

variable {K R A : Type*} [Field K] [CommRing R] [Algebra K R] [Ring A] [Algebra R A]

local notation "σ" => algebraMap K R

def eraseThird (Q : Phases K) (Z : R) (i : Index) :=
  ((Z^2)^2-1) * ∏ l ∈ univ.erase i, (Z^2 - σ ((Q.z l)⁻¹ ^ 2))

def eraseOther (Q : Phases K) (Z : R) (i : Index) :=
  eraseThird Q Z i * ∏ j ∈ univ.erase i, (Z^2 + σ ((Q.z i * Q.z j)^3))

def kill (Q : Phases K) (Z : R) (i : Index) :=
  eraseOther Q Z i * (Z^2 - σ (Q.z i ^ 6))

theorem scalar_clear {t : K} {a : A} (ht : t ≠ 0) (h : σ t • a = (0:A)) : a = 0 := by
  have he := congrArg (fun x => σ t⁻¹ • x) h
  simpa only [smul_smul,← map_mul,inv_mul_cancel₀ ht,map_one,one_smul,smul_zero] using he

namespace Blocks

variable {Q : Phases K} {Z : R} (D : Blocks Q Z A) {i j k l : Index}

variable [Infinite K]

theorem third (h : Four i j k l) :
    (((Z^2)^2-1) * (Z^2 - σ ((Q.z l)⁻¹ ^ 2))) • (D.B i k * D.B k j) = 0 := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := h
  have h₁ : Four k j i l := ⟨hjk.symm,hik.symm,hkl,hij.symm,hjl,hil⟩
  have h₂ : Four k i j l := ⟨hik.symm,hjk.symm,hkl,hij,hil,hjl⟩
  have he := collision (D.pair_left h₁) (D.pair_right h₂)
  change cross (Z^2) (Q.z k) (Q.z j) (Q.z i) (Q.z l) • _ = 0 at he
  rw [cross_factor _ (Q.ne _) (Q.ne _) (Q.ne _) ((h₁.prod Q.z).symm.trans Q.prod),
    mul_smul] at he
  exact scalar_clear (R := R) (factor_ne (Q.ne _) (Q.ne _) (Q.ne _)
    (Q.inj.ne hjk.symm) (Q.inj.ne hik.symm) (Q.inj.ne hij.symm) (Q.inj.ne hkl)) he

theorem middle (h : Four i j k l) :
    eraseThird Q Z i • (D.B i k * D.B k j) = 0 := by
  have hm : l ∈ univ.erase i := mem_erase.mpr ⟨h.2.2.1.symm,mem_univ _⟩
  rw [eraseThird,← mul_prod_erase _ _ hm,← mul_assoc,mul_comm,mul_smul,D.third h,smul_zero]

theorem mixed (h : i ≠ j) (a : Index → R) :
    eraseThird Q Z i • ∑ k, a k • (D.B i k * D.B k j) =
    eraseThird Q Z i • (a i • (D.B i i * D.B i j) + a j • (D.B i j * D.B j j)) := by
  obtain ⟨k,l,hk⟩ := complete_pair i j h
  have hl : Four i j l k :=
    ⟨hk.1,hk.2.2.1,hk.2.1,hk.2.2.2.2.1,hk.2.2.2.1,hk.2.2.2.2.2.symm⟩
  rw [hk.sum,smul_add,smul_comm _ (a l),D.middle hl,smul_zero,add_zero,
    smul_add,smul_comm _ (a k),D.middle hk,smul_zero,add_zero]

theorem other (h : i ≠ j) :
    eraseThird Q Z i • ((Z^2 + σ ((Q.z i * Q.z j)^3)) • D.B i j) = 0 := by
  let U := eraseThird Q Z i
  let a := Q.z i
  let b := Q.z j
  let X := D.B i i * D.B i j
  let Y := D.B i j * D.B j j
  have h₀ := D.mixed h (fun _ => 1)
  simp only [one_smul,D.square,ite_eq_right h,smul_zero] at h₀
  have h₁ := D.mixed h (fun k => σ (Q.z k))
  rw [D.forward] at h₁
  have h₂ := congrArg (fun x => Z • x) (D.mixed h (fun k => σ ((Q.z k)⁻¹)))
  rw [smul_comm Z,D.backward] at h₂
  have ha : σ (a*b) * σ a⁻¹ = σ b := by
    rw [← map_mul,mul_comm a,mul_assoc,mul_inv_cancel₀ (Q.ne i),mul_one]
  have hb : σ (a*b) * σ b⁻¹ = σ a := by
    rw [← map_mul,mul_assoc,mul_inv_cancel₀ (Q.ne j),mul_one]
  have hf : σ (a*b) * σ (a⁻¹*b⁻¹) = 1 := by
    rw [← map_mul,← mul_inv,mul_inv_cancel₀ (mul_ne_zero (Q.ne i) (Q.ne j)),map_one]
  change (0:A) = U • (X + Y) at h₀
  change U • ((Z * σ (a⁻¹*b⁻¹)) • D.B i j) = U • (σ a • X + σ b • Y) at h₁
  change U • (σ (a*b) • D.B i j) = Z • (U • (σ a⁻¹ • X + σ b⁻¹ • Y)) at h₂
  have h₃ := congrArg (fun y => σ (a*b) • y) h₂
  rw [smul_comm (σ (a*b)) Z,smul_comm (σ (a*b)) U,smul_comm (σ (a*b)) U,
    smul_add,smul_smul (σ (a*b)) (σ a⁻¹),ha,smul_smul (σ (a*b)) (σ b⁻¹),hb] at h₃
  have h₄ : U • ((Z * σ (a⁻¹*b⁻¹) * Z + σ (a*b)^2) • D.B i j) = 0 := by
    linear_combination (norm := module) Z • h₁ + h₃ - (Z*(σ a+σ b)) • h₀
  have h₅ := congrArg (fun y => σ (a*b) • y) h₄
  rw [smul_comm _ U,smul_smul (σ (a*b)),mul_add,
    show σ (a*b) * (Z * σ (a⁻¹*b⁻¹) * Z) = Z^2 by
      rw [mul_comm Z,← mul_assoc,← mul_assoc,hf,one_mul,sq],
    ← pow_succ',← map_pow,smul_zero] at h₅
  exact h₅

theorem off (h : i ≠ j) : eraseOther Q Z i • D.B i j = 0 := by
  have hm : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [eraseOther,← mul_prod_erase _ _ hm,← mul_assoc,mul_comm,mul_smul,mul_smul,D.other h,
    smul_zero]

theorem diagonal_sum (i : Index) (a : Index → R) :
    eraseOther Q Z i • (∑ j, a j • (D.B i j * D.B j i)) =
      eraseOther Q Z i • (a i • (D.B i i * D.B i i)) := by
  rw [Finset.smul_sum,sum_eq_single i]
  · intro j _ hj
    rw [smul_comm _ (a j),← smul_mul_assoc,D.off hj.symm,zero_mul,smul_zero]
  simp

theorem annihilate (i : Index) : kill Q Z i • D.P i = 0 := by
  have h₁ := D.diagonal_sum i (fun _ => 1)
  simp only [one_smul,D.square,ite_true] at h₁
  have h₂ := D.diagonal_sum i (fun j => σ (Q.z j))
  rw [D.forward,smul_comm _ (σ (Q.z i)),← h₁] at h₂
  have he := congrArg (fun x => σ (Q.z i ^ 2) • x) h₂
  rw [smul_comm _ (eraseOther Q Z i),smul_smul (σ (Q.z i ^ 2)),
    mul_left_comm (σ (Q.z i ^ 2)),← map_mul,
    show Q.z i ^ 2 * ((Q.z i)⁻¹ * (Q.z i)⁻¹) = 1 by field_simp [Q.ne i],
    map_one,mul_one,smul_smul (σ (Q.z i ^ 2)),← map_mul,← pow_succ] at he
  have hg := congrArg (· * D.B i i) he
  simp only [smul_mul_assoc,D.left] at hg
  rw [smul_comm (eraseOther Q Z i) Z,← h₁] at hg
  change eraseOther Q Z i • Z • D.B i i = σ (Q.z i ^ 3) • eraseOther Q Z i • D.P i at he
  change Z • eraseOther Q Z i • D.P i = σ (Q.z i ^ 3) • eraseOther Q Z i • D.B i i at hg
  rw [kill,mul_smul,sub_smul]
  rw [show (6:ℕ) = 3+3 by decide,pow_add,map_mul]
  linear_combination (norm := module) Z • hg + (σ (Q.z i ^ 3)) • he

end Blocks

end Quench.Potts.FourPhase.Central
