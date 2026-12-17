import Kpz.YangianCorrected.ReflectedShift
import Kpz.Lax.TwoSite

/-!
# Embedding a doublet at a tensor position

A matrix-unit system commuting with the physical algebra specifies the
additional tensor factor. Two such systems transport the fundamental
exchange relation to arbitrary positions.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental
open Finset PowerSeries
variable {A : Type*} [Ring A] [Algebra ℂ A]

open Matrix Kpz.Lax
variable {B : Type*} [Ring B] [Algebra ℂ B]

def atSlot (φ : A →ₐ[ℂ] B) (U : MU B (Fin 2)) (h : ∀ x, U.Comm (φ x)) :
    Block A →ₐ[ℂ] B where
  toFun X := ∑ i, ∑ k, φ (X i k) * U.E i k
  map_zero' := by simp
  map_one' := by
    simp only [Matrix.one_apply,apply_ite φ,map_one,map_zero,ite_mul,one_mul,zero_mul]
    simp [U.sum_E]
  map_add' X Y := by simp [add_mul,sum_add_distrib]
  map_mul' X Y := by
    have he (i k a b) : φ (X i k) * U.E i k * (φ (Y a b) * U.E a b) =
        φ (X i k * Y a b) * (U.E i k * U.E a b) := by
      rw [map_mul,← mul_assoc, mul_assoc _ (U.E i k),← h]
      simp only [mul_assoc]
    simp only [sum_mul]
    simp only [mul_sum,he,U.mul_E,mul_ite,mul_zero]
    simp only [Matrix.mul_apply,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin 2))) (t := (univ : Finset (Fin 2)))]
    simp
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.one_apply,smul_ite,smul_zero,
      apply_ite φ,map_zero,map_smul,map_one,ite_mul,zero_mul,smul_mul_assoc,one_mul]
    simp [← smul_sum,U.sum_E]

variable {φ : A →ₐ[ℂ] B} {U V : MU B (Fin 2)}
    {hu : ∀ x, U.Comm (φ x)} {hv : ∀ x, V.Comm (φ x)}

theorem slot_scalar (x : A) : atSlot φ U hu (scalar x) = φ x := by
  change (∑ i, ∑ k, φ (scalar x i k) * U.E i k) = _
  have he := U.sum_E
  rw [Fin.sum_univ_two] at he
  simp only [Fin.sum_univ_two,scalar]
  simp [← mul_add,he]

theorem slot_single (i k : Fin 2) : atSlot φ U hu (Matrix.single i k 1) = U.E i k := by
  change (∑ a, ∑ b, φ (Matrix.single i k 1 a b) * U.E a b) = _
  simp [Matrix.single_apply,apply_ite φ,ite_mul,ite_and]

theorem slot_comm (hv : ∀ x, V.Comm (φ x)) (h : U.Commutes V) (X : Block A) :
    V.Comm (atSlot φ U hu X) := by
  intro a b
  change (∑ i, ∑ k, φ (X i k) * U.E i k) * _ = V.E a b * ∑ i, ∑ k, φ (X i k) * U.E i k
  simp only [sum_mul,mul_sum,mul_assoc,h _ _ _ _]
  simp only [← mul_assoc,hv _ _ _]

def pairSlots (hu : ∀ x, U.Comm (φ x)) (hv : ∀ x, V.Comm (φ x)) (h : U.Commutes V) :
    Block (Block A) →ₐ[ℂ] B :=
  atSlot (atSlot φ U hu) V (slot_comm hv h)

theorem pair_first (h : U.Commutes V) (X : Block A) :
    pairSlots hu hv h (first X) = atSlot φ U hu X := slot_scalar _

theorem pair_other (h : U.Commutes V) (X : Block A) :
    pairSlots hu hv h (other X) = atSlot φ V hv X := by
  change (∑ a, ∑ b, atSlot φ U hu (other X a b) * V.E a b) =
    ∑ a, ∑ b, φ (X a b) * V.E a b
  simp [other,embed_def,slot_scalar]

theorem pair_swap (h : U.Commutes V) :
    pairSlots hu hv h (swap (A:=A)) = Kpz.Lax.swap U V := by
  change (∑ a, ∑ b, atSlot φ U hu (Matrix.single b a 1) * V.E a b) = _
  simp only [slot_single,Kpz.Lax.swap]
  rw [sum_comm]

variable {q j : Triple A} {M : ℕ → Block A}

def slotSeries (φ : A →ₐ[ℂ] B) (U : MU B (Fin 2)) (hu : ∀ x, U.Comm (φ x))
    (s : ℕ) (c : ℂ) (M : ℕ → Block A) : PowerSeries B :=
  substitute s c (atSlot φ U hu ∘ M)

theorem Solution.adjacent_slots (hm : Solution q j M) (h : U.Commutes V)
    {s : ℕ} (hs : 0 < s) (c : ℂ) :
    slotSeries φ U hu s c M * slotSeries φ V hv s (c+1) M * C (1+Kpz.Lax.swap U V) =
    C (1+Kpz.Lax.swap U V) * (slotSeries φ V hv s (c+1) M * slotSeries φ U hu s c M) := by
  have hp := congrArg (PowerSeries.map (pairSlots hu hv h).toRingHom) (hm.adjacent hs c)
  have e₁ : pairSlots hu hv h ∘ (first ∘ M) = atSlot φ U hu ∘ M := funext fun i => pair_first h _
  have e₂ : pairSlots hu hv h ∘ (other ∘ M) = atSlot φ V hv ∘ M := funext fun i => pair_other h _
  simp only [map_mul,← substitute_map,e₁,e₂] at hp
  simp only [slotSeries,PowerSeries.map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_add,map_one,pair_swap] at hp ⊢
  exact hp

theorem slot_star [StarRing A] [StarRing B] (hf : ∀ x, φ (star x) = star (φ x))
    (hs : ∀ i k, star (U.E i k) = U.E k i) (X : Block A) :
    atSlot φ U hu (star X) = star (atSlot φ U hu X) := by
  change (∑ i, ∑ k, φ (Xᴴ i k) * U.E i k) = star (∑ i, ∑ k, φ (X i k) * U.E i k)
  rw [sum_comm]
  simp only [conjTranspose_apply,hf,star_sum,star_mul,hs]
  simp_rw [← hf,hu _ _ _]

theorem Solution.unitary_slot [StarRing A] [StarModule ℂ A] [StarRing B] (hm : Solution q j M)
    (hc : Compact q j) (hf : ∀ x, φ (star x) = star (φ x))
    (hU : ∀ i k, star (U.E i k) = U.E k i) {s : ℕ} (hs : 0 < s) (c : ℂ) :
    Jet.reflected (slotSeries φ U hu s c M) * slotSeries φ U hu s (-star c) M = 1 := by
  let F := (atSlot φ U hu).toRingHom
  have he : Jet.reflected (PowerSeries.map F (substitute s c M)) =
      PowerSeries.map F (Jet.reflected (substitute s c M)) := by
    ext n
    rw [Jet.reflected,coeff_mk,coeff_map,Jet.reflected,coeff_map,coeff_mk]
    exact (slot_star (hu:=hu) hf hU _).symm
  rw [slotSeries,slotSeries,substitute_map,substitute_map,he,← map_mul,hm.shifted_unitary hc hs,
    map_one]

end Kpz.Yangian.Corrected.Fundamental
