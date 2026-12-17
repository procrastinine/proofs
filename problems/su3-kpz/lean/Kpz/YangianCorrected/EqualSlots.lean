import Kpz.YangianCorrected.TensorSlots

/-!
# Doublet exchange at a common spectral scale

Cancellation of a common formal parameter leaves a linear expression
in the two shifts and the swap. No division by a spectral difference
is needed at this step.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental
open Finset PowerSeries Kpz.Lax
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}
variable {φ : A →ₐ[ℂ] B} {U V W : MU B (Fin 2)}
    {hu : ∀ x, U.Comm (φ x)} {hv : ∀ x, V.Comm (φ x)}
    {hw : ∀ x, W.Comm (φ x)}

lemma C_smul_one (c : ℂ) : C (c • (1:A)) = c • (1 : PowerSeries A) := by
  ext n
  simp only [coeff_C,coeff_smul,coeff_one]
  split <;> simp

theorem exchange_equal (s : ℕ) (c d : ℂ) :
    exchangePolynomial (A:=A) s s c d = -(X * C ((d-c) • 1+swap)) := by
  rw [exchangePolynomial,pole,pole,map_add,C_smul_one,mul_add,mul_smul_comm,
    mul_one,sub_smul]
  abel

theorem Solution.shift_swap (hm : Solution q j M) {s : ℕ} (hs : 0 < s) (c d : ℂ) :
    substitute s c (first ∘ M) * substitute s d (other ∘ M) * C ((d-c) • 1+swap) =
      C ((d-c) • 1+swap) * (substitute s d (other ∘ M) * substitute s c (first ∘ M)) := by
  have he := hm.exchange hs hs c d
  rw [exchange_equal,mul_neg,neg_mul,neg_inj,← mul_assoc,← X_mul,mul_assoc,
    mul_assoc X] at he
  exact X_mul_cancel he

theorem Solution.equal_slots (hm : Solution q j M) (h : U.Commutes V)
    {s : ℕ} (hs : 0 < s) (c d : ℂ) :
    slotSeries φ U hu s c M * slotSeries φ V hv s d M *
        ((d-c) • 1 + C (Kpz.Lax.swap U V)) =
      ((d-c) • 1 + C (Kpz.Lax.swap U V)) *
        (slotSeries φ V hv s d M * slotSeries φ U hu s c M) := by
  have hp := congrArg (PowerSeries.map (pairSlots hu hv h).toRingHom) (hm.shift_swap hs c d)
  have e₁ : pairSlots hu hv h ∘ (first ∘ M) = atSlot φ U hu ∘ M := funext fun i => pair_first h _
  have e₂ : pairSlots hu hv h ∘ (other ∘ M) = atSlot φ V hv ∘ M := funext fun i => pair_other h _
  simp only [map_mul,← substitute_map,e₁,e₂] at hp
  simp only [slotSeries,PowerSeries.map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_add,map_smul,map_one,pair_swap] at hp ⊢
  rwa [C_smul_one] at hp

lemma swap_slot (hu : ∀ x, U.Comm (φ x)) (hv : ∀ x, V.Comm (φ x))
    (h : U.Commutes V) (X : Block A) :
    Kpz.Lax.swap U V * atSlot φ U hu X = atSlot φ V hv X * Kpz.Lax.swap U V := by
  change Kpz.Lax.swap U V * (∑ i, ∑ k, φ (X i k) * U.E i k) =
    (∑ i, ∑ k, φ (X i k) * V.E i k) * Kpz.Lax.swap U V
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [← mul_assoc,(swap_comm_of (hu _) (hv _)).eq,mul_assoc,swap_E1 h,mul_assoc]

lemma substitute_relation {a : A} {M N : ℕ → A} (h : ∀ i, a * M i = N i * a)
    (s : ℕ) (c : ℂ) : C a * substitute s c M = substitute s c N * C a := by
  rw [← substitute_left,← substitute_right]
  congr 1
  exact funext h

lemma swap_series (hu : ∀ x, U.Comm (φ x)) (hv : ∀ x, V.Comm (φ x))
    (h : U.Commutes V) (s : ℕ) (c : ℂ) (M : ℕ → Block A) :
    C (Kpz.Lax.swap U V) * slotSeries φ U hu s c M =
      slotSeries φ V hv s c M * C (Kpz.Lax.swap U V) :=
  substitute_relation (fun _ => swap_slot hu hv h _) s c

lemma swap_series_comm (hu : ∀ x, U.Comm (φ x)) (hv : ∀ x, V.Comm (φ x))
    (hw : ∀ x, W.Comm (φ x)) (h : W.Commutes U) (h' : W.Commutes V)
    (s : ℕ) (c : ℂ) (M : ℕ → Block A) :
    Commute (C (Kpz.Lax.swap U V)) (slotSeries φ W hw s c M) :=
  substitute_relation (fun i => (swap_comm_of (slot_comm hu h (M i))
    (slot_comm hv h' (M i))).eq) s c

end Kpz.Yangian.Corrected.Fundamental
