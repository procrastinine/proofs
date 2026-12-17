import Kpz.YangianCorrected.EqualSlots

/-!
# Symmetry in the doublet shifts after projection

The exchange equation makes the projected product independent of
the ordering of the shifts. At exceptional differences one direction
of the exchange can be singular, but the other direction is regular.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric
variable {ι B : Type*} [Ring B] [Algebra ℂ B]
variable {p : ι → ι → B} {f : ι → ℂ → B} {e : B}

def bridge (P : B) (c d : ℂ) := (d-c) • (1:B) + P

structure Exchange (p : ι → ι → B) (f : ι → ℂ → B) (e : B) : Prop where
  left : ∀ i j, i ≠ j → e * p i j = e
  right : ∀ i j, i ≠ j → p i j * e = e
  involution : ∀ i j, i ≠ j → p i j * p i j = 1
  flip : ∀ i j, i ≠ j → ∀ c, p i j * f i c = f j c * p i j
  apart : ∀ i j t, t ≠ i → t ≠ j → ∀ c, Commute (p i j) (f t c)
  move : ∀ i j, i ≠ j → ∀ c d, f i c * f j d * bridge (p i j) c d =
    bridge (p i j) c d * (f j d * f i c)

namespace Exchange

variable (h : Exchange p f e) {i j : ι} {L R : B}
include h

theorem reverse (hi : i ≠ j) (c : ℂ) : p i j * f j c = f i c * p i j := by
  have he := h.involution i j hi
  calc
    _ = p i j * (f j c * p i j) * p i j := by rw [mul_assoc,mul_assoc,he,mul_one]
    _ = _ := by rw [← h.flip i j hi,← mul_assoc,he,one_mul]

theorem interchange_regular (hi : i ≠ j)
    (hl : L * p i j = L) (hr : p i j * R = R)
    (c d : ℂ) (hc : d - c + 1 ≠ 0) :
    L * (f i c * f j d) * R = L * (f i d * f j c) * R := by
  have h₁ : L * bridge (p i j) c d = (d-c+1) • L := by
    rw [bridge,mul_add,mul_smul_comm,mul_one,hl,add_smul,one_smul]
  have h₂ : bridge (p i j) c d * R = (d-c+1) • R := by
    rw [bridge,add_mul,smul_mul_assoc,one_mul,hr,add_smul,one_smul]
  have he : L * (f j d * f i c) * R = L * (f i d * f j c) * R := by
    calc
      _ = (L * p i j) * (f j d * f i c) * R := by rw [hl]
      _ = _ := by rw [mul_assoc L,← mul_assoc (p i j),h.reverse hi,mul_assoc (f i d),
        h.flip i j hi,← mul_assoc (f i d),← mul_assoc L,mul_assoc _ (p i j),hr]
  have hx := congrArg (fun x => L*x*R) (h.move i j hi c d)
  rw [← mul_assoc L, mul_assoc _ (bridge _ _ _),h₂,mul_smul_comm,
    ← mul_assoc L (bridge _ _ _),h₁,smul_mul_assoc,smul_mul_assoc,he] at hx
  exact smul_right_injective _ hc hx

theorem interchange (hi : i ≠ j)
    (hl : L * p i j = L) (hr : p i j * R = R) (c d : ℂ) :
    L * (f i c * f j d) * R = L * (f i d * f j c) * R := by
  by_cases hc : d-c+1 = 0
  · refine (h.interchange_regular hi hl hr d c ?_).symm
    intro hc'
    have : (2:ℂ) = 0 := by linear_combination hc + hc'
    norm_num at this
  exact h.interchange_regular hi hl hr c d hc

end Exchange
end Kpz.Yangian.Corrected.Symmetric
