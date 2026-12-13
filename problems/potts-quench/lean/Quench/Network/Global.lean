module

public import Quench.Network.Uniform

/-!
# Projection of the collective matrix element onto a prescribed charge
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

variable [Fintype E] {P : Network J E} {s : ZMod Q}

variable {e : ℝ} {v : (J → ZMod Q) → ℂ}


variable (Ω : Ground P (ZMod Q)) {σ : ZMod Q → ℝ}

def char (s a : R) := ZMod.stdAddChar (s*a)

def project (s : R) (v : X → ℂ) := ∑ b, char s b • (v ∘ rot b)

theorem char_add (s a b : R) : char s (a+b) = char s a * char s b := by
  rw [char,mul_add,AddChar.map_add_eq_mul]
  rfl

omit [DecidableEq J] [Fintype J] in
theorem project_charge (s : R) (v : X → ℂ) : Charge (-s) (project s v) := by
  intro a b
  simp only [project,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft b)]
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have hx : rot c (fun j => a j+b) = rot (Equiv.addLeft b c) a := funext fun _ => add_assoc _ _ _
  rw [hx,← mul_assoc]
  have he : ZMod.stdAddChar (-s*b) * char s (Equiv.addLeft b c) = char s c := by
    rw [char,char,← AddChar.map_add_eq_mul]
    simp [mul_add]
  rw [he]

theorem Eigen.project (h : Eigen P e v) (s : R) : Eigen P e (Fourier.project s v) := by
  rw [Eigen,Fourier.project,mulVec_sum,Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  have he := h.pull (rot b) (P.H_colour (Equiv.addRight b))
  rw [mulVec_smul]
  exact (congrArg (char s b • ·) he).trans (smul_comm _ _ _)

theorem fixed.project (h : fixed P v) (s : R) : fixed P (Fourier.project s v) := by
  intro τ hτ
  have he := h τ hτ
  obtain ⟨u,hu⟩ := hτ.2
  funext a
  simp only [Function.comp_apply,Fourier.project,Finset.sum_apply,Pi.smul_apply]
  refine sum_congr rfl fun b _ => congrArg (char s b • ·) ?_
  have hx : rot b (τ a) = τ (rot b a) := by rw [hu,hu]; rfl
  rw [hx]
  exact congrFun he _

theorem collective_shift (hp : ∀ j, 0 < P.field j) (v : X → ℂ) (s b : R) :
    char s b * collective Ω (char s) (v ∘ rot b) = collective Ω (char s) v := by
  rw [collective,collective,mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (rot b)]
  refine sum_congr rfl fun a _ => ?_
  have hh : vac Ω (rot b a) = vac Ω a := congrArg Complex.ofReal (Ω.colours hp (Equiv.addRight b) a)
  rw [hh]
  have hm : ∑ i, char s (rot b a i) = (∑ i, char s (a i))*char s b := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => char_add _ _ _
  rw [hm,Function.comp_apply]
  ring

def probe (f : R → ℂ) (a : X) := vac Ω a * ∑ i, f (a i)

theorem collective_as_form (f : R → ℂ) (v : X → ℂ) :
    collective Ω f v = probe Ω f ⬝ᵥ v := rfl

theorem collective_project (hp : ∀ j, 0 < P.field j) (v : X → ℂ) (s : R) :
    collective Ω (char s) (project s v) = Fintype.card R * collective Ω (char s) v := by
  rw [collective_as_form,project,dotProduct_sum]
  simp only [dotProduct_smul,smul_eq_mul,← collective_as_form,collective_shift Ω hp,
    sum_const,card_univ,nsmul_eq_mul]

theorem collective_orthogonal (hp : ∀ j, 0 < P.field j)
    (hv : Charge (-s) v) {t : R} (ht : t ≠ s) : collective Ω (char t) v = 0 := by
  have hh := collective_shift Ω hp v t 1
  have hv' : v ∘ rot 1 = char (-s) 1 • v := funext fun a => hv a 1
  have ht' : collective Ω (char t) (v ∘ rot 1) =
      char (-s) 1 * collective Ω (char t) v := by
    rw [hv',collective_as_form,dotProduct_smul,smul_eq_mul,← collective_as_form]
  rw [ht',← mul_assoc,char,char,← AddChar.map_add_eq_mul,mul_one,mul_one] at hh
  have hn : ZMod.stdAddChar (t + -s) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := Q)).map_zero_eq_one]
    exact fun h => ht (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact ZMod.injective_stdAddChar h))
  exact (mul_eq_mul_right_iff.mp (hh.trans (one_mul _).symm)).resolve_left hn

end Quench.FK.Network.Fourier
end
