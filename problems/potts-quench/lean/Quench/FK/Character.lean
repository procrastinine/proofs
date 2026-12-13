module

public import Quench.FK.Fourier

/-!
# A character averaged over cluster colours

The mean is the indicator of triviality on the group of compatible
colourings. This condition persists under every further identification.
If it holds for both characters, it holds for their sum and difference.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [AddCommGroup C]
    {r s : Setoid V} {f g : (V → C) → ℝ}

def TrivialOn (r : Setoid V) (χ : AddChar (V → C) ℂ) :=
  ∀ c : V → C, r ≤ Setoid.ker c → χ c = 1

theorem colour_quadrature (r : Setoid V) (χ : AddChar (V → C) ℂ) :
    colourMean r (quadrature χ) = if TrivialOn r χ then 1 else 0 := by
  split_ifs with h
  · have he : colourSum r (quadrature χ) = colourSum r (fun _ : V → C => 1) := by
      unfold colourSum
      refine sum_congr rfl fun c _ => ?_
      split_ifs with hc
      · rw [quadrature,h c hc,Complex.one_re]
      rfl
    rw [colourMean,he,colour_count,div_self (pow_ne_zero _ (by simp [q,Fintype.card_ne_zero]))]
  let φ : (Quotient r → C) →+ (V → C) := {
    toFun c := c ∘ Quotient.mk r
    map_zero' := rfl
    map_add' _ _ := rfl }
  have hh : χ.compAddMonoidHom φ ≠ 0 := by
    intro he
    apply h
    intro c hc
    let x : Quotient r → C := Quotient.lift c (fun _ _ ht => hc ht)
    change χ.compAddMonoidHom φ x = 1
    rw [he,AddChar.zero_apply]
  rw [colourMean,colour_quotient]
  change (∑ c, (χ.compAddMonoidHom φ c).re) / _ = 0
  rw [← Complex.re_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr hh,Complex.zero_re,zero_div]

theorem colour_quadrature_mono (h : r ≤ s) (χ : AddChar (V → C) ℂ) :
    colourMean r (quadrature χ) ≤ colourMean s (quadrature χ) := by
  rw [colour_quadrature,colour_quadrature]
  have ht : TrivialOn r χ → TrivialOn s χ := fun hh c hc => hh c (h.trans hc)
  split_ifs <;> first | exact le_rfl | exact zero_le_one | solve_by_elim

omit [AddCommGroup C] in
theorem colour_mean_add (r : Setoid V) (f g : (V → C) → ℝ) :
    colourMean r (fun c => f c + g c) = colourMean r f + colourMean r g := by
  simp only [colourMean,colour_quotient,sum_add_distrib,add_div]

omit [AddCommGroup C] in
theorem colour_mean_mul (r : Setoid V) (a : ℝ) (f : (V → C) → ℝ) :
    colourMean r (fun c => a * f c) = a * colourMean r f := by
  rw [colourMean,colour_sum_mul,mul_div_assoc,colourMean]

theorem colour_quadrature_pair (r : Setoid V) (χ ψ : AddChar (V → C) ℂ) :
    colourMean r (quadrature χ) * colourMean r (quadrature ψ) ≤
      colourMean r (fun c => quadrature χ c * quadrature ψ c) := by
  simp_rw [quadrature_mul]
  rw [colour_mean_mul,colour_mean_add]
  simp only [colour_quadrature]
  by_cases h : TrivialOn r χ ∧ TrivialOn r ψ
  · have hs : TrivialOn r (χ+ψ) := fun c hc => by
      rw [AddChar.add_apply,h.1 c hc,h.2 c hc,one_mul]
    have hd : TrivialOn r (χ+ -ψ) := fun c hc => by
      rw [AddChar.add_apply,AddChar.neg_apply',h.1 c hc,h.2 c hc,inv_one,one_mul]
    norm_num [h.1,h.2,hs,hd]
  split_ifs <;> norm_num <;> exact h ⟨by assumption,by assumption⟩

namespace PositiveFourier

theorem nonneg (hf : PositiveFourier f) (r : Setoid V) :
    0 ≤ colourMean r f := by
  induction hf with
  | basic χ => rw [colour_quadrature]; split <;> simp
  | scale c hc _ ih => rw [colour_mean_mul]; exact mul_nonneg hc ih
  | add _ _ ih jk => rw [colour_mean_add]; exact add_nonneg ih jk

theorem mono (hf : PositiveFourier f) (h : r ≤ s) :
    colourMean r f ≤ colourMean s f := by
  induction hf with
  | basic χ => exact colour_quadrature_mono h χ
  | scale c hc _ ih =>
    rw [colour_mean_mul,colour_mean_mul]
    exact mul_le_mul_of_nonneg_left ih hc
  | add _ _ ih jk =>
    rw [colour_mean_add,colour_mean_add]
    exact add_le_add ih jk

theorem product (hf : PositiveFourier f) (hg : PositiveFourier g) (r : Setoid V) :
    colourMean r f * colourMean r g ≤ colourMean r (fun c => f c * g c) := by
  induction hf with
  | scale c hc _ ih =>
    simp only [mul_assoc,colour_mean_mul]
    exact mul_le_mul_of_nonneg_left ih hc
  | add _ _ ih jk =>
    simp only [colour_mean_add,add_mul]
    exact add_le_add ih jk
  | basic χ =>
    induction hg with
    | basic ψ => exact colour_quadrature_pair r _ _
    | scale c hc _ ih =>
      simp only [colour_mean_mul,mul_left_comm (quadrature χ _),
        mul_left_comm (colourMean r (quadrature χ))]
      exact mul_le_mul_of_nonneg_left ih hc
    | add _ _ ih jk =>
      simp only [colour_mean_add,mul_add]
      exact add_le_add ih jk

end PositiveFourier

end Quench.FK
