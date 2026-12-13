module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public section

/-!
# Fifth-order control of the inverse sine

The cubic term is the correction that can be supplied by a quartic
energy. The two constants on the fifth-order term are chosen so that
the error remains strictly positive after taking a fifth difference.
-/

noncomputable section
namespace Squeezing.FifthOrder
open Real

private def poly (c x : ℝ) := x+x^3/6+c*x^5

private theorem dpoly (c x : ℝ) :
    HasDerivAt (poly c) (1+x^2/2 + 5*c*x^4) x := by
  unfold poly
  convert (((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 3).div_const 6)).add
    (((hasDerivAt_id' x).pow 5).const_mul c)) using 1
  ring

private theorem slope {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    1+x^2/2 + 5*(1/20)*x^4 ≤ 1/Real.sqrt (1-x^2) ∧
    1/Real.sqrt (1-x^2) ≤ 1+x^2/2 + 5*(1/10)*x^4 ∧
    1/Real.sqrt (1-x^2) ≤ 2 := by
  have h := hx.1
  have hh : x^2 ≤ 1/4 := by nlinarith [hx.2]
  have hv : 0 < 1-x^2 := by linarith
  have hp := Real.sqrt_pos.mpr hv
  refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one
    rw [mul_pow,Real.sq_sqrt hv.le]
    have he : 0 ≤ x^4/4+x^6/2+3*x^8/16+x^10/16 := by positivity
    linarith only [he]
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hv.le]
    have hr : 0 ≤ 1-3*x^2-x^4-x^6 := by
      have h₁ := pow_le_pow_left₀ (sq_nonneg _) hh 2
      have h₂ := pow_le_pow_left₀ (sq_nonneg _) hh 3
      linarith only [hh,h₁,h₂]
    linarith only [mul_nonneg (pow_nonneg h 4) hr]
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hv.le]
    linarith only [hh]

private theorem compare {f g f' g' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0:ℝ) (1/2), HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.Icc (0:ℝ) (1/2), HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Set.Icc (0:ℝ) (1/2), g' x ≤ f' x) :
    MonotoneOn (fun x => f x - g x) (Set.Icc (0:ℝ) (1/2)) := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :=
    (hf x hx).sub (hg x hx)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => f' x-g' x) (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonneg.mpr (h x (interior_subset hx)))

private theorem darc (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    HasDerivAt arcsin (1/Real.sqrt (1-x^2)) x :=
  hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])

theorem bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    x+x^3/6+x^5/20 ≤ arcsin x ∧ arcsin x ≤ x+x^3/6+x^5/10 := by
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by norm_num
  have h₁ := compare darc (fun z _ => dpoly (1/20) z)
    (fun _ hz' => (slope hz').1) hz hx hx.1
  have h₂ := compare (fun z _ => dpoly (1/10) z) darc
    (fun _ hz' => (slope hz').2.1) hz hx hx.1
  norm_num [poly] at h₁ h₂
  constructor <;> linarith

theorem close {x y ε : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2))
    (hy : y ∈ Set.Icc (0:ℝ) (1/2)) (he : |x-y| ≤ ε) :
    |arcsin x-arcsin y| ≤ 2*ε := by
  have h := compare (f:=fun z => 2*z) (f':=fun _ => 2)
    (fun z _ => by simpa using (hasDerivAt_id' z).const_mul (2:ℝ))
    darc (fun _ hz => (slope hz).2.2)
  rcases le_total x y with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr (arcsin_le_arcsin hl))]
    linarith only [h hx hy hl,(abs_le.mp he).1]
  · rw [abs_of_nonneg (sub_nonneg.mpr (arcsin_le_arcsin hl))]
    linarith only [h hy hx hl,(abs_le.mp he).2]

theorem fifth {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/10) :
    32*x^5 ≤ arcsin (5*x)-5*arcsin (3*x)+10*arcsin x := by
  have h₁ := (bounds (x:=x) ⟨hx,by linarith⟩).1
  have h₃ := (bounds (x:=3*x) ⟨by positivity,by linarith⟩).2
  have h₅ := (bounds (x:=5*x) ⟨by positivity,by linarith⟩).1
  linarith only [h₁,h₃,h₅,pow_nonneg hx 5]

theorem shallow {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) (1/10)) :
    x ≤ arcsin x ∧ arcsin x ≤ 11/10*x := by
  have hx := h.1
  have hh := h.2
  have ht := bounds (x:=x) ⟨hx,by linarith⟩
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hh 2) hx
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hh 4) hx
  constructor
  · linarith only [ht.1,pow_nonneg hx 3,pow_nonneg hx 5]
  · linarith only [ht.2,h₁,h₂,hx]

private theorem positive_correction {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin (x+x^3/6)-x| ≤ 64*x^5 := by
  rcases le_total x (1/2) with h|h
  · have hs := bounds ⟨hx,h⟩
    have hc := Real.abs_sin_sub_sin_le (x+x^3/6) (Real.arcsin x)
    rw [Real.sin_arcsin (by linarith) (by linarith)] at hc
    apply hc.trans
    exact abs_le.mpr ⟨by linarith [pow_nonneg hx 5],by linarith [pow_nonneg hx 5]⟩
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg hx]
    have h₁ := Real.abs_sin_le_one (x+x^3/6)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show (0:ℝ) ≤ 1/2 by norm_num) h 4) hx
    linarith only [h₁,h₂,h]

theorem correction (x : ℝ) :
    |Real.sin (x+x^3/6)-x| ≤ 64*|x|^5 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact positive_correction h
  · rw [abs_of_nonpos h]
    have he := positive_correction (neg_nonneg.mpr h)
    rw [show -x+(-x)^3/6 = -(x+x^3/6) by ring,Real.sin_neg,neg_sub_neg,abs_sub_comm] at he
    exact he

end Squeezing.FifthOrder
