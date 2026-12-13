import Kpz.Headline.TraceCutoffVariation

/-!
# Uniform estimates on the two Green weights adjacent to a lattice width

We normalize the numerator by the square of the cutoff scale, and
each inverse denominator by the square of that scale plus the absolute
rapidity, with the sum taken before squaring. The resulting quantities
have bounded values and bounded first differences uniformly in the
height, as soon as the cutoff scale is at least a hundred times the
dimension. This preserves the reciprocal dimension in the original
Green function.
-/

noncomputable section

open Set Real
namespace Kpz.Headline.Static.Comparison

open Kpz.Profile.Scatter.Cell

namespace Green

private structure Pair (M x y A B : ℝ) : Prop where
  left : |x| ≤ A
  right : |y| ≤ A
  change : M*|x-y| ≤ B

namespace Pair

variable {M x y z w A B C E : ℝ}

private lemma add (h : Pair M x y A B) (g : Pair M z w C E) (hm : 0 ≤ M) :
    Pair M (x+z) (y+w) (A+C) (B+E) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left g.left),
    (abs_add_le _ _).trans (add_le_add h.right g.right),?_⟩
  rw [add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm).trans
    (by rw [mul_add]; exact add_le_add h.change g.change)

private lemma mul (h : Pair M x y A B) (g : Pair M z w C E) (hm : 0 ≤ M) :
    Pair M (x*z) (y*w) (A*C) (A*E+B*C) := by
  have ha := (abs_nonneg _).trans h.left
  refine ⟨(abs_mul _ _).trans_le (mul_le_mul h.left g.left (abs_nonneg _) ha),
    (abs_mul _ _).trans_le (mul_le_mul h.right g.right (abs_nonneg _) ha),?_⟩
  rw [show x*z-y*w = x*(z-w)+(x-y)*w by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm).trans ?_
  rw [abs_mul,abs_mul,mul_add,mul_left_comm M |x|,← mul_assoc M |x-y|]
  exact add_le_add (mul_le_mul h.left g.change (by positivity) ha)
    (mul_le_mul h.change g.right (abs_nonneg _) ((by positivity : 0 ≤ M*|x-y|).trans h.change))

end Pair

variable {M s x : ℝ} {d a : ℕ}

private def numerator (d : ℕ) (M x : ℝ) := x*(x+d)/(2*π*M^2)
private def invDen (M u x : ℝ) := (M+|u|)^2 / denominator x u

private lemma numerator_le (hd : 100*(d:ℝ) ≤ M) (hm : 0 < M)
    (h₁ : 0 ≤ x) (h₂ : x ≤ 21/10*M) : |numerator d M x| ≤ 1 := by
  rw [numerator,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  have h₃ : x+d ≤ 22/10*M := by linarith
  linarith only [mul_le_mul h₂ h₃ (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg M),sq_nonneg M]

private lemma numerator_pair (hd : 100*(d:ℝ) ≤ M) (hm : 100 ≤ M)
    (hs : s ∈ Icc (M-1) (2*M+1)) :
    Pair M (numerator d M (s+1)) (numerator d M (s-1)) 1 2 := by
  obtain ⟨hs₁,hs₂⟩ := hs
  have hm₀ : 0 < M := by linarith
  refine ⟨numerator_le hd hm₀ (by linarith) (by linarith),
    numerator_le hd hm₀ (by linarith) (by linarith),?_⟩
  rw [numerator,numerator,← sub_div,
    show (s+1)*(s+1+d)-(s-1)*(s-1+d) = 4*s+2*d by ring,
    abs_of_nonneg (div_nonneg (by linarith) (by positivity)),← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right
    (by linarith : 4*s+2*d ≤ 12*M) hm₀.le,
    mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg M)]

private lemma invDen_le (hm : 0 < M) (hx : 9/10*M ≤ x) (u : ℝ) :
    |invDen M u x| ≤ 6 := by
  have hp := denominator_pos (by linarith : 0 < x) u
  rw [invDen,abs_of_pos (by positivity),div_le_iff₀ hp,denominator]
  have h₀ := pow_le_pow_left₀ (by positivity) hx 2
  have h₁ := sq_nonneg (M-5*|u|)
  rw [show (M-5*|u|)^2 = M^2-10*M*|u|+25*|u|^2 by ring,sq_abs] at h₁
  rw [add_sq,sq_abs]
  linarith only [h₀,h₁,sq_nonneg M]

private lemma invDen_pair (hm : 100 ≤ M) (hx : M-1 ≤ x) (hx' : x ≤ 3*M) (u : ℝ) :
    Pair M (invDen M u (x+1)) (invDen M u (x-1)) 6 108 := by
  have hm₀ : 0 < M := by linarith
  have hp := invDen_le hm₀ (by linarith : 9/10*M ≤ x+1) u
  have hq := invDen_le hm₀ (by linarith : 9/10*M ≤ x-1) u
  have h₁ := denominator_pos (by linarith : 0 < x+1) u
  have h₂ := denominator_pos (by linarith : 0 < x-1) u
  have h : M*|x|/(M+|u|)^2 ≤ 3 := by
    rw [abs_of_pos (by linarith : 0 < x),div_le_iff₀ (by positivity)]
    nlinarith [show M ≤ M+|u| by simp]
  refine ⟨hp,hq,?_⟩
  have he : invDen M u (x+1)-invDen M u (x-1) =
      -(x/(M+|u|)^2)*invDen M u (x+1)*invDen M u (x-1) := by
    unfold invDen
    field_simp
    rw [denominator,denominator]
    ring
  rw [he,abs_mul,abs_mul,abs_neg,abs_div,abs_of_pos (by positivity : 0 < (M+|u|)^2),
    ← mul_assoc,← mul_assoc,←mul_div_assoc]
  calc
    _ ≤ 3*6*6 := by gcongr
    _ = (108:ℝ) := by norm_num


private def factor (j : Fin 2) (M u x : ℝ) :=
  if j = 0 then 1 else
    2*u/(M+|u|) * (invDen M u (x-1) + invDen M u (x+1))

private def normalized (d a : ℕ) (j : Fin 2) (M u x : ℝ) :=
  numerator d M x * invDen M u (x+a-1) * invDen M u (x+a+1) * factor j M u (x+a)

private lemma normal_eq (d a : ℕ) (j : Fin 2) (hm : 0 < M) (u x : ℝ) :
    widthGreen d a j x u =
      M^2/((d:ℝ)*(M+|u|)^(4+j.val)) * normalized d a j M u x := by
  have hu : 0 < M+|u| := by positivity
  fin_cases j <;>
    norm_num [widthGreen,normalized,rational,factor,numerator,invDen,div_eq_mul_inv,
      mul_inv,inv_pow] <;> field_simp

private lemma normal_pair (hd : 100*(d:ℝ) ≤ M) (hm : 100 ≤ M) (ha : 1 ≤ a)
    (ha' : a ≤ d) (hs : s ∈ Icc (M-1) (2*M+1)) (j : Fin 2) (u : ℝ) :
    Pair M (normalized d a j M u (s+1)) (normalized d a j M u (s-1)) 864 48384 := by
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have h₂ : (a:ℝ) ≤ d := by exact_mod_cast ha'
  have hm₀ : 0 < M := by linarith
  have hv := invDen_pair hm (x:=s+a-1) (by linarith [hs.1]) (by linarith [hs.2]) u
  have hw := invDen_pair hm (x:=s+a+1) (by linarith [hs.1]) (by linarith [hs.2]) u
  have ht : Pair M (2*u/(M+|u|)) (2*u/(M+|u|)) 2 0 := by
    have hu : |2*u/(M+|u|)| ≤ 2 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < M+|u|),abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by positivity)]
      linarith
    exact ⟨hu,hu,by simp⟩
  rw [show s+a-1+1 = s+1+a-1 by ring,show s+a-1-1 = s-1+a-1 by ring] at hv
  rw [show s+a+1+1 = s+1+a+1 by ring,show s+a+1-1 = s-1+a+1 by ring] at hw
  have hf : Pair M (factor j M u (s+1+a)) (factor j M u (s-1+a)) 24 432 := by
    by_cases hj : j = 0
    · simp only [factor,hj,↓reduceIte]
      exact ⟨by norm_num,by norm_num,by simp⟩
    have hq := ht.mul (hv.add hw hm₀.le) hm₀.le
    norm_num at hq
    simpa [factor,hj] using hq
  have hh := (((numerator_pair hd hm hs).mul hv hm₀.le).mul hw hm₀.le).mul hf hm₀.le
  norm_num at hh
  exact hh

theorem weight (hd : 100*(d:ℝ) ≤ M) (hm : 100 ≤ M) (ha : 1 ≤ a) (ha' : a ≤ d)
    {C : Cutoff} (hc : Derivatives C) (j : Fin 2) (u s : ℝ) :
    |widthWeight C d a j M s u| ≤ 3000000/((d:ℝ)*(M+|u|)^(4+j.val)) := by
  have hm₀ : 0 < M := by linarith
  by_cases hs : s ∈ Icc (M-1) (2*M+1)
  swap
  · rw [widthWeight_zero C d a j hm₀ hs u,abs_zero]
    positivity
  let p := normalized d a j M u (s+1)
  let q := normalized d a j M u (s-1)
  let D := (d:ℝ)*(M+|u|)^(4+j.val)
  have hD : 0 < D := by
    have h₀ : 0 < d := by omega
    unfold D
    positivity
  have h := normal_pair hd hm ha ha' hs j u
  obtain ⟨h₁,h₂⟩ := hc.step hm₀ s
  let r := C.atScale M (s+1)-C.atScale M s
  let t := C.atScale M (s+1)+C.atScale M (s-1)-2*C.atScale M s
  have hr : |r| ≤ 16/M := h₁
  have ht : |t| ≤ 1600/M^2 := h₂
  have hg : |p-q| ≤ 48384/M := (le_div_iff₀' hm₀).mpr h.change
  have hq : |q| ≤ 864 := h.right
  have he : widthWeight C d a j M s u = M^2/D*(t*q+r*(p-q)) := by
    rw [widthWeight,normal_eq d a j hm₀,normal_eq d a j hm₀]
    unfold p q D t r
    ring
  change _ ≤ 3000000/D
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < M^2/D)]
  calc
    _ ≤ M^2/D*(|t*q|+|r*(p-q)|) := by gcongr; exact abs_add_le _ _
    _ ≤ M^2/D*(1600/M^2*864+16/M*(48384/M)) := by rw [abs_mul,abs_mul]; gcongr
    _ ≤ _ := by field_simp; norm_num

end Green
end Kpz.Headline.Static.Comparison
