import Kpz.Profile.WaveSphereTaylor
import Kpz.Profile.ScatterGapForms
import Kpz.Profile.ScatterTransport

/-!
# The error energy on one coarse interval

Adding the coarse product's squared norm times the mesh to the
squared discrepancy gives a nonnegative quantity. Up to linear
angular increments, its growth is bounded by a constant times the
mesh and the fourth powers of the three chords divided by the mesh.
-/

noncomputable section

open Matrix Real Filter MeasureTheory
open Kpz.CurrentBound Kpz.Profile.Casimir Kpz.Profile.Scatter.Gap
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere.Steps

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n : ℕ} {u v w : Vec n} {q : ℂ} {h : ℝ}

private lemma scalar_growth {x y d a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (ha' : a ≤ 10000000000000*d*x + 10000000000000*d^2*y)
    (hb : b ≤ 10000000000000*d^2*x + 10000000000000*d^3*y) :
    a^2 + 2*x*b ≤ 10^28 * (d^2*x^2+d^4*y^2) := by
  have ha'' := pow_le_pow_left₀ ha ha' 2
  have hb' := mul_le_mul_of_nonneg_left hb hx
  linarith only [ha'',hb',sq_nonneg (d*x),sq_nonneg (d^2*y),
    sq_nonneg (d*x-d^2*y)]

private lemma one_growth (X Y A B U V : Mat ι) {d : ℝ}
    (ha : ‖A‖ ≤ 10000000000000*d) (hb : ‖B‖ ≤ 10000000000000*d^2)
    (hu : ‖A-U‖ ≤ 10000000000000*d^2) (hv : ‖B-V‖ ≤ 10000000000000*d^3) :
    hn (X + (A*X+B*Y))^2 ≤ hn X^2 + 2*pair X (U*X+V*Y) +
      10^28 * (d^2*hn X^2 + d^4*hn Y^2) := by
  let T := A*X+B*Y
  let J := U*X+V*Y
  have ht : hn T ≤ 10000000000000*d*hn X + 10000000000000*d^2*hn Y :=
    (hn_add_le _ _).trans (add_le_add
      ((left_hn A X).trans (mul_le_mul_of_nonneg_right ha (hn_nonneg X)))
      ((left_hn B Y).trans (mul_le_mul_of_nonneg_right hb (hn_nonneg Y))))
  have hj : hn (T-J) ≤ 10000000000000*d^2*hn X + 10000000000000*d^3*hn Y := by
    rw [show T-J=(A-U)*X+(B-V)*Y by unfold T J; rw [sub_mul,sub_mul]; abel]
    exact (hn_add_le _ _).trans (add_le_add
      ((left_hn _ _).trans (mul_le_mul_of_nonneg_right hu (hn_nonneg X)))
      ((left_hn _ _).trans (mul_le_mul_of_nonneg_right hv (hn_nonneg Y))))
  have he : hn (X+T)^2 = hn X^2 + 2*pair X T + hn T^2 := by
    rw [← pair_self,pair_add_left,pair_add X X T,pair_add T X T,pair_self,pair_self,pair_symm T X]
    ring
  have hg := scalar_growth (hn_nonneg X) (hn_nonneg T) ht hj
  have hh := pair_le X (T-J)
  rw [pair_sub] at hh
  change hn (X+T)^2 ≤ hn X^2 + 2*pair X J + _
  linarith only [he,hg,hh]

def energy (h : ℝ) (F P : Mat ι) := hn (F-P)^2+h*hn P^2

omit [DecidableEq ι] [Nonempty ι] in
lemma energy_nonneg (hh : 0 ≤ h) (F P : Mat ι) : 0 ≤ energy h F P :=
  add_nonneg (sq_nonneg _) (mul_nonneg hh (sq_nonneg _))

lemma error_square_le (hh : 0 ≤ h) (F P : Mat ι) : ‖F-P‖^2 ≤ energy h F P :=
  (pow_le_pow_left₀ (norm_nonneg _) (Scatter.operator_le_hn _) 2).trans
    (le_add_of_nonneg_right (mul_nonneg hh (sq_nonneg _)))

variable (C : Clifford n)

def angular (h : ℝ) (F P : Mat C.I) (a b : ℂ) (u v : Vec n) :=
  2*pair (F-P) ((a • skew C u v)*(F-P)+(b • skew C u v)*P) +
    2*h*pair P ((a • skew C u v)*P)

lemma angular_self (F P : Mat C.I) (a b : ℂ) (u : Vec n) :
    angular C h F P a b u u = 0 := by
  simp [angular,skew_self,pair]

lemma angular_linear (F P : Mat C.I) (a b : ℂ) (u : Vec n) :
    IsLinearMap ℝ (angular C h F P a b u) := by
  constructor
  · intro x y
    have he : skew C u (x+y) = skew C u x + skew C u y := by
      simp only [skew,Clifford.edge,map_add,mul_add,add_mul,smul_add,smul_sub]
      abel
    simp only [angular,he,smul_add,add_mul,pair_add]
    ring
  intro c x
  have he : skew C u (c • x) = (c:ℂ) • skew C u x := by
    simp only [skew,Clifford.edge,map_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
    rw [← Complex.coe_smul,smul_comm]
  simp only [angular,he,smul_comm a (c:ℂ),smul_comm b (c:ℂ),Matrix.smul_mul,
    pair_add,pair_smul,smul_eq_mul]
  ring

private lemma deterministic_growth {h d x y : ℝ} (hh : 0 < h) :
    10^28 * (d^2*x^2+d^4*y^2) + h*(10^28 * d^2*y^2) ≤
      10^29 * (h+d^4/h) * (x^2+h*y^2) := by
  have he : d^2 ≤ h+d^4/h := by
    field_simp
    nlinarith [sq_nonneg (h-d^2),sq_nonneg h,sq_nonneg (d^2)]
  have ht := mul_le_mul_of_nonneg_right he (sq_nonneg x)
  have hu := mul_le_mul_of_nonneg_right he (mul_nonneg hh.le (sq_nonneg y))
  have hv : d^4*y^2 ≤ (h+d^4/h) * (x^2+h*y^2) := by
    calc
      _ = d^4/h * (h*y^2) := by field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hh.le) (le_add_of_nonneg_left (sq_nonneg _))
        (by positivity) (by positivity)
  have hn : 0 ≤ (h+d^4/h)*(x^2+h*y^2) := by positivity
  linarith only [ht,hu,hv,hn]

def drift (h : ℝ) (F P : Mat C.I) (q : ℂ) (u v w : Vec n) :=
  angular C h F P (alpha q) (-beta q) u w +
    angular C h F P 0 (beta q) u v + angular C h F P 0 (beta q) v w

private lemma drift_eq (F P : Mat C.I) :
    drift C h F P q u v w =
      2*pair (F-P) ((alpha q • skew C u w)*(F-P)+(beta q • triangle C u v w)*P) +
      2*h*pair P ((alpha q • skew C u w)*P) := by
  have hz : ∀ A : Mat C.I, pair A 0 = 0 := fun _ => by simp [pair]
  simp only [drift,angular,triangle,zero_smul,zero_mul,zero_add,neg_smul,neg_mul,
    ← sub_eq_add_neg,smul_add,smul_sub,add_mul,sub_mul,pair_add,pair_sub,hz]
  ring

theorem growth (F P : Mat C.I) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hq : ‖q-1‖ ≤ 14) (hh : 0 < h) :
    energy h (small C v w q * (small C u v q * F)) (small C u w q * P) ≤
      energy h F P + drift C h F P q u v w +
        10^29 * (h+width u v w^4/h) * energy h F P := by
  let D := width u v w
  let A := increment C u w q
  let B := jump C u v w q
  let U := alpha q • skew C u w
  let V := beta q • triangle C u v w
  let X := F-P
  have hd : 0 ≤ D := width_nonneg _ _ _
  have hd' : D ≤ 2 := width_le hu hv hw
  have he : dist u w ≤ D := (width_bounds _ _ _).2.2
  have hA : ‖A‖ ≤ 1000000*D :=
    (increment_norm C hu hw hq).trans (by gcongr)
  have hB : ‖B‖ ≤ 3000000000000*D^2 := jump_norm C hu hv hw hq
  have hU : ‖A-U‖ ≤ 400000*D^2 :=
    (increment_skew C hu hw hq).trans (by gcongr)
  have hV : ‖B-V‖ ≤ 1000000000000*D^3 := jump_skew C hu hv hw hq
  have hX := one_growth (d := D) X P (A+B) B U V
    ((norm_add_le _ _).trans (by nlinarith))
    (hB.trans (by nlinarith [sq_nonneg D]))
    (by rw [add_sub_right_comm]; exact (norm_add_le _ _).trans (by nlinarith [sq_nonneg D]))
    (hV.trans (by linarith [show 0 ≤ D^3 by positivity]))
  have hP := one_growth (d := D) P 0 A 0 U 0
    (hA.trans (by linarith)) (by rw [norm_zero]; positivity)
    (hU.trans (by nlinarith [sq_nonneg D])) (by rw [sub_zero,norm_zero]; positivity)
  have hP0 : hn (0:Mat C.I) = 0 := by simp [hn]
  simp only [add_zero,hP0,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero] at hP
  have hx : small C v w q * (small C u v q * F) - small C u w q * P =
      X + ((A+B)*X + B*P) := by
    unfold X A B increment jump
    noncomm_ring
  have hp : small C u w q * P = P + A*P := by
    rw [show A = small C u w q-1 from rfl,sub_mul,one_mul]
    abel
  rw [energy,hx,hp,energy,drift_eq]
  have hsum := deterministic_growth (d := D) (x := hn X) (y := hn P) hh
  change hn (X+((A+B)*X+B*P))^2 + h*hn (P+A*P)^2 ≤ hn X^2+h*hn P^2 +
    (2*pair X (U*X+V*P) + 2*h*pair P (U*P)) + 10^29 * (h+D^4/h) * (hn X^2+h*hn P^2)
  linarith only [hX,mul_le_mul_of_nonneg_left hP hh.le,hsum]

end Kpz.Profile.Sphere.Steps
