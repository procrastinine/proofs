module

public import Kpz.Profile.WaveSphereLimit
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Local errors under dyadic refinement

The second order difference between a pair of successive boundary
steps and a single step is a sum of three skew terms. Each term is
linear in the new vertex and vanishes when the old and new vertices
agree. This is the cancellation needed for conditional expectations.
Long edges are temporarily assigned the identity matrix.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

variable {n : ℕ} {u v w : Vec n} {q : ℂ}

namespace Steps

def alpha (q : ℂ) := q/2
def beta (q : ℂ) := alpha q * (1-alpha q)
def width (u v w : Vec n) := max (max (dist u v) (dist v w)) (dist u w)

lemma width_bounds (u v w : Vec n) :
    dist u v ≤ width u v w ∧ dist v w ≤ width u v w ∧ dist u w ≤ width u v w :=
  ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),le_max_right _ _⟩

lemma width_nonneg (u v w : Vec n) : 0 ≤ width u v w :=
  dist_nonneg.trans (width_bounds u v w).1

lemma edge_le_two (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : dist u v ≤ 2 := by
  linarith [dist_le_norm_add_norm u v]

lemma width_le (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : width u v w ≤ 2 :=
  max_le (max_le (edge_le_two hu hv) (edge_le_two hv hw)) (edge_le_two hu hw)

lemma width_four (u v w : Vec n) :
    width u v w ^ 4 ≤ dist u v ^ 4 + dist v w ^ 4 + dist u w ^ 4 := by
  rw [width]
  rcases le_total (dist u v) (dist v w) with h|h <;>
    first | rw [max_eq_left h] | rw [max_eq_right h]
  all_goals
    rw [max_def]
    split <;> linarith [show 0 ≤ dist u v ^ 4 by positivity,
      show 0 ≤ dist v w ^ 4 by positivity,show 0 ≤ dist u w ^ 4 by positivity]

lemma alpha_bound (hq : ‖q-1‖ ≤ 14) : ‖alpha q‖ ≤ 8 := by
  rw [alpha,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  have ht := norm_sub_norm_le q 1
  rw [norm_one] at ht
  linarith

lemma beta_bound (hq : ‖q-1‖ ≤ 14) : ‖beta q‖ ≤ 72 := by
  have ha := alpha_bound hq
  rw [beta,norm_mul]
  have hb := norm_sub_le (1:ℂ) (alpha q)
  rw [norm_one] at hb
  nlinarith [norm_nonneg (alpha q),norm_nonneg (1-alpha q)]

private lemma scalar {x : ℂ} (hx : ‖x‖ ≤ 1/2) :
    let r := Complex.sqrt (1-x)
    ‖r⁻¹-1‖ ≤ 2*‖x‖ ∧ ‖r⁻¹-1-x/2‖ ≤ 3*‖x‖^2 := by
  intro r
  have he : r*r = 1-x := sqrt_square _
  have hr : 1/2 < ‖r‖ := by
    have hb := norm_sub_norm_le (1:ℂ) x
    rw [norm_one,← he,norm_mul] at hb
    nlinarith [norm_nonneg r]
  have hn : 0 < ‖r‖ := by linarith
  have hr' : r ≠ 0 := norm_ne_zero_iff.mp hn.ne'
  have hi : ‖r⁻¹‖ ≤ 2 := by
    rw [norm_inv,inv_le_comm₀ hn (by norm_num)]
    exact (show (2:ℝ)⁻¹ = 1/2 by norm_num).le.trans hr.le
  have hd : ‖1-r‖ ≤ ‖x‖ := by
    have hre : 0 ≤ r.re := by
      rw [show r = (1-x) ^ (2⁻¹ : ℂ) from rfl,Complex.cpow_inv_two_re]
      exact Real.sqrt_nonneg _
    have hb := Complex.re_le_norm (1+r)
    rw [Complex.add_re,Complex.one_re] at hb
    have ht : (1-r)*(1+r) = x := by
      rw [sub_mul,one_mul,mul_add,mul_one,he]
      ring
    exact (le_mul_of_one_le_right (norm_nonneg (1-r))
      (show 1 ≤ ‖1+r‖ by linarith)).trans_eq (by rw [← norm_mul,ht])
  constructor
  · rw [show r⁻¹-1 = r⁻¹*(1-r) by rw [mul_sub,mul_one,inv_mul_cancel₀ hr'],norm_mul]
    exact mul_le_mul hi hd (norm_nonneg _) (by norm_num)
  have ht : r⁻¹-1-x/2 = (r⁻¹+1/2)*(1-r)^2 := by
    field_simp
    linear_combination -r*he
  rw [ht,norm_mul,norm_pow]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hd _) (sq_nonneg _) (by norm_num)
  refine (norm_add_le _ _).trans ?_
  norm_num at hi ⊢
  linarith

variable (C : Clifford n)

def delta (u v : Vec n) := C.edge u v - 1
def skew (u v : Vec n) := ((2:ℂ)⁻¹) • (C.edge u v - C.edge v u)

lemma skew_self (u : Vec n) : skew C u u = 0 := by simp [skew]

lemma skew_eq (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    skew C u v = delta C u v + ((dist u v:ℂ)^2 / 2) • (1:Mat C.I) := by
  have he : C.edge v u = (2*⟪u,v⟫) • (1:Mat C.I) - C.edge u v := by
    rw [← C.edge_sum]; abel
  rw [skew,he,← Complex.coe_smul,delta,← Complex.ofReal_pow,dist_eq_norm,norm_sub_sq_real,
    hu,hv]
  push_cast
  module

lemma delta_norm (hu : ‖u‖ = 1) : ‖delta C u v‖ ≤ dist u v := by
  have he : delta C u v = C.G (v-u) * C.G u := by
    rw [map_sub,sub_mul,C.unit _ hu,delta,Clifford.edge]
  rw [he,dist_comm,dist_eq_norm]
  exact (norm_mul_le _ _).trans_eq (by rw [C.G_norm,C.G_norm,hu,mul_one])

lemma delta_pair (hv : ‖v‖ = 1) :
    delta C v w * delta C u v = delta C u w - delta C u v - delta C v w := by
  rw [delta,delta,delta,sub_mul,mul_sub,C.edge_chain _ hv,one_mul,mul_one]
  abel

/-- Long steps are dropped for uniform pathwise estimates. -/
def small (u v : Vec n) (q : ℂ) :=
  if dist u v ≤ 1/100 then C.link u v q else 1

lemma small_hol (u v : Vec n) : Hol 15 (small C u v) := by
  intro q hq
  by_cases h : dist u v ≤ 1/100
  · have hs : short 15 u v := by unfold short; nlinarith [dist_nonneg (x := u) (y := v)]
    rw [show small C u v = C.link u v from funext fun _ => ite_eq_left h]
    exact C.link_differentiable hs hq
  rw [show small C u v = fun _ => (1:Mat C.I) from funext fun _ => ite_eq_right h]
  exact differentiableAt_const _

def increment (u v : Vec n) (q : ℂ) := small C u v q - 1

def correction (u v : Vec n) (q : ℂ) := beta q * (dist u v:ℂ)^2

lemma correction_norm (hq : ‖q-1‖ ≤ 14) :
    ‖correction u v q‖ ≤ 72 * dist u v^2 := by
  rw [correction,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg dist_nonneg]
  exact mul_le_mul_of_nonneg_right (beta_bound hq) (sq_nonneg _)

private lemma correction_half {x : ℂ} {d : ℝ} (hx : ‖x‖ ≤ 72*d^2) :
    ‖x/2‖ ≤ 36*d^2 := by
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith

lemma linear_norm (hu : ‖u‖ = 1) (hq : ‖q-1‖ ≤ 14) :
    ‖alpha q • delta C u v‖ ≤ 8 * dist u v := by
  rw [norm_smul]
  exact mul_le_mul (alpha_bound hq) (delta_norm C hu) (norm_nonneg _) (by norm_num)

lemma taylor (hu : ‖u‖ = 1) (hq : ‖q-1‖ ≤ 14) :
    ‖increment C u v q - alpha q • delta C u v -
      (correction u v q / 2) • (1:Mat C.I)‖ ≤ 100000 * dist u v ^ 3 := by
  let x := correction u v q
  let d := dist u v
  have hd : 0 ≤ d := dist_nonneg
  have hx : ‖x‖ ≤ 72*d^2 := correction_norm hq
  have hl : ‖alpha q • delta C u v‖ ≤ 8*d := linear_norm C hu hq
  by_cases h : d ≤ 1/100
  · have hx' : ‖x‖ ≤ 1/2 := by nlinarith
    obtain ⟨h₁,h₂⟩ := scalar hx'
    let r := Complex.sqrt (1-x)
    have he : increment C u v q - alpha q • delta C u v -
        (x / 2) • (1:Mat C.I) =
        (r⁻¹-1) • (alpha q • delta C u v) + (r⁻¹-1-x/2) • (1:Mat C.I) := by
      have hf : affine (C.edge u v) q = 1 + alpha q • delta C u v := by
        rw [affine,alpha,delta]
        module
      have hg : radicand u v q = 1-x := by
        unfold radicand x correction beta alpha
        ring
      rw [increment,small,ite_eq_left h,Clifford.link,hg,hf]
      change r⁻¹ • _ - _ - _ - _ = _
      module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul (r⁻¹-1-x/2),norm_one,mul_one]
    calc
      _ ≤ 2*(72*d^2)*(8*d) + 3*(72*d^2)^2 := add_le_add
        (mul_le_mul (h₁.trans (by gcongr)) hl (norm_nonneg _) (by positivity))
        (h₂.trans (by gcongr))
      _ ≤ 100000*d^3 := by
        nlinarith [mul_le_of_le_one_right (show 0 ≤ d^3 by positivity)
          (show d ≤ 1 by linarith)]
  rw [increment,small,ite_eq_right h,sub_self,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_smul (correction u v q / 2),norm_one,mul_one]
  have hh : 1/100 ≤ d := le_of_not_ge h
  have ht : d ≤ 100*d^2 := by nlinarith
  have ht' : d^2 ≤ 100*d^3 := by nlinarith [mul_le_mul_of_nonneg_right ht hd]
  change _ ≤ 100000*d^3
  linarith [correction_half hx]

lemma taylor_skew (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hq : ‖q-1‖ ≤ 14) :
    ‖increment C u v q - alpha q ^ 2 • delta C u v -
      beta q • skew C u v‖ ≤ 100000 * dist u v ^ 3 := by
  have he : increment C u v q - alpha q ^ 2 • delta C u v - beta q • skew C u v =
      increment C u v q - alpha q • delta C u v -
      (correction u v q / 2) • (1:Mat C.I) := by
    rw [skew_eq C hu hv,correction,beta]
    module
  rw [he]
  exact taylor C hu hq

lemma increment_linear (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hq : ‖q-1‖ ≤ 14) :
    ‖increment C u v q - alpha q • delta C u v‖ ≤ 300000 * dist u v ^ 2 := by
  have he := taylor (v := v) C hu hq
  have hh := (norm_sub_norm_le _ _).trans he
  rw [norm_smul,norm_one,mul_one] at hh
  have hc := correction_half (correction_norm (u := u) (v := v) hq)
  nlinarith [mul_le_mul_of_nonneg_right (edge_le_two hu hv) (sq_nonneg (dist u v))]

lemma increment_norm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hq : ‖q-1‖ ≤ 14) :
    ‖increment C u v q‖ ≤ 1000000 * dist u v := by
  have hh := (norm_sub_norm_le _ _).trans (increment_linear C hu hv hq)
  nlinarith [linear_norm (v := v) C hu hq,edge_le_two hu hv,
    show 0 ≤ dist u v from dist_nonneg]

lemma small_norm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hq : ‖q-1‖ ≤ 14) :
    ‖small C u v q‖ ≤ 3000000 := by
  have he := increment_norm C hu hv hq
  rw [increment] at he
  have hh := (norm_sub_norm_le _ _).trans he
  rw [norm_one] at hh
  linarith [edge_le_two hu hv]

lemma increment_skew (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hq : ‖q-1‖ ≤ 14) :
    ‖increment C u v q - alpha q • skew C u v‖ ≤ 400000 * dist u v ^ 2 := by
  rw [skew_eq C hu hv,smul_add,← sub_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_one,mul_one,norm_div,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg dist_nonneg,show ‖(2:ℂ)‖ = 2 by norm_num]
  nlinarith [increment_linear C hu hv hq,
    mul_le_mul_of_nonneg_right (alpha_bound hq) (sq_nonneg (dist u v))]

def triangle (u v w : Vec n) := skew C u v + skew C v w - skew C u w

lemma triangle_eq (hv : ‖v‖ = 1) :
    triangle C u v w = ((2:ℂ)⁻¹) •
      ((delta C v w * delta C u v)ᴴ - delta C v w * delta C u v) := by
  rw [delta_pair C hv]
  simp only [delta,conjTranspose_sub,conjTranspose_one,C.edge_adjoint,triangle,skew]
  module

lemma triangle_norm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖triangle C u v w‖ ≤ width u v w ^ 2 := by
  let D := width u v w
  have hh := width_bounds u v w
  have he : ‖delta C v w * delta C u v‖ ≤ D^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul ((delta_norm C hv).trans hh.2.1)
      ((delta_norm C hu).trans hh.1) (norm_nonneg _) (width_nonneg _ _ _))
  rw [triangle_eq C hv,norm_smul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
  have ht := norm_sub_le (delta C v w * delta C u v)ᴴ (delta C v w * delta C u v)
  rw [Matrix.l2_opNorm_conjTranspose] at ht
  change _ ≤ D^2
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num]
  linarith

def jump (u v w : Vec n) (q : ℂ) := small C v w q * small C u v q - small C u w q

private lemma mixed (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hq : ‖q-1‖ ≤ 14) :
    ‖increment C v w q * increment C u v q -
      (alpha q ^ 2) • (delta C v w * delta C u v)‖ ≤
        400000000000 * width u v w ^ 3 := by
  let D := width u v w
  have hh := width_bounds u v w
  have hd := width_nonneg u v w
  have h₁ : ‖alpha q • delta C v w‖ ≤ 8*D :=
    (linear_norm C hv hq).trans (by gcongr; exact hh.2.1)
  have h₂ : ‖increment C u v q‖ ≤ 1000000 * D :=
    (increment_norm C hu hv hq).trans (by gcongr; exact hh.1)
  have h₃ : ‖increment C v w q - alpha q • delta C v w‖ ≤ 300000 * D^2 :=
    (increment_linear C hv hw hq).trans (by gcongr; exact hh.2.1)
  have h₄ : ‖increment C u v q - alpha q • delta C u v‖ ≤ 300000 * D^2 :=
    (increment_linear C hu hv hq).trans (by gcongr; exact hh.1)
  have he := Frame.mul_gap h₁ h₂ h₃ h₄
  rw [smul_mul_smul_comm,← sq] at he
  exact he.trans (by change _ ≤ 400000000000 * D^3; linarith [show 0 ≤ D^3 by positivity])

/-- The quadratic refinement error is a sum of three antisymmetric
increments. The remainder is cubic in the largest chord. -/
theorem jump_skew (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hq : ‖q-1‖ ≤ 14) :
    ‖jump C u v w q - beta q • triangle C u v w‖ ≤
      1000000000000 * width u v w ^ 3 := by
  let D := width u v w
  let err := fun x y => increment C x y q - alpha q ^ 2 • delta C x y - beta q • skew C x y
  let cross := increment C v w q * increment C u v q -
    (alpha q ^ 2) • (delta C v w * delta C u v)
  have he : jump C u v w q - beta q • triangle C u v w =
      cross + err u v + err v w - err u w := by
    dsimp only [err,cross]
    rw [jump,triangle,delta_pair C hv]
    simp only [increment,mul_sub,sub_mul,mul_one,one_mul,smul_add,smul_sub]
    abel
  have ⟨h₁,h₂,h₃⟩ := width_bounds u v w
  have hn : 0 ≤ D := width_nonneg _ _ _
  have hm : ‖cross‖ ≤ 400000000000 * D^3 := mixed C hu hv hw hq
  have hx : ‖err u v‖ ≤ 100000 * D^3 :=
    (taylor_skew C hu hv hq).trans (by gcongr)
  have hy : ‖err v w‖ ≤ 100000 * D^3 :=
    (taylor_skew C hv hw hq).trans (by gcongr)
  have hz : ‖err u w‖ ≤ 100000 * D^3 :=
    (taylor_skew C hu hw hq).trans (by gcongr)
  rw [he]
  change _ ≤ 1000000000000 * D^3
  linarith only [norm_sub_le (cross + err u v + err v w) (err u w),
    norm_add_le (cross + err u v) (err v w),norm_add_le cross (err u v),hm,hx,hy,hz,
    show 0 ≤ D^3 by positivity]

lemma jump_norm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hq : ‖q-1‖ ≤ 14) :
    ‖jump C u v w q‖ ≤ 3000000000000 * width u v w ^ 2 := by
  have he := (norm_sub_norm_le _ _).trans (jump_skew C hu hv hw hq)
  rw [norm_smul] at he
  have ht := mul_le_mul (beta_bound hq) (triangle_norm (w := w) C hu hv)
    (norm_nonneg _) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right (width_le hu hv hw) (sq_nonneg (width u v w))]

end Steps
end Kpz.Profile.Sphere
