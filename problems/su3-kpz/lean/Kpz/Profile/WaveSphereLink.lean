module

public import Kpz.Profile.WaveSphereClifford
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# The normalized matrix on one oriented edge

The numerator is affine in the spectral parameter. Its reversal
is the inverse up to a scalar which depends only on the edge length.
For short edges a single square root works throughout the spectral
disk. On a spherical square the scalar factors cancel from the
interchange relation.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {u v w : Vec n} {q z : ℂ} {r : ℝ}

/-- The spectral disk in the coordinate centred at one. -/
def disk (r : ℝ) : Set ℂ := Metric.ball 1 r

lemma mem_disk : q ∈ disk r ↔ ‖q-1‖ < r := by
  rw [disk,Metric.mem_ball,dist_eq_norm]

lemma zero_mem_disk (hr : 1 < r) : (0:ℂ) ∈ disk r := by
  simpa [mem_disk] using hr

lemma two_mem_disk (hr : 1 < r) : (2:ℂ) ∈ disk r := by
  rw [mem_disk,show (2:ℂ)-1 = 1 by norm_num,norm_one]
  exact hr

lemma conj_mem_disk (hq : q ∈ disk r) : conj q ∈ disk r := by
  simpa only [mem_disk,map_sub,map_one,Complex.norm_conj] using
    (show ‖conj (q-1)‖ < r by rwa [Complex.norm_conj,← mem_disk])

def short (r : ℝ) (u v : Vec n) : Prop := (1+r^2) * dist u v ^ 2 < 4

lemma short_symm (h : short r u v) : short r v u := by
  rwa [short,dist_comm]

def radicand (u v : Vec n) (q : ℂ) :=
  1 - (1-q/2)*(q/2)*(dist u v : ℂ)^2

lemma radicand_eq (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (q : ℂ) :
    radicand u v q = 1 - 2*(1-q/2)*(q/2)*(1-(⟪u,v⟫:ℂ)) := by
  rw [radicand,← Complex.ofReal_pow,dist_eq_norm,norm_sub_sq_real,hu,hv]
  push_cast
  ring

lemma radicand_symm (u v : Vec n) (q : ℂ) : radicand v u q = radicand u v q := by
  rw [radicand,radicand,dist_comm]

lemma radicand_slit (h : short r u v) (hq : q ∈ disk r) :
    radicand u v q ∈ Complex.slitPlane := by
  have hr := mem_disk.mp hq
  have he : radicand u v q = 1 + (((q-1)^2-1)*(dist u v:ℂ)^2 / 4) := by
    unfold radicand
    ring
  rw [he]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,
    show ‖(4:ℂ)‖ = 4 by norm_num,div_lt_iff₀ (by norm_num : (0:ℝ)<4),one_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_one,add_comm]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hr.le _) _

lemma sqrt_square (x : ℂ) : Complex.sqrt x * Complex.sqrt x = x := by
  rw [← sq,Complex.sqrt,← Complex.cpow_mul_nat]
  norm_num

lemma sqrt_ne {x : ℂ} (h : x ≠ 0) : Complex.sqrt x ≠ 0 := by
  rw [Complex.sqrt,Complex.cpow_ne_zero_iff]
  exact Or.inl h

lemma sqrt_conj {x : ℂ} (h : x ∈ Complex.slitPlane) :
    conj (Complex.sqrt (conj x)) = Complex.sqrt x := by
  rw [Complex.sqrt,Complex.sqrt,← Complex.cpow_conj _ _ (Complex.slitPlane_arg_ne_pi h)]
  simp only [map_inv₀,map_ofNat]

def affine (A : Mat ι) (q : ℂ) := (1-q/2) • (1 : Mat ι) + (q/2) • A

lemma affine_product (A B : Mat ι) (q z : ℂ) :
    affine B z * affine A q =
      ((1-z/2)*(1-q/2)) • (1 : Mat ι) +
      ((1-z/2)*(q/2)) • A + ((z/2)*(1-q/2)) • B + ((z/2)*(q/2)) • (B*A) := by
  simp only [affine,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    mul_one,one_mul,smul_smul,mul_comm]
  abel

lemma affine_cross {A B A' B' : Mat ι} (hs : A+B = A'+B') (hp : B'*A = A'*B)
    (hq : q*z = q+z) :
    affine B' z * affine A q = affine A' q * affine B z := by
  have he : (z/2)*(1-q/2) = -((1-z/2)*(q/2)) := by
    linear_combination -hq/2
  have hb : B' = A+B-A' := by rw [hs]; abel
  rw [affine_product,affine_product,hp,mul_comm (1-q/2) (1-z/2),
    mul_comm (q/2) (z/2),mul_comm (1-q/2) (z/2),mul_comm (q/2) (1-z/2),he,hb]
  simp only [neg_smul,smul_sub,smul_add]
  abel

namespace Clifford

variable (R : Clifford n)

def link (u v : Vec n) (q : ℂ) :=
  (Complex.sqrt (radicand u v q))⁻¹ • affine (R.edge u v) q

lemma link_zero (u v : Vec n) : R.link u v 0 = 1 := by
  simp [link,radicand,affine]

lemma link_two (u v : Vec n) : R.link u v 2 = R.edge u v := by
  simp [link,radicand,affine]

theorem lax (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hq : q*z = q+z) :
    R.link v (reflect u v w) z * R.link u v q =
      R.link w (reflect u v w) q * R.link u w z := by
  have h₁ : radicand v (reflect u v w) z = radicand u w z := by
    rw [radicand,radicand,(reflect_edges u hu hv hw).1]
  have h₂ : radicand w (reflect u v w) q = radicand u v q := by
    rw [radicand,radicand,(reflect_edges u hu hv hw).2]
  simp only [link,h₁,h₂,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [affine_cross (R.square_sum u v w) (R.square_product u hv hw) hq,mul_comm
    (Complex.sqrt (radicand u w z))⁻¹]

lemma affine_reverse (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (q : ℂ) :
    affine (R.edge v u) q * affine (R.edge u v) q = radicand u v q • (1 : Mat R.I) := by
  rw [affine_product,R.edge_inverse hu hv,mul_comm (q/2) (1-q/2),
    add_assoc (((1-q/2)*(1-q/2)) • (1 : Mat R.I)),← smul_add,R.edge_sum,
    ← Complex.coe_smul (2*⟪u,v⟫),smul_smul,← add_smul,← add_smul,radicand_eq hu hv]
  congr 1
  push_cast
  ring

lemma reverse (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : radicand u v q ≠ 0) :
    R.link v u q * R.link u v q = 1 := by
  rw [link,link,radicand_symm u v,Matrix.smul_mul,Matrix.mul_smul,
    R.affine_reverse hu hv,smul_smul,smul_smul,← mul_inv, sqrt_square,
    inv_mul_cancel₀ h,one_smul]

lemma adjoint (u v : Vec n) (h : radicand u v q ∈ Complex.slitPlane) :
    (R.link u v (conj q))ᴴ = R.link v u q := by
  have he : radicand u v (conj q) = conj (radicand u v q) := by
    simp only [radicand,map_sub,map_one,map_mul,map_div₀,map_ofNat,map_pow,Complex.conj_ofReal]
  rw [link,link,radicand_symm u v,he,conjTranspose_smul,Complex.star_def,
    map_inv₀,sqrt_conj h,affine,affine,conjTranspose_add,conjTranspose_smul,
    conjTranspose_smul,conjTranspose_one,R.edge_adjoint]
  simp

lemma reality (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : short r u v) (hq : q ∈ disk r) :
    (R.link u v (conj q))ᴴ * R.link u v q = 1 := by
  have he := radicand_slit h hq
  rw [R.adjoint u v he,R.reverse hu hv (Complex.slitPlane_ne_zero he)]

lemma link_differentiable (h : short r u v) (hq : q ∈ disk r) :
    DifferentiableAt ℂ (R.link u v) q := by
  have he := radicand_slit h hq
  have hd : DifferentiableAt ℂ (radicand u v) q := by
    unfold radicand
    fun_prop
  have hs : DifferentiableAt ℂ (fun t => Complex.sqrt (radicand u v t)) q :=
    (Complex.differentiableAt_sqrt he).comp q hd
  exact (hs.inv (sqrt_ne (Complex.slitPlane_ne_zero he))).smul
    (by unfold affine; fun_prop)

lemma det_reverse (hu : ‖u‖ = 1) (v : Vec n) (q : ℂ) :
    (R.link v u q).det = (R.link u v q).det := by
  have he : R.G u * R.link u v q = R.link v u q * R.G u := by
    simp only [link,radicand_symm u v,affine,edge,Matrix.mul_smul,Matrix.smul_mul,
      mul_add,add_mul,mul_one,one_mul,mul_assoc]
  have hi : R.G u * R.link u v q * R.G u = R.link v u q := by
    rw [he,mul_assoc,R.unit u hu,mul_one]
  rw [← hi,det_mul,det_mul,mul_right_comm,← det_mul,R.unit u hu,det_one,one_mul]

theorem link_det (hr : 1 < r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : short r u v) (hq : q ∈ disk r) : (R.link u v q).det = 1 := by
  let f := fun z => (R.link u v z).det
  have hd : Continuous (Matrix.det : Mat R.I → ℂ) := continuous_id.matrix_det
  have hc : ContinuousOn f (disk r) :=
    fun _ hz => (hd.continuousAt.comp (R.link_differentiable h hz).continuousAt).continuousWithinAt
  have he : EqOn (f ^ 2) ((fun _ : ℂ => (1 : ℂ)) ^ 2) (disk r) := by
    intro z hz
    simp only [Pi.pow_apply,f,sq,one_mul]
    calc
      _ = (R.link v u z).det * (R.link u v z).det := by rw [R.det_reverse hu]
      _ = 1 := by rw [← det_mul,R.reverse hu hv
                       (Complex.slitPlane_ne_zero (radicand_slit h hz)),det_one]
  exact (convex_ball (1:ℂ) r).isPreconnected.eq_of_sq_eq hc continuousOn_const he
    (fun _ => one_ne_zero) (zero_mem_disk hr) (by simp [f,link_zero]) hq

end Clifford
end Kpz.Profile.Sphere
