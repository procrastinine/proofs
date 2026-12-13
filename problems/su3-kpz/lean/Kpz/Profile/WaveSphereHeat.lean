module

public import Kpz.Profile.WaveSphereRegression
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Spherical heat transitions and the moment assumptions

In ambient dimension `n`, the spherical heat semigroup multiplies
harmonics of degree `l` by the exponential of `-l(l+n-2)t/2`. The
linear and traceless quadratic harmonics determine the two conditional
moments needed to control the reflection scheme.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped Laplacian
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

variable {n : ℕ}

open scoped ContDiff in
/-- A homogeneous harmonic function on Euclidean space, whose
restriction to the sphere is a spherical harmonic of degree `l`. -/
structure Mode (l : ℕ) (f : Vec n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  scale : ∀ a : ℝ, ∀ x : Vec n, f (a • x) = a^l * f x
  harmonic : Δ f = 0

namespace Mode

lemma linear (L : Vec n →L[ℝ] ℝ) : Mode 1 (fun x => L x) := by
  refine ⟨L.contDiff,fun a x => by rw [pow_one,map_smul,smul_eq_mul],?_⟩
  have hf : fderiv ℝ (fun x => L x) = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun _ ℝ)]
  ext x
  simp [iteratedFDeriv_two_apply,hf]

lemma quadratic (B : Vec n →L[ℝ] Vec n →L[ℝ] ℝ)
    (hb : ∑ i : Fin n, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0) :
    Mode 2 (fun x => B x x) := by
  refine ⟨B.contDiff.clm_apply contDiff_id,?_,?_⟩
  · intro a x
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have hf : fderiv ℝ (fun x => B x x) = (B+B.flip : Vec n →L[ℝ] Vec n →L[ℝ] ℝ) := by
    funext x
    exact (B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv
  have hg : ∀ x : Vec n, fderiv ℝ (fderiv ℝ (fun x => B x x)) x = B+B.flip := by
    intro x
    rw [hf]
    exact (B+B.flip).hasFDerivAt.fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun _ ℝ)]
  ext x
  simp [iteratedFDeriv_two_apply,hg,EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.flip_apply,Finset.sum_add_distrib,hb]

def offset (i j : Fin n) : ℝ := if i=j then (n:ℝ)⁻¹ else 0

def pair (i j : Fin n) : Vec n →L[ℝ] Vec n →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j) - offset i j • innerSL ℝ

lemma pair_apply (i j : Fin n) (x : Vec n) :
    pair i j x x = x i*x j - offset i j*‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

lemma pair_mode (i j : Fin n) : Mode 2 (fun x => pair i j x x) := by
  apply quadratic
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
  simp_rw [pair_apply]
  simp [PiLp.single_apply,Finset.sum_sub_distrib,offset,hne]

lemma coordinates (x y : Vec n) : ∑ i, x i*y i = ⟪x,y⟫ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply]

lemma pair_sum (x y : Vec n) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ∑ i, ∑ j, x i*x j*pair i j y y = ⟪x,y⟫^2 - (n:ℝ)⁻¹ := by
  have hz : ∑ i, x i*x i = 1 := by rw [coordinates,real_inner_self_eq_norm_sq,hx,one_pow]
  rw [← coordinates,sq,Finset.sum_mul_sum]
  have hd : ∑ i, ∑ j, x i*x j*offset i j = (n:ℝ)⁻¹ := by
    simp [offset,← Finset.sum_mul,hz]
  conv_rhs => rhs; rw [← hd]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pair_apply,hy]
  ring

lemma chord (x y : Vec n) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    dist x y ^ 4 = 4*(1+(n:ℝ)⁻¹) + (-8)*⟪x,y⟫ +
      4*(⟪x,y⟫^2-(n:ℝ)⁻¹) := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,dist_eq_norm,norm_sub_sq_real,hx,hy]
  ring

end Mode

namespace Path

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {X : Path Ω n} {H s t h : ℝ} {A : Set Ω}
  {v : ℝ}

/-- Time-rescaling of a continuous spherical process. -/
def clock (X : Path Ω n) (v : ℝ) : Path Ω n :=
  ⟨fun t => X.x (v*t),fun t => X.unit (v*t)⟩

def clockFiltration (ℱ : Filtration ℝ mΩ) (hv : 0 ≤ v) : Filtration ℝ mΩ :=
  ⟨fun t => ℱ (v*t),fun _ _ h => ℱ.mono (mul_le_mul_of_nonneg_left h hv),fun _ => ℱ.le _⟩

def multiplier (n l : ℕ) (h : ℝ) :=
  Real.exp (-((l:ℝ)*(l+(n:ℝ)-2))*h/2)

/-- Spherical Brownian transition law in the harmonic basis. Speed
one corresponds to generator one half of the spherical Laplacian.
A general speed permits a fixed prefactor in the dyadic mesh. -/
structure Heat (X : Path Ω n) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (v : ℝ) : Prop where
  speed : 0 ≤ v
  adapted : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t] (X.x t)
  continuous : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X.x t ω) (Ici 0)
  transition : ∀ l : ℕ, ∀ f : Vec n → ℝ, Mode l f → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    μ[fun ω => f (X.x t ω) | ℱ s] =ᵐ[μ] fun ω => multiplier n l (v*(t-s)) * f (X.x s ω)

namespace Heat

omit [IsProbabilityMeasure μ] in
lemma speedup (hX : X.Heat μ ℱ 1) (hv : 0 ≤ v) :
    (X.clock v).Heat μ (clockFiltration ℱ hv) v := by
  refine ⟨hv,fun t ht => hX.adapted _ (mul_nonneg hv ht),?_,?_⟩
  · filter_upwards [hX.continuous] with ω h
    exact h.comp (continuous_const.mul continuous_id).continuousOn
      (fun _ ht => mul_nonneg hv ht)
  intro l f hf s t hs ht
  have he := hX.transition l f hf _ _ (mul_nonneg hv hs) (mul_le_mul_of_nonneg_left ht hv)
  rwa [one_mul,← mul_sub] at he

omit [IsProbabilityMeasure μ] in
lemma obs (hX : X.Heat μ ℱ v) (ht : 0 ≤ t) : CompactObservable (ℱ t) (X.x t) :=
  CompactObservable.of_bound (hX.adapted _ ht) (fun ω => (X.unit _ ω).le)

lemma first (hX : X.Heat μ ℱ v) (hs : 0 ≤ s) (ht : s ≤ t) :
    μ[X.x t | ℱ s] =ᵐ[μ] fun ω => multiplier n 1 (v*(t-s)) • X.x s ω := by
  have hi := ((hX.obs (hs.trans ht)).mono (ℱ.le _)).integrable μ
  have he : ∀ i : Fin n, ∀ᵐ ω ∂μ, (μ[X.x t | ℱ s] ω) i =
      multiplier n 1 (v*(t-s)) * X.x s ω i := by
    intro i
    exact ((EuclideanSpace.proj i).comp_condExp_comm (m := ℱ s) hi).trans
      (hX.transition _ _ (Mode.linear _) s t hs ht)
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact PiLp.ext (hω)

private lemma kernel (hX : X.Heat μ ℱ v) (hs : 0 ≤ s) (ht : s ≤ t)
    {ι : Type} [Fintype ι] {l : ℕ} (f g : ι → Vec n → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Mode l (g i))
    (P : Vec n → Vec n → ℝ) (c : ℝ)
    (hp : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ∑ i, f i x * g i y = P x y)
    (hc : ∀ x, ‖x‖ = 1 → P x x = c) :
    let J := fun ω => P (X.x s ω) (X.x t ω)
    Integrable J μ ∧ μ[J | ℱ s] =ᵐ[μ] fun _ => multiplier n l (v*(t-s)) * c := by
  intro J
  let F := fun (i : ι) ω => f i (X.x s ω)
  let G := fun (i : ι) ω => g i (X.x t ω)
  let Y := fun i => F i * G i
  have hF : ∀ i, CompactObservable (ℱ s) (F i) := fun i => (hX.obs hs).map (hf i)
  have hG : ∀ i, CompactObservable mΩ (G i) := fun i =>
    ((hX.obs (hs.trans ht)).mono (ℱ.le _)).map (hg i).smooth.continuous
  have hY : ∀ i, Integrable (Y i) μ := fun i =>
    ((((hF i).mono (ℱ.le _)).prod (hG i)).map
      (show Continuous (fun z : ℝ × ℝ => z.1*z.2) by fun_prop)).integrable μ
  have he : J = ∑ i, Y i := by
    funext ω
    simp only [Finset.sum_apply,Y,Pi.mul_apply,F,G]
    exact (hp _ _ (X.unit _ ω) (X.unit _ ω)).symm
  rw [he]
  refine ⟨integrable_finsetSum' _ (fun i _ => hY i),?_⟩
  have hh : ∀ i, ∀ᵐ ω ∂μ, μ[Y i | ℱ s] ω =
      F i ω*(multiplier n l (v*(t-s)) * g i (X.x s ω)) := by
    intro i
    have h := condExp_mul_of_stronglyMeasurable_left (hF i).measurable.stronglyMeasurable
      (hY i) ((hG i).integrable μ)
    filter_upwards [h,hX.transition l _ (hg i) s t hs ht] with ω h₁ h₂
    exact h₁.trans (congrArg (F i ω * ·) h₂)
  apply (condExp_finsetSum (f := Y) (fun i _ => hY i) (ℱ s)).trans
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  simp only [Finset.sum_apply,hω,F,mul_left_comm (f _ _)
    (multiplier n l (v*(t-s))),← Finset.mul_sum,hp _ _ (X.unit _ ω) (X.unit _ ω),
    hc _ (X.unit _ ω)]

private lemma first_kernel (hX : X.Heat μ ℱ v) (hs : 0 ≤ s) (ht : s ≤ t) :
    let J := fun ω => ⟪X.x s ω,X.x t ω⟫
    Integrable J μ ∧ μ[J | ℱ s] =ᵐ[μ] fun _ => multiplier n 1 (v*(t-s)) := by
  simpa only [mul_one] using hX.kernel hs ht
    (fun i : Fin n => (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ))
    (fun i => (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ))
    (fun _ => (EuclideanSpace.proj _).continuous) (fun _ => Mode.linear _)
    (fun x y => ⟪x,y⟫) 1 (fun x y _ _ => Mode.coordinates x y)
    (fun x hx => by rw [real_inner_self_eq_norm_sq,hx,one_pow])

private lemma second_kernel (hX : X.Heat μ ℱ v) (hs : 0 ≤ s) (ht : s ≤ t) :
    let J := fun ω => ⟪X.x s ω,X.x t ω⟫^2-(n:ℝ)⁻¹
    Integrable J μ ∧ μ[J | ℱ s] =ᵐ[μ] fun _ => multiplier n 2 (v*(t-s)) * (1-(n:ℝ)⁻¹) := by
  apply hX.kernel hs ht (fun i : Fin n × Fin n => fun x => x i.1 * x i.2)
    (fun i x => Mode.pair i.1 i.2 x x)
    (fun i => (EuclideanSpace.proj i.1).continuous.mul (EuclideanSpace.proj i.2).continuous)
    (fun i => Mode.pair_mode i.1 i.2) (fun x y => ⟪x,y⟫^2-(n:ℝ)⁻¹) (1-(n:ℝ)⁻¹)
  · intro x y hx hy
    rw [Fintype.sum_prod_type]
    exact Mode.pair_sum x y hx hy
  intro x hx
  rw [real_inner_self_eq_norm_sq,hx,one_pow,one_pow]

/-- Exact conditional fourth moment of a chord. -/
theorem fourth (hX : X.Heat μ ℱ v) (hs : 0 ≤ s) (ht : s ≤ t) :
    μ[fun ω => dist (X.x s ω) (X.x t ω)^4 | ℱ s] =ᵐ[μ]
      fun _ => 4*(1+(n:ℝ)⁻¹) + (-8)*multiplier n 1 (v*(t-s)) +
        4*(multiplier n 2 (v*(t-s))*(1-(n:ℝ)⁻¹)) := by
  let C := fun _ : Ω => 4*(1+(n:ℝ)⁻¹)
  let U := fun ω => ⟪X.x s ω,X.x t ω⟫
  let V := fun ω => ⟪X.x s ω,X.x t ω⟫^2-(n:ℝ)⁻¹
  have he : (fun ω => dist (X.x s ω) (X.x t ω)^4) =
      C + (-8:ℝ) • U + (4:ℝ) • V := funext fun ω => Mode.chord _ _ (X.unit _ ω) (X.unit _ ω)
  have h₁ := hX.first_kernel hs ht
  have h₂ := hX.second_kernel hs ht
  have hc : Integrable C μ := integrable_const _
  have hu : Integrable ((-8:ℝ) • U) μ := h₁.1.smul _
  have hv : Integrable ((4:ℝ) • V) μ := h₂.1.smul _
  rw [he]
  filter_upwards [condExp_add (hc.add hu) hv (ℱ s),condExp_add hc hu (ℱ s),
    condExp_smul (μ := μ) (-8:ℝ) U (ℱ s),condExp_smul (μ := μ) (4:ℝ) V (ℱ s),
    h₁.2,h₂.2] with ω h₃ h₄ h₅ h₆ h₇ h₈
  have h₉ : μ[C|ℱ s] = C := condExp_const (ℱ.le _) _
  rw [h₃,Pi.add_apply,h₄,Pi.add_apply,h₅,h₆,h₉,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  unfold U V
  rw [h₇,h₈]

private lemma multiplier_one (h : ℝ) :
    multiplier n 1 h = Real.exp (-(((n:ℝ)-1)*h/2)) := by
  unfold multiplier
  congr 1
  push_cast
  ring

private lemma multiplier_two (h : ℝ) :
    multiplier n 2 h = Real.exp (-((n:ℝ)*h)) := by
  unfold multiplier
  congr 1
  push_cast
  ring

private lemma exp_upper {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1-x+x^2 := by
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) hx
  linarith only [h₁,h₂]

private lemma fourth_bound (hn : 1 ≤ (n:ℝ)) (hh : 0 ≤ h) :
    4*(1+(n:ℝ)⁻¹) + (-8)*multiplier n 1 h +
      4*(multiplier n 2 h*(1-(n:ℝ)⁻¹)) ≤ 4*n*((n:ℝ)-1)*h^2 := by
  rw [multiplier_one,multiplier_two]
  have hx := Real.add_one_le_exp (-(((n:ℝ)-1)*h/2))
  have hy := mul_le_mul_of_nonneg_right (exp_upper (mul_nonneg (zero_le_one.trans hn) hh))
    (show 0 ≤ 1-(n:ℝ)⁻¹ from sub_nonneg.mpr (inv_le_one_of_one_le₀ hn))
  calc
    _ ≤ 4*(1+(n:ℝ)⁻¹)+(-8)*(-(((n:ℝ)-1)*h/2)+1)+
        4*((1-n*h+(n*h)^2)*(1-(n:ℝ)⁻¹)) := by linarith only [hx,hy]
    _ = _ := by
      have hn' := zero_lt_one.trans_le hn
      field_simp
      ring

/-- The first two nonconstant modes imply both moment hypotheses
with an explicit constant, for all nonnegative clock speeds. -/
theorem radial (hX : X.Heat μ ℱ v) (hn : 1 ≤ n) :
    X.Radial μ ℱ (4*n*((n:ℝ)-1)*v^2) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ := sub_nonneg.mpr hn'
  refine ⟨by positivity,hX.adapted,?_,?_⟩
  · intro s t hs ht _
    refine ⟨_,?_,hX.first hs ht⟩
    rw [multiplier_one,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg h₀
      (mul_nonneg hX.speed (sub_nonneg.mpr ht))) (by norm_num))
  intro s t hs ht _
  filter_upwards [hX.fourth hs ht] with ω hω
  rw [hω]
  exact (fourth_bound hn' (mul_nonneg hX.speed (sub_nonneg.mpr ht))).trans_eq (by ring)

end Heat
end Path
end Kpz.Profile.Sphere
