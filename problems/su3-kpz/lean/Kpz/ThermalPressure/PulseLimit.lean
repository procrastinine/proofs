import Mathlib

/-!
# From the limit of a phase to the limit of its second difference

A function `W` on the integers whose rescaled values `N⁻² W(N² x)` converge
to `Φ(x)`, with an error of polynomial growth in `x`, determines the limit of
its second difference as a distribution. Tested against a Schwartz function
at the scale `N²`, the second difference converges to the pairing of `Φ` with
the second derivative of the test.
-/

noncomputable section

open Real Filter MeasureTheory SchwartzMap
open scoped Topology

namespace Kpz.ThermalPressure.Pulse

/-- The second symmetric difference of a function whose second derivative is bounded. -/
lemma second_difference {f f' f'' : ℝ → ℂ} (h₁ : ∀ x, HasDerivAt f (f' x) x)
    (h₂ : ∀ x, HasDerivAt f' (f'' x) x) {x h D : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hb : ∀ y ∈ Set.Icc (x-h) (x+h), ‖f'' y‖ ≤ D) :
    ‖f (x+h) + f (x-h) - 2*f x‖ ≤ 2*h^2*D := by
  have hin (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) h) : ‖f' (x+s) - f' (x-s)‖ ≤ D*(2*h) := by
    have := (convex_Icc (x-h) (x+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (h₂ y).hasDerivWithinAt) hb (x := x-s) (y := x+s)
      ⟨by linarith [hs.2],by linarith [hs.1]⟩ ⟨by linarith [hs.1],by linarith [hs.2]⟩
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [show x+s-(x-s) = 2*s by ring,Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have hg (s : ℝ) : HasDerivAt (fun s => f (x+s) + f (x-s)) (f' (x+s) - f' (x-s)) s := by
    have a₁ := (h₁ (x+s)).comp_const_add x s
    have a₂ := (h₁ (x-s)).comp_const_sub x s
    refine (a₁.add a₂).congr_deriv ?_
    simp [sub_eq_add_neg]
  have := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hg s).hasDerivWithinAt) hin (x := 0) (y := h) ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩
  simp only [add_zero,sub_zero,Real.norm_of_nonneg hh] at this
  calc _ = ‖f (x+h) + f (x-h) - (f x + f x)‖ := by congr 1; ring
    _ ≤ D*(2*h)*h := this
    _ = _ := by ring

variable (φ : 𝓢(ℝ,ℂ))

/-- The first two derivatives of a test function are test functions. -/
def first : 𝓢(ℝ,ℂ) := derivCLM ℂ ℂ φ

lemma hasDeriv (x : ℝ) : HasDerivAt φ (first φ x) x := by
  unfold first
  rw [derivCLM_apply]
  exact φ.differentiableAt.hasDerivAt

/-- A test function decays faster than any power. -/
lemma decay (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖φ x‖ ≤ C/(1+|x|)^k := by
  refine ⟨2^k*(Finset.Iic (k,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ + 1,
    by positivity,fun x => ?_⟩
  have h := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0)) le_rfl le_rfl φ x
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma weight_near {x y h : ℝ} (hh : h ≤ 1) (hy : |y-x| ≤ h) (k : ℕ) :
    1/(1+|y|)^k ≤ 2^k/(1+|x|)^k := by
  have h₁ : 1+|x| ≤ 2*(1+|y|) := by
    have := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at this
    linarith [abs_nonneg y]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₁ k

/-- The second difference of a test function. -/
def bump (h x : ℝ) : ℂ := φ (x+h) + φ (x-h) - 2*φ x

lemma bump_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ h x : ℝ, 0 ≤ h → h ≤ 1 →
    ‖bump φ h x‖ ≤ C*h^2/(1+|x|)^k := by
  obtain ⟨C,hC,hb⟩ := decay (first (first φ)) k
  refine ⟨2*(C*2^k),by positivity,fun h x hh hh' => ?_⟩
  have := second_difference (hasDeriv φ) (hasDeriv (first φ)) (x := x) (h := h)
    (D := C*(2^k/(1+|x|)^k)) hh (by positivity) (fun y hy => ?_)
  · refine this.trans (le_of_eq (by ring))
  · refine (hb y).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (weight_near hh' (abs_le.mpr
      ⟨by linarith [hy.1],by linarith [hy.2]⟩) k) hC.le

lemma bump_limit : ∃ C : ℝ, 0 < C ∧ ∀ h x : ℝ, 0 ≤ h → h ≤ 1 →
    ‖bump φ h x - h^2*first (first φ) x‖ ≤ C*h^3 := by
  obtain ⟨C,hC,hb⟩ := decay (first (first (first φ))) 0
  refine ⟨2*C,by positivity,fun h x hh hh' => ?_⟩
  obtain ⟨a,ha⟩ : ∃ a, a = first (first φ) x := ⟨_,rfl⟩
  have d₁ (y : ℝ) : HasDerivAt (fun y : ℝ => φ y - ((y:ℂ)-x)^2/2*a)
      (first φ y - ((y:ℂ)-x)*a) y := by
    have h₁ : HasDerivAt (fun y : ℝ => ((y:ℂ)-x)) 1 y := (Complex.ofRealCLM.hasDerivAt).sub_const _
    have h₂ := ((h₁.pow 2).div_const 2).mul_const a
    refine ((hasDeriv φ y).sub h₂).congr_deriv ?_
    ring
  have d₂ (y : ℝ) : HasDerivAt (fun y : ℝ => first φ y - ((y:ℂ)-x)*a) (first (first φ) y - a) y := by
    have h₁ : HasDerivAt (fun y : ℝ => ((y:ℂ)-x)) 1 y := (Complex.ofRealCLM.hasDerivAt).sub_const _
    refine ((hasDeriv (first φ) y).sub (h₁.mul_const a)).congr_deriv ?_
    ring
  have := second_difference d₁ d₂ (x := x) (h := h) (D := C*h) hh (by positivity) (fun y hy => ?_)
  · have he : bump φ h x - h^2*a = φ (x+h) - (((x+h:ℝ):ℂ)-x)^2/2*a +
        (φ (x-h) - (((x-h:ℝ):ℂ)-x)^2/2*a) - 2*(φ x - ((x:ℂ)-x)^2/2*a) := by
      unfold bump; push_cast; ring
    rw [← ha,he]
    exact this.trans (le_of_eq (by ring))
  · rw [ha]
    refine ((convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDeriv (first (first φ)) z).hasDerivWithinAt) (C := C)
      (fun z _ => by simpa using hb z) (Set.mem_univ x) (Set.mem_univ y)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hy.1,hy.2]

/-- A sum over the integers as an integral over the line. -/
lemma integral_floor {G : ℤ → ℂ} (hG : Integrable fun x : ℝ => G ⌊x⌋) :
    ∫ x : ℝ, G ⌊x⌋ = ∑' n : ℤ, G n := by
  have h := integral_iUnion (μ := volume) (f := fun x : ℝ => G ⌊x⌋)
    (s := fun n : ℤ => Set.Ico (n:ℝ) (n+1)) (fun _ => measurableSet_Ico)
    (Set.pairwise_disjoint_Ico_intCast ℝ) hG.integrableOn
  rw [iUnion_Ico_intCast,setIntegral_univ] at h
  rw [h]
  refine tsum_congr fun n => ?_
  rw [setIntegral_congr_fun (g := fun _ => G n) measurableSet_Ico fun x hx => ?_]
  · simp
  · simp only
    rw [Int.floor_eq_iff.mpr hx]

/-- The same at the scale `b`. -/
lemma integral_floor_scale {G : ℤ → ℂ} {b : ℝ} (hb : 0 < b)
    (hG : Integrable fun x : ℝ => G ⌊x*b⌋) :
    ∫ x : ℝ, (b:ℂ)*G ⌊x*b⌋ = ∑' n : ℤ, G n := by
  have h₁ : Integrable fun x : ℝ => G ⌊x⌋ := (integrable_comp_mul_right_iff _ hb.ne').mp hG
  rw [integral_const_mul,Measure.integral_comp_mul_right (fun x : ℝ => G ⌊x⌋) b,
    integral_floor h₁,abs_of_pos (inv_pos.mpr hb),Complex.real_smul,← mul_assoc,
    Complex.ofReal_inv,mul_inv_cancel₀ (by exact_mod_cast hb.ne'),one_mul]

lemma summable_weight {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    Summable fun n : ℤ => 1/(1+|(n:ℝ)*h|)^2 := by
  have h₁ : Summable fun n : ℤ => 1/(1+|(n:ℝ)|)^2 := by
    have h₀ : Summable fun n : ℕ => 1/(1+(n:ℝ))^2 := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (one_lt_two))
      exact this.congr fun n => by push_cast; rw [add_comm]
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using h₀
    · simpa using h₀
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h₁.mul_left (1/h^2))
  rw [div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul,
    ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [abs_mul,abs_of_pos hh]
  nlinarith [abs_nonneg (n:ℝ)]

/-- Values of polynomial growth on the integers are summable against a shifted test function. -/
lemma summable_shift {w : ℤ → ℝ} {h B : ℝ} {a : ℕ} (hh : 0 < h) (hh' : h ≤ 1)
    (hw : ∀ n : ℤ, |w n| ≤ B*(1+|(n:ℝ)*h|)^a) {u : ℝ} (hu : |u| ≤ h) :
    Summable fun n : ℤ => φ ((n:ℝ)*h+u)*(w n:ℂ) := by
  obtain ⟨C,hC,hb⟩ := decay φ (a+2)
  have hB : 0 ≤ B := by
    have := (abs_nonneg _).trans (hw 0)
    simpa using this
  refine Summable.of_norm_bounded ((summable_weight hh hh').mul_left (C*2^(a+2)*B)) fun n => ?_
  obtain ⟨y,hy⟩ : ∃ y, y = (n:ℝ)*h := ⟨_,rfl⟩
  have h₁ := weight_near (x := y) (y := y+u) hh' (by simpa using hu) (a+2)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₂ := hw n
  rw [← hy] at h₂ ⊢
  calc _ ≤ C/(1+|y+u|)^(a+2) * (B*(1+|y|)^a) := mul_le_mul (hb _) h₂ (abs_nonneg _) (by positivity)
    _ = C*(1/(1+|y+u|)^(a+2))*(B*(1+|y|)^a) := by ring
    _ ≤ C*(2^(a+2)/(1+|y|)^(a+2))*(B*(1+|y|)^a) := by gcongr
    _ = _ := by
      have : (1+|y|)^(a+2) = (1+|y|)^a*(1+|y|)^2 := pow_add _ _ _
      rw [this]
      field_simp

lemma tsum_translate (f : ℤ → ℂ) (j : ℤ) : ∑' n, f (n+j) = ∑' n, f n :=
  (Equiv.addRight j).tsum_eq f

lemma summable_translate {f : ℤ → ℂ} (hf : Summable f) (j : ℤ) : Summable fun n => f (n+j) :=
  (Equiv.addRight j).summable_iff.mpr hf

/-- Summation by parts for the second difference. -/
lemma sum_parts {w : ℤ → ℝ} {h B : ℝ} {a : ℕ} (hh : 0 < h) (hh' : h ≤ 1)
    (hw : ∀ n : ℤ, |w n| ≤ B*(1+|(n:ℝ)*h|)^a) :
    ∑' n : ℤ, φ ((n:ℝ)*h)*((w (n+1) + w (n-1) - 2*w n : ℝ):ℂ) =
      ∑' n : ℤ, bump φ h ((n:ℝ)*h)*(w n:ℂ) := by
  have s₀ := summable_shift φ hh hh' hw (u := 0) (by simpa using hh.le)
  have s₁ := summable_shift φ hh hh' hw (u := h) (by rw [abs_of_pos hh])
  have s₂ := summable_shift φ hh hh' hw (u := -h) (by rw [abs_neg,abs_of_pos hh])
  simp only [add_zero,← sub_eq_add_neg] at s₀ s₂
  obtain ⟨f₁,hf₁⟩ : ∃ f : ℤ → ℂ, f = fun n : ℤ => φ ((n:ℝ)*h-h)*(w n:ℂ) := ⟨_,rfl⟩
  obtain ⟨f₂,hf₂⟩ : ∃ f : ℤ → ℂ, f = fun n : ℤ => φ ((n:ℝ)*h+h)*(w n:ℂ) := ⟨_,rfl⟩
  have e₁ (n : ℤ) : φ ((n:ℝ)*h)*(w (n+1):ℂ) = f₁ (n+1) := by
    rw [hf₁]; simp only; congr 2; push_cast; ring
  have e₂ (n : ℤ) : φ ((n:ℝ)*h)*(w (n-1):ℂ) = f₂ (n+(-1)) := by
    rw [hf₂]; simp only [← sub_eq_add_neg]; congr 2; push_cast; ring
  have t₁ : Summable fun n : ℤ => φ ((n:ℝ)*h)*(w (n+1):ℂ) := by
    simp only [e₁]; rw [← hf₁] at s₂; exact summable_translate s₂ 1
  have t₂ : Summable fun n : ℤ => φ ((n:ℝ)*h)*(w (n-1):ℂ) := by
    simp only [e₂]; rw [← hf₂] at s₁; exact summable_translate s₁ (-1)
  have v₁ : ∑' n : ℤ, φ ((n:ℝ)*h)*(w (n+1):ℂ) = ∑' n : ℤ, φ ((n:ℝ)*h-h)*(w n:ℂ) := by
    simp only [e₁]; rw [tsum_translate,hf₁]
  have v₂ : ∑' n : ℤ, φ ((n:ℝ)*h)*(w (n-1):ℂ) = ∑' n : ℤ, φ ((n:ℝ)*h+h)*(w n:ℂ) := by
    simp only [e₂]; rw [tsum_translate,hf₂]
  calc _ = ∑' n : ℤ, (φ ((n:ℝ)*h)*(w (n+1):ℂ) + φ ((n:ℝ)*h)*(w (n-1):ℂ) -
        2*(φ ((n:ℝ)*h)*(w n:ℂ))) := tsum_congr fun n => by push_cast; ring
    _ = (∑' n : ℤ, φ ((n:ℝ)*h+h)*(w n:ℂ)) + (∑' n : ℤ, φ ((n:ℝ)*h-h)*(w n:ℂ)) -
        2*∑' n : ℤ, φ ((n:ℝ)*h)*(w n:ℂ) := by
      rw [(t₁.add t₂).tsum_sub (s₀.mul_left 2),t₁.tsum_add t₂,tsum_mul_left,v₁,v₂]; ring
    _ = _ := by
      rw [← tsum_mul_left,← s₁.tsum_add s₂,← (s₁.add s₂).tsum_sub (s₀.mul_left 2)]
      exact tsum_congr fun n => by unfold bump; ring

/-- **The limit of the second difference.** -/
theorem pulse_limit {W : ℝ → ℤ → ℝ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {K δ : ℝ} {a : ℕ}
    (hδ : 0 < δ) (hb : ∀ x, |Φ x| ≤ K*(1+|x|)^a)
    (h : ∀ᶠ N : ℝ in atTop, ∀ n : ℤ,
      |W N n/N^2 - Φ ((n:ℝ)/N^2)| ≤ K*(1+|(n:ℝ)/N^2|)^a*N^(-δ)) :
    Tendsto (fun N : ℝ => ∑' n : ℤ, φ ((n:ℝ)/N^2) *
      ((W N (n+1) + W N (n-1) - 2*W N n : ℝ):ℂ)) atTop
      (𝓝 (∫ x, first (first φ) x*(Φ x:ℂ))) := by
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hb 0)
    simpa using this
  obtain ⟨C,hC,hbump⟩ := bump_bound φ (a+2)
  obtain ⟨C',hC',hlim⟩ := bump_limit φ
  obtain ⟨F,hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun N x =>
      ((N^2:ℝ):ℂ)*(bump φ (1/N^2) ((⌊x*N^2⌋:ℝ)*(1/N^2))*(W N ⌊x*N^2⌋:ℂ)) := ⟨_,rfl⟩
  obtain ⟨g,hg⟩ : ∃ g : ℝ → ℝ, g = fun x => C*(2*K)*4*(1/(1+|x|)^2) := ⟨_,rfl⟩
  have hgi : Integrable g := by
    have h₁ := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    rw [hg]
    refine Integrable.const_mul (h₁.congr (ae_of_all _ fun x => ?_)) _
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity),one_div]
    norm_cast
  have hnear (N x : ℝ) (hN : 1 ≤ N) : |(⌊x*N^2⌋:ℝ)*(1/N^2) - x| ≤ 1/N^2 := by
    have hN₂ : 0 < N^2 := by positivity
    have h₁ := Int.floor_le (x*N^2)
    have h₂ := Int.lt_floor_add_one (x*N^2)
    have h₃ : (⌊x*N^2⌋:ℝ)*(1/N^2) - x = ((⌊x*N^2⌋:ℝ) - x*N^2)/N^2 := by field_simp
    rw [h₃,abs_div,abs_of_pos hN₂]
    refine div_le_div_of_nonneg_right ?_ hN₂.le
    rw [abs_le]; constructor <;> linarith
  have hWbound : ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧ (∀ n : ℤ, |W N n| ≤ N^2*(2*K)*(1+|(n:ℝ)*(1/N^2)|)^a) := by
    filter_upwards [h,eventually_ge_atTop 1] with N h hN
    refine ⟨hN,fun n => ?_⟩
    have h₁ := h n
    have h₂ := hb ((n:ℝ)/N^2)
    have hN₂ : 0 < N^2 := by positivity
    have h₃ : N^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
    have h₄ : |W N n/N^2| ≤ 2*K*(1+|(n:ℝ)/N^2|)^a := by
      have h₅ := abs_sub_abs_le_abs_sub (W N n/N^2) (Φ ((n:ℝ)/N^2))
      have h₆ : K*(1+|(n:ℝ)/N^2|)^a*N^(-δ) ≤ K*(1+|(n:ℝ)/N^2|)^a :=
        mul_le_of_le_one_right (by positivity) h₃
      linarith
    rw [abs_div,abs_of_pos hN₂,div_le_iff₀ hN₂] at h₄
    rw [mul_one_div]
    linarith
  have hdom : ∀ᶠ N : ℝ in atTop, ∀ x, ‖F N x‖ ≤ g x := by
    filter_upwards [hWbound] with N hN x
    obtain ⟨hN,hw⟩ := hN
    have hN₂ : 0 < N^2 := by positivity
    have hη : 1/N^2 ≤ 1 := by
      rw [div_le_one hN₂]; exact one_le_pow₀ hN
    obtain ⟨y,hy⟩ : ∃ y, y = (⌊x*N^2⌋:ℝ)*(1/N^2) := ⟨_,rfl⟩
    have h₁ := hbump (1/N^2) y (by positivity) hη
    have h₂ := hw ⌊x*N^2⌋
    have h₃ := weight_near (x := x) (y := y) hη (by rw [hy]; exact hnear N x hN) 2
    rw [hF,hg]
    simp only
    rw [← hy] at h₂ ⊢
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hN₂.le,
      Real.norm_eq_abs]
    calc _ ≤ N^2*(C*(1/N^2)^2/(1+|y|)^(a+2)*(N^2*(2*K)*(1+|y|)^a)) := by gcongr
      _ = C*(2*K)*(1/(1+|y|)^2) := by rw [pow_add]; field_simp
      _ ≤ C*(2*K)*(2^2/(1+|x|)^2) := by gcongr
      _ = _ := by ring
  have hmeas (N : ℝ) : AEStronglyMeasurable (F N) volume := by
    have h₁ : F N = (fun n : ℤ => ((N^2:ℝ):ℂ)*(bump φ (1/N^2) ((n:ℝ)*(1/N^2))*(W N n:ℂ))) ∘
        fun x : ℝ => ⌊x*N^2⌋ := by rw [hF]; rfl
    rw [h₁]
    exact ((measurable_of_countable _).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))).aestronglyMeasurable
  have hpoint (x : ℝ) : Tendsto (fun N : ℝ => F N x) atTop
      (𝓝 (first (first φ) x*(Φ x:ℂ))) := by
    obtain ⟨y,hy⟩ : ∃ y : ℝ → ℝ, y = fun N => (⌊x*N^2⌋:ℝ)*(1/N^2) := ⟨_,rfl⟩
    have hinv : Tendsto (fun N : ℝ => 1/N^2) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_pow_atTop (α := ℝ) (two_ne_zero)).inv_tendsto_atTop
    have hyx : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hinv
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hy]; exact hnear N x hN
    have l₁ : Tendsto (fun N : ℝ => ((N^2:ℝ):ℂ)^2*bump φ (1/N^2) (y N)) atTop
        (𝓝 (first (first φ) x)) := by
      have m₁ : Tendsto (fun N : ℝ => first (first φ) (y N)) atTop (𝓝 (first (first φ) x)) :=
        ((first (first φ)).continuous.tendsto x).comp hyx
      have m₂ : Tendsto (fun N : ℝ => ((N^2:ℝ):ℂ)^2*bump φ (1/N^2) (y N) -
          first (first φ) (y N)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have m₃ := hinv.const_mul C'
        rw [mul_zero] at m₃
        refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ m₃
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN₂ : 0 < N^2 := by positivity
        have h₁ := hlim (1/N^2) (y N) (by positivity) (by
          rw [div_le_one hN₂]; exact one_le_pow₀ hN)
        have h₂ : ((N^2:ℝ):ℂ)^2*bump φ (1/N^2) (y N) - first (first φ) (y N) =
            ((N^2:ℝ):ℂ)^2*(bump φ (1/N^2) (y N) - ((1/N^2:ℝ):ℂ)^2*first (first φ) (y N)) := by
          have : ((N^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hN₂.ne'
          rw [Complex.ofReal_div,Complex.ofReal_one]
          field_simp
        rw [h₂,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hN₂.le]
        calc _ ≤ (N^2)^2*(C'*(1/N^2)^3) := by gcongr
          _ = _ := by field_simp
      simpa using m₂.add m₁
    have l₂ : Tendsto (fun N : ℝ => W N ⌊x*N^2⌋/N^2) atTop (𝓝 (Φ x)) := by
      have m₁ : Tendsto (fun N : ℝ => Φ (y N)) atTop (𝓝 (Φ x)) := (hΦ.tendsto x).comp hyx
      have m₂ : Tendsto (fun N : ℝ => W N ⌊x*N^2⌋/N^2 - Φ (y N)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have m₃ : Tendsto (fun N : ℝ => K*(1+|y N|)^a*N^(-δ)) atTop (𝓝 0) := by
          have := ((((hyx.abs).const_add 1).pow a).const_mul K).mul (tendsto_rpow_neg_atTop hδ)
          simpa using this
        refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ m₃
        filter_upwards [h] with N h
        have h₁ := h ⌊x*N^2⌋
        rw [div_eq_mul_one_div (⌊x*N^2⌋:ℝ)] at h₁
        rw [hy]; exact h₁
      simpa using m₂.add m₁
    refine (l₁.mul ((Complex.continuous_ofReal.tendsto _).comp l₂)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by linarith)
    rw [hF,hy]
    simp only [Function.comp]
    push_cast
    field_simp
  refine (tendsto_integral_filter_of_dominated_convergence g (.of_forall hmeas)
    (hdom.mono fun N hN => ae_of_all _ hN) hgi (ae_of_all _ hpoint)).congr' ?_
  filter_upwards [hWbound,hdom] with N hN hd
  obtain ⟨hN,hw⟩ := hN
  have hN₂ : 0 < N^2 := by positivity
  have hη : 1/N^2 ≤ 1 := by
    rw [div_le_one hN₂]; exact one_le_pow₀ hN
  have hi : Integrable (F N) := hgi.mono' (hmeas N) (ae_of_all _ hd)
  have hparts := sum_parts φ (one_div_pos.mpr hN₂) hη hw
  simp only [← div_eq_mul_one_div] at hparts
  rw [hparts]
  have hc : ((N^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hN₂.ne'
  have := integral_floor_scale (G := fun n : ℤ =>
    bump φ (1/N^2) ((n:ℝ)/N^2)*(W N n:ℂ)) hN₂ (by
      refine (hi.const_mul (((N^2:ℝ):ℂ))⁻¹).congr (ae_of_all _ fun x => ?_)
      rw [hF]
      simp only [← div_eq_mul_one_div]
      rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul])
  rw [← this,hF]
  simp only [← div_eq_mul_one_div]

end Kpz.ThermalPressure.Pulse
