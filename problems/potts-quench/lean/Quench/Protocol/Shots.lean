module

public import Quench.Protocol.FiniteSampling

/-!
# Four sign measurements of a complex discrepancy

Choose a common quadrature uniformly. In each of two independent
pairs take the difference between one sign from each system.
Twice the product of those differences is bounded by eight and
has expectation equal to the squared complex discrepancy. The
proof uses only the sign probabilities of the selected
interference experiment.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

namespace Menu

variable {ι : Type*} {x y : ι → ℝ} {z w : ι → ℂ}

def sign (hx : ∀ i, |x i| ≤ 1) : Menu ι ℝ where
  index _ := Bool
  point _ a := if a then 1 else -1
  weight i a := if a then (1+x i)/2 else (1-x i)/2
  nonnegative i a := by
    obtain ⟨h,h'⟩ := abs_le.mp (hx i)
    split <;> linarith
  mass _ := by simp; ring

theorem sign_mean (hx : ∀ i, |x i| ≤ 1) (i : ι) :
    (sign hx).mean i = x i := by
  change (∑ a : Bool, (if a then (1+x i)/2 else (1-x i)/2) * (if a then 1 else -1)) = _
  simp
  ring

theorem sign_bounded (hx : ∀ i, |x i| ≤ 1) : (sign hx).Bounded 1 := by
  intro i j
  simp only [sign]
  split <;> simp

def signDifference (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :=
  (sign hx).bind fun u => (sign hy).map fun v => u-v

theorem signDifference_mean (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (i : ι) :
    (signDifference hx hy).mean i = x i-y i := by
  rw [mean,signDifference,expect_bind]
  have he (u : ℝ) : ((sign hy).map (fun v => u-v)).expect i id = u - y i := by
    simp only [expect_map,id_eq]
    rw [expect_sub _ _ (fun _ => u) (fun x : ℝ => x),expect_const]
    exact congrArg (u - ·) (sign_mean hy i)
  simp only [he]
  rw [expect_sub _ _ (fun x : ℝ => x) (fun _ => y i),expect_const]
  exact congrArg (· - y i) (sign_mean hx i)

theorem signDifference_bounded (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    (signDifference hx hy).Bounded 2 := by
  rintro i ⟨j,k⟩
  exact (abs_sub _ _).trans ((add_le_add (sign_bounded hx i j) (sign_bounded hy i k)).trans_eq
    (by norm_num))

def pairProduct (P : Menu ι ℝ) := P.bind (fun u => P.map (fun v => 2*u*v))

theorem pairProduct_mean (P : Menu ι ℝ) (i : ι) :
    P.pairProduct.mean i = 2*(P.mean i)^2 := by
  rw [pairProduct,mean,expect_bind]
  have he (u : ℝ) : (P.map (fun v => 2*u*v)).expect i id = (2*P.mean i)*u := by
    simp only [expect_map,id_eq]
    rw [expect_scale _ _ (fun x : ℝ => x) (2*u)]
    change 2*u*P.mean i = _
    ring
  simp only [he]
  rw [expect_scale _ _ (fun x : ℝ => x) (2*P.mean i)]
  change 2*P.mean i*P.mean i = _
  ring

theorem pairProduct_bounded {P : Menu ι ℝ} (h : P.Bounded 2) :
    P.pairProduct.Bounded 8 := by
  rintro i ⟨j,k⟩
  change |2*P.point i j*P.point i k| ≤ _
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h i j) (by norm_num : (0:ℝ) ≤ 2))
    (h i k) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

def component (b : Bool) (z : ℂ) := if b then z.re else z.im

theorem component_le (b : Bool) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) :
    |component b (z i)| ≤ 1 := by
  unfold component
  split
  · exact (abs_re_le_norm _).trans (hz i)
  exact (abs_im_le_norm _).trans (hz i)

def quadrature (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) : Menu ι ℝ :=
  (uniform ι Bool).bind fun b =>
    (signDifference (component_le b hz) (component_le b hw)).pairProduct

theorem quadrature_bounded (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) :
    (quadrature hz hw).Bounded 8 :=
  bind_bounded _ fun _ => pairProduct_bounded (signDifference_bounded _ _)

theorem quadrature_mean (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) (i : ι) :
    (quadrature hz hw).mean i = ‖z i-w i‖^2 := by
  rw [mean,quadrature,expect_bind,expect_uniform]
  change (Fintype.card Bool:ℝ)⁻¹ * (∑ b, (signDifference (component_le b hz)
    (component_le b hw)).pairProduct.mean i) = _
  simp only [pairProduct_mean,signDifference_mean,Fintype.card_bool,Fintype.sum_bool,component,
    Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im]
  norm_num
  ring

end Menu

end Quench.Protocol
end
