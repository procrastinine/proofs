module

public import Quench.FK.Span

/-!
# Projection onto centred Fourier factors

Marginalizing over any auxiliary finite abelian group preserves
nonnegative real character coefficients. The same is true if the
constant Fourier factor in each coordinate is deleted.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {A B C I : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype I] [AddCommGroup C] [Fintype C] [DecidableEq C]

namespace PositiveFourier

theorem sum_right [Fintype B] {F : A × B → ℝ} (h : PositiveFourier F) :
    PositiveFourier (fun x => ∑ y, F (x,y)) := by
  induction h with
  | scale c hc _ ih =>
    simp only [← Finset.mul_sum]
    exact ih.scale _ hc
  | add _ _ ih hj =>
    simp only [sum_add_distrib]
    exact ih.add hj
  | basic χ =>
    let ρ : B →+ A × B := AddMonoidHom.inr _ _
    let σ : A →+ A × B := AddMonoidHom.inl _ _
    have he (x : A) : (∑ y, quadrature χ (x,y)) =
        ((χ.compAddMonoidHom σ x) * ∑ y, χ.compAddMonoidHom ρ y).re := by
      rw [Finset.mul_sum,Complex.re_sum]
      exact sum_congr rfl fun y _ => by
        change (χ (x,y)).re = (χ (x,0) * χ (0,y)).re
        rw [← AddChar.map_add_eq_mul]
        simp
    by_cases hρ : χ.compAddMonoidHom ρ = 0
    · simp only [he,hρ,AddChar.zero_apply,sum_const,card_univ,nsmul_eq_mul,mul_one,
        Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,
        mul_comm _ (Fintype.card B : ℝ)]
      exact (basic (χ.compAddMonoidHom σ)).scale _ (by positivity)
    simp only [he,AddChar.sum_eq_zero_iff_ne_zero.mpr hρ,mul_zero,Complex.zero_re]
    exact zero

theorem product_fin [Finite A] {f : I → A → ℝ} (h : ∀ i, PositiveFourier (f i)) :
    PositiveFourier (fun x => ∏ i, f i x) := by
  suffices ∀ s : Finset I, PositiveFourier (fun x => ∏ i ∈ s, f i x) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (one (A := A))
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

end PositiveFourier

def contrast (a b : C) := δ a b - 1/q C

theorem contrast_positive (hq : 1 < q C) : PositiveFourier (fun x : C × C =>
    contrast x.1 x.2) := by
  let φ : C × C →+ (Bool → C) :=
    { toFun := fun x b => if b then x.1 else x.2
      map_zero' := by ext b;cases b <;> rfl
      map_add' := by intro x y;ext b;cases b <;> rfl }
  have h := (PositiveFourier.difference (true,false) hq).pull φ
  have hp : 0 < q C - 1 := sub_pos.mpr hq
  have hq' : 0 < q C := zero_lt_one.trans hq
  have he (x : C × C) : contrast x.1 x.2 = ((q C - 1) / q C) * bond (true,false) (φ x) := by
    change δ x.1 x.2 - 1/q C = _ * ((q C * δ x.1 x.2 - 1) / (q C - 1))
    field_simp
  simp_rw [he]
  exact h.scale _ (by positivity)

def projectTensor (F : (I → C) → ℝ) (x : I → C) :=
  ∑ y, F y * ∏ i, contrast (x i) (y i)

theorem project_positive (hq : 1 < q C) {F : (I → C) → ℝ} (h : PositiveFourier F) :
    PositiveFourier (projectTensor F) := by
  let φ (i : I) : (I → C) × (I → C) →+ C × C :=
    { toFun z := (z.1 i,z.2 i), map_zero' := rfl, map_add' _ _ := rfl }
  have he := PositiveFourier.product_fin (f := fun i (z : (I → C) × (I → C)) => contrast (z.1 i) (z.2 i))
    (fun i => (contrast_positive hq).pull (φ i))
  exact ((h.pull (AddMonoidHom.snd _ _)).mul he).sum_right

omit [AddCommGroup C] in
theorem project_fixed {f : I → C → ℝ} (hf : ∀ i, ∑ c, f i c = 0) (x : I → C) :
    projectTensor (fun y => ∏ i, f i (y i)) x = ∏ i, f i (x i) := by
  unfold projectTensor
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : I => fun c : C => f i c * contrast (x i) c)]
  refine prod_congr rfl fun i _ => ?_
  simp [contrast,mul_sub,sum_sub_distrib,← sum_mul,hf,δ,mul_ite]

end Quench.FK
