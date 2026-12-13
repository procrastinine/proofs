module

public import Squeezing.TowerIdentity
public import Squeezing.HybridGibbs

@[expose] public section

/-!
# Thermal energy-weighted sum rule

An energy difference between two levels appears once when a double
commutator is evaluated and twice in the squared torque. Exchanging the
two levels in the thermal trace bounds the former by the latter without
a spectral gap.
-/

noncomputable section
namespace Squeezing.ThermalSumRule
open GuardHilbert TowerIdentity
open scoped InnerProductSpace

theorem weight_drop {β x y : ℝ} (hβ : 0 ≤ β) :
    (Real.exp (-β*x)-Real.exp (-β*y))*(y-x) ≤
      β*(Real.exp (-β*x)+Real.exp (-β*y))*(y-x)^2 := by
  have step (a b : ℝ) (h : a ≤ b) :
      (Real.exp (-β*a)-Real.exp (-β*b))*(b-a) ≤
        β*(Real.exp (-β*a)+Real.exp (-β*b))*(b-a)^2 := by
    have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-β*b-(-β*a)))
      (Real.exp_pos (-β*a)).le
    rw [←Real.exp_add,add_sub_cancel] at hd
    have hmul := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h)
    linarith only [hmul,mul_nonneg (mul_nonneg hβ (Real.exp_pos (-β*b)).le) (sq_nonneg (b-a))]
  rcases le_total x y with h|h
  · exact step x y h
  · linarith only [step y x h]

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem weighted {β : ℝ} (hβ : 0 ≤ β) (E : ι → ℝ) (P : ι → ι → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i j, P i j = P j i) :
    (∑ i, Real.exp (-β*E i) * (2 * ∑ j, (E j-E i)*P i j)) ≤
      2*β * (∑ i, Real.exp (-β*E i) * ∑ j, (E j-E i)^2*P i j) := by
  let w i := Real.exp (-β*E i)
  let f i j := w i * ((E j-E i)*P i j)
  let g i j := w i * ((E j-E i)^2*P i j)
  have pair (i j) : f i j + f j i ≤ β * (g i j + g j i) := by
    dsimp only [f,g,w]
    rw [hs j i]
    linarith only [mul_le_mul_of_nonneg_right
      (weight_drop (x:=E i) (y:=E j) hβ) (hp i j)]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => pair i j
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [Finset.sum_comm (f:=fun i j => f j i),Finset.sum_comm (f:=fun i j => g j i)] at h
  dsimp only [f,g,w] at h
  simp only [Finset.mul_sum] at h ⊢
  simp only [mul_left_comm (Real.exp _) 2, ←Finset.mul_sum] at h ⊢
  linarith

theorem entries (H X : V →L[ℂ] V) (hH : H.toLinearMap.IsSymmetric)
    (hX : X.toLinearMap.IsSymmetric) (b : OrthonormalBasis ι ℂ V)
    (E : ι → ℝ) (he : ∀ i, H (b i) = (E i:ℂ) • b i) (i : ι) :
    let p j := ‖⟪b j,X (b i)⟫_ℂ‖^2
    expval (comm X (comm H X)) (b i) = 2 * ∑ j, (E j-E i)*p j ∧
    ‖comm H X (b i)‖^2 = ∑ j, (E j-E i)^2*p j := by
  let v := X (b i)
  have hm j : ⟪b j,H v⟫_ℂ = (E j:ℂ)*⟪b j,v⟫_ℂ := by
    have hh : ⟪H (b j),v⟫_ℂ = ⟪b j,H v⟫_ℂ := hH _ _
    rw [←hh,he,inner_smul_left,Complex.conj_ofReal]
  constructor
  · rw [double_commutator H X _ _ hH hX (he i)]
    congr 1
    change (⟪v,H v⟫_ℂ).re - E i * ‖v‖^2 = _
    rw [←b.sum_inner_mul_inner,Complex.re_sum,←b.sum_sq_norm_inner_right,
      Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [hm,←inner_conj_symm v (b j),←mul_left_comm,
        ←Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul,Complex.ofReal_re,
        Complex.sq_norm,sub_mul]
    simp only [v,Complex.sq_norm]
  · change ‖H v-X (H (b i))‖^2 = _
    rw [he i,map_smul,←b.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl; intro j _
    rw [inner_sub_right,hm,inner_smul_right,←sub_mul,←Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem energy_weighted (H X : V →L[ℂ] V) (hH : H.toLinearMap.IsSymmetric)
    (hX : X.toLinearMap.IsSymmetric) (b : OrthonormalBasis ι ℂ V)
    (E : ι → ℝ) (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    {β : ℝ} (hβ : 0 ≤ β) :
    (∑ i, Real.exp (-β*E i) * expval (comm X (comm H X)) (b i)) ≤
      2*β * (∑ i, Real.exp (-β*E i) * ‖comm H X (b i)‖^2) := by
  simp_rw [(entries H X hH hX b E he _).1,(entries H X hH hX b E he _).2]
  apply weighted hβ E (fun i j => ‖⟪b j,X (b i)⟫_ℂ‖^2) (fun _ _ => sq_nonneg _)
  intro i j
  have ha : ⟪X (b j),b i⟫_ℂ = ⟪b j,X (b i)⟫_ℂ := hX _ _
  rw [←ha,norm_inner_symm]


open ChainOperators Conjecture HybridGibbs

/-- An upper bound on the squared torque bounds the thermal double
commutator, on the computational Hilbert space. -/
theorem gibbs_torque {N : ℕ} (H X B : Op N) (hH : H.toLinearMap.IsSymmetric)
    (hX : X.toLinearMap.IsSymmetric) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ v, ‖v‖ = 1 → ‖comm H X v‖^2 ≤ expval B v) :
    gibbs H (comm X (comm H X)) β ≤ 2*β*gibbs H B β := by
  obtain ⟨b,E,he⟩ := eigenbasis H hH
  let : NeZero (2^N) := ⟨by positivity⟩
  have hz := Finset.sum_pos (s:=Finset.univ) (fun (i : Fin (2^N)) _ =>
    Real.exp_pos (-β*E i)) Finset.univ_nonempty
  rw [gibbs_diagonal _ _ β b E he,gibbs_diagonal _ B β b E he,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hz.le
  apply (energy_weighted H X hH hX b E he hβ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (h _ (b.norm_eq_one i)) (Real.exp_pos _).le

end Squeezing.ThermalSumRule
