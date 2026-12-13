module

public import Squeezing.GraphEnergySharpFrame
public import Squeezing.GraphEnergyMeanPhase

@[expose] public section

/-!
# Classical stiffness and the cost of spatially varying spin means

A spectral gap below the uniform mode pays for penalties along any
collection of zero-sum profiles with a common Bessel bound. A signed
mixed component can spend part of this gap by polarization.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι] {v : ι → Fin N → ℝ} {k : ι → ℝ}
  {L J δ t η u q : ℝ} {σ : Op N} {T x y z W : Mat N}

def Stiff (T : Mat N) (J δ : ℝ) := Top (T - δ • uniform N) (J-δ)

def centeredMass (a : Fin N → ℝ) := (∑ i, a i ^ 2) - quad (uniform N) a

theorem centeredMass_eq (hn : 0 < N) (a : Fin N → ℝ) :
    centeredMass a = ∑ i, (a i - (N:ℝ)⁻¹ * ∑ j, a j)^2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hu : quad (uniform N) a = (N:ℝ)⁻¹ * (∑ i, a i) * (∑ i, a i) := by
    simp only [quad,uniform_apply,←Finset.mul_sum,←Finset.sum_mul]
    ring
  rw [centeredMass,hu]
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

theorem centeredMass_nonneg (hn : 0 < N) (a : Fin N → ℝ) : 0 ≤ centeredMass a := by
  rw [centeredMass_eq hn]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Stiff.bound (h : Stiff T J δ) (a : Fin N → ℝ) :
    quad T a ≤ J * (∑ i, a i ^ 2) - δ * centeredMass a := by
  have hh := h a
  have hs : quad (T - δ • uniform N) a = quad T a - δ * quad (uniform N) a := by
    simp only [quad,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_mul,
      mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [hs] at hh
  unfold centeredMass
  linarith only [hh]

theorem mean_row (σ : Op N) (A : Single) (a : Fin N → ℝ) :
    mean σ (row A a) = (∑ i, a i * mag σ A i)/2 := by
  rw [row,mean_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mean_scale,site,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,mean_scale,mag]
  ring

/-- Any positive penalty is supported on a zero-sum mode. -/
structure Budget (v : ι → Fin N → ℝ) (k : ι → ℝ) (δ : ℝ) : Prop where
  bound : ∃ L t : ℝ, Frame v L ∧ 0 ≤ t ∧ t*L ≤ δ ∧ ∀ i, k i ≤ t
  center : ∀ i, 0 < k i → ∑ j, v i j = 0

theorem Budget.charge_le (h : Budget v k δ) (hn : 0 < N) (σ : Op N) (A : Single) :
    charge σ A v k ≤ δ * centeredMass (mag σ A) / 4 := by
  obtain ⟨L,t,hv,ht,htl,hk⟩ := h.bound
  let a := mag σ A
  let b (j : Fin N) := a j - (N:ℝ)⁻¹ * ∑ l, a l
  have hi (i) : k i * mean σ (row A (v i))^2 ≤ t*(∑ j, v i j*b j)^2/4 := by
    rcases le_or_gt (k i) 0 with hl|hl
    · exact (mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _)).trans (by positivity)
    have he : ∑ j, v i j*b j = ∑ j, v i j * mag σ A j := by
      simp only [b,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,h.center i hl,
        zero_mul,sub_zero,a]
    rw [he,mean_row]
    linarith only [mul_le_mul_of_nonneg_right (hk i) (sq_nonneg (∑ j, v i j * mag σ A j))]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [←Finset.sum_div,←Finset.mul_sum,centeredMass_eq hn]
  change t*(∑ i, (∑ j, v i j*b j)^2)/4 ≤ δ*(∑ j, b j ^ 2)/4
  linarith only [mul_le_mul_of_nonneg_left (hv.bessel b) ht,
    mul_le_mul_of_nonneg_right htl (Finset.sum_nonneg (s:=Finset.univ)
      fun j _ => sq_nonneg (b j))]

def coupling (T : Mat N) (a b : Fin N → ℝ) := ∑ i, ∑ j, T i j * (a i * b j)

theorem coupling_comm (h : T.IsSymm) (a b : Fin N → ℝ) :
    coupling T a b = coupling T b a := by
  unfold coupling
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [h.apply i j,mul_comm (a j)]

theorem polarization (h : T.IsSymm) (a b : Fin N → ℝ) :
    quad T (a+b) - quad T (a-b) = 4 * coupling T a b := by
  rw [show 4*coupling T a b = 2*coupling T a b + 2*coupling T b a by
      rw [coupling_comm h b a]; ring]
  simp only [quad,coupling,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,
    Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem mass_add_sub (a b : Fin N → ℝ) :
    centeredMass (a+b)+centeredMass (a-b) = 2*(centeredMass a + centeredMass b) := by
  have hs : quad (uniform N) (a+b) + quad (uniform N) (a-b) =
      2*(quad (uniform N) a + quad (uniform N) b) := by
    simp only [quad,Finset.mul_sum,←Finset.sum_add_distrib,Pi.add_apply,Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hr := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ =>
    show (a i+b i)^2 + (a i-b i)^2 = 2*(a i^2+b i^2) by ring
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib] at hr
  simp only [centeredMass,Pi.add_apply,Pi.sub_apply]
  linarith only [hr,hs]

theorem mixed_bound (h : W.IsSymm) (hp : Stiff W 0 (-η)) (hm : Stiff (-W) 0 (-η))
    (a b : Fin N → ℝ) :
    2*coupling W a b ≤ η*(centeredMass a + centeredMass b) := by
  have hl := hm.bound (a-b)
  have he : quad (-W) (a-b) = -quad W (a-b) := by
    simp only [quad,Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib]
  rw [he] at hl
  linarith only [hl,hp.bound (a+b),polarization h a b,
    congrArg (η*·) (mass_add_sub a b)]

theorem classical_with_extra (hn : 0 < N) (d : Density σ) (hc : Support u J q)
    (hx : Stiff x J δ) (hy : Stiff y J δ) (hz : Stiff z J δ)
    (hb : Budget v k (δ-η)) {extra : ℝ}
    (he : extra ≤ η/4 * total (fun A => centeredMass (mag σ A))) :
    (∑ i, sitePressure (u/2) (radius σ i)) - u/2*intensity σ +
      (classicalValue σ x y z + extra) ≤ N*q - total (fun A => charge σ A v k) := by
  have hi : intensity σ =
      (∑ i, mag σ X i ^ 2) + (∑ i, mag σ Y i ^ 2) + (∑ i, mag σ Z i ^ 2) := by
    simp only [intensity,magSq,Finset.sum_add_distrib]
  have hu := radii_bound hc d
  rw [hi] at hu ⊢
  simp only [total,classicalValue] at he ⊢
  linarith only [hu,he,hx.bound (mag σ X),hy.bound (mag σ Y),hz.bound (mag σ Z),
    hb.charge_le hn σ X,hb.charge_le hn σ Y,hb.charge_le hn σ Z]

theorem classical_gap (hn : 0 < N) (d : Density σ) (hc : Support u J q)
    (hx : Stiff x J δ) (hy : Stiff y J δ) (hz : Stiff z J δ) (hb : Budget v k δ) :
    (∑ i, sitePressure (u/2) (radius σ i)) - u/2*intensity σ +
      classicalValue σ x y z ≤ N*q - total (fun A => charge σ A v k) := by
  simpa only [add_zero] using classical_with_extra (η:=0) (extra:=0)
    hn d hc hx hy hz (by simpa only [sub_zero] using hb) (by simp)

theorem cross_extra (hn : 0 < N) (σ : Op N) {A : Single} (ha : A = X ∨ A = Y)
    (h : W.IsSymm) (hη : 0 ≤ η) (hp : Stiff W 0 (-η)) (hm : Stiff (-W) 0 (-η)) :
    (coupling W (mag σ A) (mag σ Z) + coupling W (mag σ Z) (mag σ A))/4 ≤
      η/4 * total (fun B => centeredMass (mag σ B)) := by
  have ht := mixed_bound h hp hm (mag σ A) (mag σ Z)
  rw [coupling_comm h (mag σ Z),total]
  rcases ha with rfl|rfl <;>
    linarith only [ht,mul_nonneg hη (centeredMass_nonneg hn (mag σ X)),
      mul_nonneg hη (centeredMass_nonneg hn (mag σ Y))]

theorem single_cross_extra (hn : 0 < N) (σ : Op N) {A : Single} (ha : A = X ∨ A = Y)
    (h : W.IsSymm) (hη : 0 ≤ η) (hp : Stiff W 0 (-η)) (hm : Stiff (-W) 0 (-η)) :
    coupling W (mag σ A) (mag σ Z)/4 ≤
      (η/2)/4 * total (fun B => centeredMass (mag σ B)) := by
  have he := cross_extra hn σ ha h hη hp hm
  rw [coupling_comm h (mag σ Z)] at he
  linarith only [he]

end Squeezing.GraphEnergy.Sharp
