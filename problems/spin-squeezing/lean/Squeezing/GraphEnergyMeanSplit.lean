module

public import Squeezing.GraphEnergyMeanMatching

@[expose] public section

/-!
# Pressure with short and long bonds treated separately

The long bonds cost a function of their Frobenius norm. The short
bonds cost the square of their row budget. The variational comparison
still uses the exact full interaction in its classical quadratic form.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open ProductEnergy Layer.Thermal
variable {N : ℕ} {σ : Op N} {A : Single} {a u q L M D δ : ℝ}
  {x y z Xs Ys Zs : Mat N}

theorem tilted_logZ (σ : Op N) (a : ℝ) :
    logZ (tilted σ a) (-1) = ∑ i, sitePressure a (radius σ i) := by
  have hz : basisTrace (NormedSpace.exp (tilted σ a)) =
      ((∏ i, 2*Real.cosh (a*radius σ i):ℝ):ℂ) := by
    rw [tilted,trace_fields,Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_prod]
  simp only [logZ,Complex.ofReal_neg,Complex.ofReal_one,neg_neg,one_smul,hz,Complex.ofReal_re]
  exact Real.log_prod (fun _ _ => (mul_pos (by norm_num) (Real.cosh_pos _)).ne')

theorem tilted_support (h : Support u L q) (d : Density σ) :
    logZ (tilted σ (u/2)) (-1) + (L/4-u/2)*intensity σ ≤ N*q := by
  have hi (i) :
      sitePressure (u/2) (radius σ i) + (L/4-u/2)*magSq σ i ≤ q := by
    have hx := radius_bounds d i
    have hb := h (radius σ i/2) ⟨by linarith,by linarith⟩
    rw [pressure,show u*(radius σ i/2) = u/2*radius σ i by ring] at hb
    rw [sitePressure,←radius_sq]
    linarith only [hb]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  rwa [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←intensity,←tilted_logZ] at hs

theorem short_covariance (d : Density σ) (h : Short x M) (hM : 0 ≤ M)
    (ha : Axis A) (a : ℝ) :
    d.entropy + a*intensity σ + pairSum x (covariance σ A) Finset.univ ≤
      logZ (tilted σ a) (-1) + N*(2048*M^2) := by
  obtain ⟨T,hT,_,hc,ht⟩ := h.perturbation hM d a ha Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ht
  obtain ⟨b,E,he⟩ := eigenbasis (tilted σ a+T) ((tilted_symm _ _).add hT)
  let : NeZero (2^N) := ⟨by positivity⟩
  have hh := d.variational he (-1)
  rw [mean_add,tilted_mean,←logZ_eq he] at hh
  linarith only [hh,ht,hc]

theorem component_covariance (σ : Op N) (A : Single) (x : Mat N) :
    mean σ (component A x) = (quad x (mag σ A)+pairSum x (covariance σ A) Finset.univ)/4 := by
  change mean σ (∑ i, ∑ j, bond A i j (x i j)) = _
  simp only [mean_sum,bond_mean,←Finset.sum_div,Finset.sum_add_distrib,quad,pairSum]

theorem short_bound (hs : Support u L q) (d : Density σ)
    (hM : 0 ≤ M) (hx : Short Xs M) (hy : Short Ys M) (hz : Short Zs M)
    (tx : Top (Xs+x) L) (ty : Top (Ys+y) L) (tz : Top (Zs+z) L) :
    d.entropy + mean σ (V Xs Ys Zs) + classicalValue σ x y z ≤
      N*(q+1536*M^2) := by
  have ht := classical_le σ tx ty tz
  have hu := tilted_support hs d
  have hd := entropy_radii d (u/2)
  rw [←tilted_logZ] at hd
  rw [V,mean_add,mean_add,component_covariance,component_covariance,component_covariance]
  have hadd (A B : Mat N) (v : Fin N → ℝ) :
      quad (A+B) v = quad A v + quad B v := by
    simp only [quad,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  rw [classicalValue,hadd,hadd,hadd] at ht
  rw [classicalValue]
  linarith only [ht,hu,hd,short_covariance d hx hM x_axis (u/2),
    short_covariance d hy hM y_axis (u/2),short_covariance d hz hM z_axis (u/2)]

theorem split_bound (hs : Support u L q) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hx : Short Xs M) (hy : Short Ys M) (hz : Short Zs M)
    (kx : Local (Xs+x) D) (ky : Local (Ys+y) D) (kz : Local (Zs+z) D)
    (tx : Top (Xs+x) L) (ty : Top (Ys+y) L) (tz : Top (Zs+z) L)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Capped (V (Xs+x) (Ys+y) (Zs+z))
      (N*(q+1536*M^2) + error N (3*D/2) δ (sizeSq x y z)) := by
  have hh := stable_V kx ky kz
  rw [V_add] at hh ⊢
  exact reduction (V_symmetric _ _ _) hh (by positivity) hδ hδ'
    (fun _ d => short_bound hs d hM hx hy hz tx ty tz)

end Squeezing.GraphEnergy.MeanField
