module

public import Squeezing.GraphEnergyMeanLocal
public import Squeezing.GraphEnergyRegular

@[expose] public section

/-!
# A quantitative reduction to one-site magnetizations

The pressure bound applies to signed couplings and any additional
self-adjoint term with bounded cost under a one-site measurement.
The latter term can be retained exactly. The error divided by volume
vanishes whenever the sum of the squared couplings is subextensive.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {σ K : Op N} {A : Single}
  {B η δ D M L : ℝ} {T x y z : Mat N}

def quad (T : Mat N) (v : Fin N → ℝ) := ∑ i, ∑ j, T i j * (v i * v j)

def Top (T : Mat N) (L : ℝ) : Prop := ∀ v, quad T v ≤ L * ∑ i, v i ^ 2

def classicalValue (σ : Op N) (x y z : Mat N) :=
  (quad x (mag σ X)+quad y (mag σ Y)+quad z (mag σ Z))/4

def sizeSq (x y z : Mat N) := frob x + frob y + frob z

theorem sizeSq_nonneg (x y z : Mat N) : 0 ≤ sizeSq x y z :=
  add_nonneg (add_nonneg (frob_nonneg _) (frob_nonneg _)) (frob_nonneg _)

theorem top_of_psd (h : (L • (1:Mat N) - T).PosSemidef) : Top T L := by
  intro v
  have hh := h.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,sub_nonneg] at hh
  simp only [star_trivial,dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,Finset.mul_sum] at hh
  rw [quad,Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    show T i j * (v i * v j) = v i * (T i j * v j) by ring).trans_le
      (hh.trans_eq (Finset.sum_congr rfl fun i _ => by ring))

theorem classical_le (σ : Op N) (hx : Top x L) (hy : Top y L) (hz : Top z L) :
    classicalValue σ x y z ≤ L/4 * intensity σ := by
  simp only [classicalValue,intensity,magSq,Finset.sum_add_distrib]
  linarith only [hx (mag σ X),hy (mag σ Y),hz (mag σ Z)]

theorem bond_mean (σ : Op N) (A : Single) (i j : Fin N) (t : ℝ) :
    mean σ (bond A i j t) =
      (t*(mag σ A i*mag σ A j) + t*covariance σ A i j)/4 := by
  rw [bond,mean_scale,site,site,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl,mean_scale,mean_scale]
  unfold mag covariance cov
  ring

theorem product_error (hη : 0 < η) (x y : ℝ) : x*y ≤ η*y^2 + x^2/(4*η) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*η)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : 4*η ≠ 0)]
  linarith only [sq_nonneg (x-2*η*y)]

theorem Rows.total (h : Rows σ B) (ha : Axis A) :
    (∑ i, ∑ j, covariance σ A i j ^ 2) ≤ N*B := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun i _ => h A ha i

theorem Rows.component_upper (h : Rows σ B) (ha : Axis A) (T : Mat N) (hη : 0 < η) :
    mean σ (component A T) ≤
      (quad T (mag σ A) + η*(N*B) + frob T/(4*η))/4 := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      product_error hη (T i j) (covariance σ A i j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div] at hs
  change mean σ (∑ i, ∑ j, bond A i j (T i j)) ≤ _
  simp only [mean_sum,bond_mean,←Finset.sum_div,Finset.sum_add_distrib,quad,frob]
  linarith only [hs,mul_le_mul_of_nonneg_left (h.total ha) hη.le]

theorem Rows.value_upper (h : Rows σ B) (x y z : Mat N) (hη : 0 < η) :
    mean σ (V x y z) ≤ classicalValue σ x y z + 3*η*N*B/4 + sizeSq x y z/(16*η) := by
  rw [V,mean_add,mean_add,classicalValue,sizeSq]
  have hx := h.component_upper x_axis x hη
  have hy := h.component_upper y_axis y hη
  have hz := h.component_upper z_axis z hη
  field_simp at hx hy hz ⊢
  linarith only [hx,hy,hz]

def error (N : ℕ) (D δ F : ℝ) := (8+D)*δ*N + F/(16*δ^2) + 1

theorem error_bound (N : ℕ) (hD : 0 ≤ D) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    3*δ^2*N*(4+(D+2)/δ)/4 + 3*δ*N ≤ (8+D)*δ*N := by
  have hx : 3*δ^2*N*(4+(D+2)/δ)/4 = (12*δ+3*D+6)/4*δ*N := by field_simp; ring
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_right (show (12*δ+3*D+6)/4 + 3 ≤ 8+D by
    linarith) (mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) N))]

theorem reduction (hK : K.toLinearMap.IsSymmetric) (hs : Stable (K+V x y z) D)
    (hD : 0 ≤ D) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hc : ∀ σ : Op N, ∀ d : Density σ,
      d.entropy + mean σ K + classicalValue σ x y z ≤ L) :
    Capped (K+V x y z) (L + error N D δ (sizeSq x y z)) := by
  have hG : (K+V x y z).toLinearMap.IsSymmetric := hK.add (V_symmetric x y z)
  obtain ⟨ρ,e,hr,h⟩ := select hG hs hδ
  intro σ d
  have hh := h σ d
  rw [mean_add ρ] at hh
  rw [error]
  linarith only [hh,hc ρ e,hr.value_upper x y z (sq_pos_of_pos hδ),
    error_bound N hD hδ hδ']

theorem local_reduction (hx : Local x M) (hy : Local y M) (hz : Local z M)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hc : ∀ σ : Op N, ∀ d : Density σ, d.entropy + classicalValue σ x y z ≤ L) :
    Capped (V x y z) (L + error N (3*M/2) δ (sizeSq x y z)) := by
  have hs : Stable ((0:Op N)+V x y z) (3*M/2) := by
    rw [zero_add]
    exact stable_V hx hy hz
  have hh := reduction (zero_symm N) hs (by positivity) hδ hδ' (L:=L)
    (fun σ d => by rw [mean_zero,add_zero]; exact hc σ d)
  rwa [zero_add] at hh

end Squeezing.GraphEnergy.MeanField
