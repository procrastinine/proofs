module

public import Squeezing.FieldGroundPlanarBonds

@[expose] public section

/-!
# A graph test for planar order

A scalar bound on the upper spectrum of the horizontal adjacency matrix
also applies to the vectors obtained by acting on a state with each
local spin matrix. For a sufficiently small nonconstant spectrum, a
low planar energy requires a large uniform moment within the layer.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert ChainOperators Exchange Conjecture SpinTraces OAT HybridCasimir
open scoped InnerProductSpace

variable {n N : ℕ} {ι : Type*} [Fintype ι] {l r : ι → Fin n} {p : ι → ℝ}

/-- The symmetric part of the weighted adjacency matrix is tested only
from above. No lower bound on its negative eigenvalues is imposed. -/
structure Mixing (l r : ι → Fin n) (p : ι → ℝ) : Prop where
  ferromagnetic : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = n
  upper : ∀ f : Fin n → ℝ, n*(∑ i, p i*(f (l i)*f (r i))) ≤
    (∑ i, f i)^2 + n/4*∑ i, (f i)^2

theorem Mixing.complex (w : Mixing l r p) (f : Fin n → ℂ) :
    n*(∑ i, p i*(inner ℂ (f (l i)) (f (r i))).re) ≤
      ‖∑ i, f i‖^2 + n/4*∑ i, ‖f i‖^2 := by
  have hz (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
  have hx (x y : ℂ) : (inner ℂ x y).re = x.re*y.re+x.im*y.im := by
    rw [RCLike.inner_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [hz,hx,Complex.re_sum,Complex.im_sum,Finset.sum_add_distrib,mul_add]
  have h₁ := w.upper fun i => (f i).re
  have h₂ := w.upper fun i => (f i).im
  linarith only [h₁,h₂]

theorem Mixing.vector (w : Mixing l r p) (v : Fin n → Space N) :
    n*(∑ i, p i*(inner ℂ (v (l i)) (v (r i))).re) ≤
      ‖∑ i, v i‖^2 + n/4*∑ i, ‖v i‖^2 := by
  have ht := Finset.sum_le_sum (s:=Finset.univ)
    (fun x (_ : x ∈ (Finset.univ : Finset (Config N))) => w.complex fun i => v i x)
  have hs (x : Config N) : (∑ i, v i) x = ∑ i, v i x :=
    map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x) v Finset.univ
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at ht
  simp only [PiLp.inner_apply,Complex.re_sum,EuclideanSpace.norm_sq_eq,hs]
  rw [show (∑ i, p i*(∑ x, (inner ℂ (v (l i) x) (v (r i) x)).re)) =
    ∑ x, ∑ i, p i*(inner ℂ (v (l i) x) (v (r i) x)).re by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]]
  rw [Finset.sum_comm (f:=fun i x => ‖v i x‖^2)]
  exact ht

def layerSum (t : Fin n → Fin N) (A : Single) : Op N := ∑ i, localOp A (t i)

theorem Mixing.spin (w : Mixing l r p) (t : Fin n → Fin N)
    {A : Single} (hA : Pauli A) {v : Space N} (hv : ‖v‖=1) :
    n*(∑ i, p i*corr A v (t (l i)) (t (r i))) ≤
      ‖layerSum t A v‖^2 + (n:ℝ)^2/4 := by
  have hs : ∑ i, ‖localOp A (t i) v‖^2 ≤ (n:ℝ) := by
    have h (i) : ‖localOp A (t i) v‖^2 ≤ (1:ℝ)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (pauli_norm hA _ hv) 2
    simpa using! Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  have hw := w.vector (fun i => localOp A (t i) v)
  rw [layerSum,sum_apply]
  unfold corr
  linarith only [hw,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]

theorem Mixing.planar (w : Mixing l r p) (t : Fin n → Fin N)
    {v : Space N} (hv : ‖v‖=1) :
    -4*n*expval (graph (t ∘ l) (t ∘ r) p (fun _ => 0)) v ≤
      ‖layerSum t X v‖^2 + ‖layerSum t Y v‖^2 + (n:ℝ)^2/2 := by
  have he : -4*expval (graph (t ∘ l) (t ∘ r) p (fun _ => 0)) v =
      ∑ i, p i*corr X v (t (l i)) (t (r i)) + ∑ i, p i*corr Y v (t (l i)) (t (r i)) := by
    rw [graph,expval,sum_apply,inner_sum,Complex.re_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change -4*expval (bond (t (l i)) (t (r i)) (p i) 0) v = _
    rw [bond_energy]
    ring
  linarith only [congrArg (fun z : ℝ => n*z) he,w.spin t x_pauli hv,w.spin t y_pauli hv]

theorem Mixing.product (w : Mixing l r p) (t : Fin n → Fin N) :
    expval (graph (t ∘ l) (t ∘ r) p (fun _ => 0)) (plusX N) ≤ -(n:ℝ)/4 := by
  rw [graph,expval,sum_apply,inner_sum,Complex.re_sum]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    xy_product (t (l i)) (t (r i)) (w.ferromagnetic i))).trans ?_
  rw [←Finset.sum_div,Finset.sum_neg_distrib,w.mass]

end Squeezing.FieldGround.Layers
