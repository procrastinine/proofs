module

public import Mbl.Probability.JetHellmann
public import Mbl.Probability.Tensor

/-!
# Tensoring differentiated eigenpairs

We distribute each derivative label between the tensor factors. The
resulting state solves the normalized equations for the tensor sum,
including at coincidences among its energy levels.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace Mbl.Probability

variable {α ι κ : Type*} [DecidableEq α]

namespace Jet

/-- Mixed derivatives of a product state. -/
def product (v : Finset α → ι → ℂ) (w : Finset α → κ → ℂ) :=
  pair (fun A B => Tensor.vec (v A) (w B))

lemma vec_left (f : Finset α → Finset α → ι → ℂ) (y : κ → ℂ) (S : Finset α) :
    Tensor.vec (pair f S) y = pair (fun T U => Tensor.vec (f T U) y) S := by
  funext p
  simp only [pair, Finset.sum_apply, Tensor.vec, sum_mul]

lemma vec_right (x : ι → ℂ) (g : Finset α → Finset α → κ → ℂ) (S : Finset α) :
    Tensor.vec x (pair g S) = pair (fun T U => Tensor.vec x (g T U)) S := by
  funext p
  simp only [pair, Finset.sum_apply, Tensor.vec, mul_sum]

lemma product_left (f : Finset α → Finset α → ι → ℂ) (w : Finset α → κ → ℂ) (S : Finset α) :
    product (pair f) w S =
      pair (fun T U => pair (fun A B => Tensor.vec (f T A) (w B)) U) S := by
  simp only [product, vec_left]
  exact assoc S (fun T A B => Tensor.vec (f T A) (w B))

lemma product_right (v : Finset α → ι → ℂ) (g : Finset α → Finset α → κ → ℂ) (S : Finset α) :
    product v (pair g) S =
      pair (fun T U => pair (fun A B => Tensor.vec (v A) (g T B)) U) S := by
  simp only [product, vec_right]
  exact swap S (fun A T B => Tensor.vec (v A) (g T B))

lemma scale_product (f g : Finset α → ℝ) (v : Finset α → ι → ℂ)
    (w : Finset α → κ → ℂ) :
    scale (f + g) (product v w) =
      product (scale f v) w + product v (scale g w) := by
  funext S
  simp only [scale, Pi.add_apply, product_left, product_right]
  simp only [Tensor.vec_smul_left,
    Tensor.vec_smul_right, product, pair, Complex.ofReal_add, add_smul, smul_sum,
    sum_add_distrib]

variable [Fintype ι] [Fintype κ]

lemma overlap_product (v x : Finset α → ι → ℂ) (w y : Finset α → κ → ℂ) (S : Finset α) :
    overlap (product v w) (product x y) S =
      pair (fun A B => overlap v x A * overlap w y B) S := by
  let F := fun (A B C D : Finset α) => (star (v A) ⬝ᵥ x C) * (star (w B) ⬝ᵥ y D)
  refine Eq.trans ?_ ((four S F).trans ?_)
  · simp only [F, overlap, product, pair, star_sum, sum_dotProduct, dotProduct_sum, Tensor.dot]
    exact sum_congr rfl fun _ _ => sum_comm
  · simp only [F, overlap, pair, sum_mul_sum]

lemma product_unit (v : Finset α → ι → ℂ) (w : Finset α → κ → ℂ)
    (hv : ∀ S, overlap v v S = if S = ∅ then 1 else 0)
    (hw : ∀ S, overlap w w S = if S = ∅ then 1 else 0) (S : Finset α) :
    overlap (product v w) (product v w) S = if S = ∅ then 1 else 0 := by
  rw [overlap_product]
  simp only [hv, ite_mul, one_mul, zero_mul, pair_left_zero, hw]

variable [DecidableEq ι] [DecidableEq κ]

lemma action_product (A : Finset α → Matrix ι ι ℂ) (B : Finset α → Matrix κ κ ℂ)
    (v : Finset α → ι → ℂ) (w : Finset α → κ → ℂ) :
    action (fun T => Tensor.total (A T) (B T)) (product v w) =
      product (action A v) w + product v (action B w) := by
  funext S
  simp only [action, Pi.add_apply, product_left, product_right]
  simp only [product, pair,
    Matrix.mulVec_sum, Tensor.total_mul, sum_add_distrib]

omit [Fintype ι] [Fintype κ] in
lemma affine_product (H : Matrix ι ι ℂ) (G : Matrix κ κ ℂ)
    (C : α → Matrix ι ι ℂ) (D : α → Matrix κ κ ℂ) (S : Finset α) :
    affine (Tensor.total H G) (fun a => Tensor.total (C a) (D a)) S =
      Tensor.total (affine H C S) (affine G D S) := by
  rcases eq_empty_or_nonempty S with rfl | ⟨a,ha⟩
  · simp
  rw [← insert_erase ha]
  simp only [affine_insert _ _ (notMem_erase _ _)]
  split
  · rfl
  · simp [Tensor.total]

end Jet

open Jet

variable [Fintype ι] [Fintype κ]

namespace JetState

/-- Scale the entire Hamiltonian and all its derivatives by any real
factor. No simple-spectrum assumption is involved, even at zero. -/
def weighted {A : Finset α → Matrix ι ι ℂ} (p : JetState A) (a : ℝ) :
    JetState (fun T => (a : ℂ) • A T) where
  energy T := a * p.energy T
  vec := p.vec
  unit := p.unit
  eigen := by
    funext S
    have h := congrArg (fun z => (a : ℂ) • z) (congrFun p.eigen S)
    simpa only [action, scale, pair, smul_sum, smul_mulVec, Complex.ofReal_mul, mul_smul] using h

variable [DecidableEq ι] [DecidableEq κ]

def tensor {A : Finset α → Matrix ι ι ℂ} {B : Finset α → Matrix κ κ ℂ}
    (p : JetState A) (q : JetState B) :
    JetState (fun T => Tensor.total (A T) (B T)) where
  energy := p.energy + q.energy
  vec := product p.vec q.vec
  unit := product_unit p.vec q.vec p.unit q.unit
  eigen := by rw [action_product, p.eigen, q.eigen, scale_product]

omit [DecidableEq ι] in
def affine_weighted {H : Matrix ι ι ℂ} {C : α → Matrix ι ι ℂ}
    (p : JetState (affine H C)) (a : ℝ) :
    JetState (affine ((a : ℂ) • H) (fun i => (a : ℂ) • C i)) where
  energy := (p.weighted a).energy
  vec := p.vec
  unit := p.unit
  eigen := by
    have he : affine ((a : ℂ) • H) (fun i => (a : ℂ) • C i) =
        fun T => (a : ℂ) • affine H C T := by
      funext T
      simp only [affine, smul_ite, smul_sum, smul_zero]
    rw [he]
    exact (p.weighted a).eigen

def affine_tensor {H : Matrix ι ι ℂ} {G : Matrix κ κ ℂ}
    {C : α → Matrix ι ι ℂ} {D : α → Matrix κ κ ℂ}
    (p : JetState (affine H C)) (q : JetState (affine G D)) :
    JetState (affine (Tensor.total H G) (fun i => Tensor.total (C i) (D i))) where
  energy := p.energy + q.energy
  vec := product p.vec q.vec
  unit := (p.tensor q).unit
  eigen := by
    rw [funext (affine_product H G C D)]
    exact (p.tensor q).eigen

end JetState

end Mbl.Probability
