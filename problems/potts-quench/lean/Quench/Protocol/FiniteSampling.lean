module

public import Quench.Protocol.Ratio

/-!
# Finite probability spaces for choosing experiments

A menu lists outcomes with their probabilities at each index.
Conditional selection uses a finite disjoint union with product
weights, so averaging in stages is an identity of finite sums.
The order distribution returns a special value for the entire
tail past a prescribed cutoff.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

namespace Menu

variable {ι X Y : Type*}

def expect (M : Menu ι X) (i : ι) (f : X → ℝ) :=
  ∑ j, M.weight i j * f (M.point i j)

def mean (M : Menu ι ℝ) (i : ι) := M.expect i id

def Bounded (M : Menu ι ℝ) (b : ℝ) := ∀ i j, |M.point i j| ≤ b

def map (M : Menu ι X) (g : X → Y) : Menu ι Y where
  index := M.index
  point i j := g (M.point i j)
  weight := M.weight
  nonnegative := M.nonnegative
  mass := M.mass

def fixed (x : X) : Menu ι X where
  index _ := Unit
  point _ _ := x
  weight _ _ := 1
  nonnegative _ _ := zero_le_one
  mass _ := by simp

def uniform (ι X : Type*) [Fintype X] [Nonempty X] : Menu ι X where
  index _ := Fin (Fintype.card X)
  point _ := (Fintype.equivFin X).symm
  weight _ _ := (Fintype.card X:ℝ)⁻¹
  nonnegative _ _ := by positivity
  mass _ := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

def bind (M : Menu ι X) (P : X → Menu ι Y) : Menu ι Y where
  index i := Σ j : M.index i, (P (M.point i j)).index i
  point i j := (P (M.point i j.1)).point i j.2
  weight i j := M.weight i j.1 * (P (M.point i j.1)).weight i j.2
  nonnegative i j := mul_nonneg (M.nonnegative i j.1) ((P _).nonnegative i j.2)
  mass i := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,Menu.mass,mul_one]

theorem expect_map (M : Menu ι X) (g : X → Y) (i : ι) (f : Y → ℝ) :
    (M.map g).expect i f = M.expect i (fun x => f (g x)) := rfl

theorem expect_fixed (x : X) (i : ι) (f : X → ℝ) :
    (fixed x).expect i f = f x := by
  change (∑ _ : Unit, 1 * f x) = _
  simp

theorem expect_uniform [Fintype X] [Nonempty X] (i : ι) (f : X → ℝ) :
    (uniform ι X).expect i f = (Fintype.card X:ℝ)⁻¹ * ∑ x, f x := by
  change (∑ j : Fin (Fintype.card X), (Fintype.card X:ℝ)⁻¹ * f ((Fintype.equivFin X).symm j)) = _
  rw [← Finset.mul_sum,Equiv.sum_comp (Fintype.equivFin X).symm f]

theorem expect_bind (M : Menu ι X) (P : X → Menu ι Y) (i : ι) (f : Y → ℝ) :
    (M.bind P).expect i f = M.expect i (fun x => (P x).expect i f) := by
  change (∑ j : Σ j : M.index i, (P (M.point i j)).index i,
    M.weight i j.1 * (P (M.point i j.1)).weight i j.2 *
      f ((P (M.point i j.1)).point i j.2)) = _
  rw [Fintype.sum_sigma]
  simp only [expect,Finset.mul_sum,mul_assoc]

theorem expect_const (M : Menu ι X) (i : ι) (c : ℝ) :
    M.expect i (fun _ => c) = c := by
  rw [expect,← Finset.sum_mul,M.mass,one_mul]

theorem expect_scale (M : Menu ι X) (i : ι) (f : X → ℝ) (c : ℝ) :
    M.expect i (fun x => c * f x) = c * M.expect i f := by
  rw [expect,expect,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expect_add (M : Menu ι X) (i : ι) (f g : X → ℝ) :
    M.expect i (fun x => f x + g x) = M.expect i f + M.expect i g := by
  simp only [expect,mul_add,Finset.sum_add_distrib]

theorem expect_sub (M : Menu ι X) (i : ι) (f g : X → ℝ) :
    M.expect i (fun x => f x - g x) = M.expect i f - M.expect i g := by
  simp only [expect,mul_sub,Finset.sum_sub_distrib]

theorem expect_mono (M : Menu ι X) (i : ι) {f g : X → ℝ}
    (h : ∀ j, f (M.point i j) ≤ g (M.point i j)) :
    M.expect i f ≤ M.expect i g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (M.nonnegative i j)

theorem bind_bounded (M : Menu ι X) {P : X → Menu ι ℝ} {b : ℝ}
    (h : ∀ x, (P x).Bounded b) : (M.bind P).Bounded b :=
  fun i j => h _ i j.2

theorem half_sum (m : ℕ) :
    (∑ j ∈ Finset.range m, (1/2:ℝ)^(j+1)) + (1/2:ℝ)^m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

def orders (M : ι → ℕ) : Menu ι (Option ℕ) where
  index i := Fin (M i+1)
  point i j := if j.val < M i then some j.val else none
  weight i j := if j.val < M i then (1/2:ℝ)^(j.val+1) else (1/2:ℝ)^(M i)
  nonnegative _ _ := by split <;> positivity
  mass i := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc,Fin.isLt,ite_true,lt_self_iff_false,ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^(j+1))]
    exact half_sum _

theorem expect_orders (M : ι → ℕ) (i : ι) (f : Option ℕ → ℝ) :
    (orders M).expect i f = (∑ j ∈ Finset.range (M i), (1/2:ℝ)^(j+1) * f (some j)) +
      (1/2:ℝ)^(M i) * f none := by
  change (∑ j : Fin (M i+1), (if j.val < M i then (1/2:ℝ)^(j.val+1) else (1/2:ℝ)^(M i)) *
    f (if j.val < M i then some j.val else none)) = _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last,Fin.val_castSucc,Fin.isLt,ite_true,lt_self_iff_false,ite_false]
  rw [Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^(j+1)*f (some j))]

end Menu

end Quench.Protocol
end
