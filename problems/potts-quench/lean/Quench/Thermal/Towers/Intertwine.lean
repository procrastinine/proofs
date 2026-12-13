module

public import Quench.Thermal.Towers.Pair

/-!
# Testing the intertwining equation

Acting on the first index of a symmetric matrix gives a symmetric
matrix precisely when the matrix intertwines the transition and its
transpose. Antisymmetric tests give a zero sum. We prove the identity
with absolute convergence hypotheses only on the measured tests.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def push (D ν : Matrix) (k j : ℕ) := ∑' i, D k i * ν i j
def Intertwines (D ν : Matrix) := ∀ k j, push D ν k j = push D ν j k

def left (D F : Matrix) (i j : ℕ) := act D (fun k => F k j) i
def diff (D F : Matrix) (i j : ℕ) := left D F i j + left D F j i
def Anti (F : Matrix) := ∀ i j, F i j = -F j i

def Admissible (D ν F : Matrix) :=
  (∀ i j, Summable fun k => D k i * F k j) ∧
    FiniteTest ν (left D (fun i j => |F i j|))

variable {D ν F : Matrix}

private def triple (D ν F : Matrix) (p : (ℕ × ℕ) × ℕ) :=
  ν p.1.1 p.1.2 * (D p.2 p.1.1 * F p.2 p.1.2)

private def rotate : (ℕ × ℕ) × ℕ ≃ (ℕ × ℕ) × ℕ where
  toFun p := ((p.2,p.1.2),p.1.1)
  invFun p := ((p.2,p.1.2),p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem triple_sum (hD : ∀ i j, 0 ≤ D i j) (hν : Positive ν)
    (ha : Admissible D ν F) : Summable (triple D ν F) := by
  rw [← summable_abs_iff,summable_prod_of_nonneg (fun _ => abs_nonneg _)]
  refine ⟨fun p => ((ha.1 p.1 p.2).mul_left (ν p.1 p.2)).abs,
    ha.2.summable.congr fun p => ?_⟩
  simp only [term,left,act,triple,abs_mul,abs_of_nonneg (hν.nonneg _ _),
    abs_of_nonneg (hD _ _),tsum_mul_left]

theorem Admissible.finite (ha : Admissible D ν F) (hD : ∀ i j, 0 ≤ D i j)
    (hν : Positive ν) : FiniteTest ν (left D F) := by
  refine (triple_sum hD hν ha).prod.congr fun p => ?_
  rw [term,left,act,← tsum_mul_left]
  rfl

theorem Admissible.push (ha : Admissible D ν F) (hD : ∀ i j, 0 ≤ D i j)
    (hν : Positive ν) : total ν (left D F) = total (push D ν) F := by
  have ht := triple_sum hD hν ha
  have hu := rotate.summable_iff.mpr ht
  calc
    total ν (left D F) = ∑' p, triple D ν F p := by
      rw [ht.tsum_prod,total]
      exact tsum_congr fun p => by rw [term,left,act,← tsum_mul_left]; rfl
    _ = ∑' p, (triple D ν F ∘ rotate) p := (rotate.tsum_eq _).symm
    _ = total (Quench.Tower.push D ν) F := by
      rw [hu.tsum_prod,total]
      refine tsum_congr fun p => ?_
      rw [term,Quench.Tower.push,← tsum_mul_right]
      refine tsum_congr fun i => ?_
      change ν i p.2 * (D p.1 i * F p.1 p.2) = D p.1 i * ν i p.2 * F p.1 p.2
      ring

theorem Intertwines.positive (hi : Intertwines D ν) (hD : ∀ i j, 0 ≤ D i j)
    (hν : Positive ν) : Positive (push D ν) :=
  ⟨fun _ _ => tsum_nonneg fun _ => mul_nonneg (hD _ _) (hν.nonneg _ _),hi⟩

theorem Intertwines.anti (hi : Intertwines D ν) (hD : ∀ i j, 0 ≤ D i j)
    (hν : Positive ν) (ha : Admissible D ν F) (hf : Anti F) : total ν (left D F) = 0 := by
  rw [ha.push hD hν]
  have ht := (hi.positive hD hν).transpose_total F
  have hh : transpose F = fun i j => (-1:ℝ) * F i j := by
    funext i j
    rw [transpose,neg_one_mul,hf j i]
  rw [hh,total_const_mul] at ht
  linarith

theorem Intertwines.diff (hi : Intertwines D ν) (hD : ∀ i j, 0 ≤ D i j)
    (hν : Positive ν) (ha : Admissible D ν F) (hf : Anti F) :
    FiniteTest ν (diff D F) ∧ total ν (diff D F) = 0 := by
  have hh := ha.finite hD hν
  have hv := hν.transpose_sum hh
  refine ⟨hh.add hv,?_⟩
  change total ν (fun i j => left D F i j + transpose (left D F) i j) = 0
  rw [hh.total_add hv,hν.transpose_total,hi.anti hD hν ha hf,add_zero]

end Quench.Tower
end
