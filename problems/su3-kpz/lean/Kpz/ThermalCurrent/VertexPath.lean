import Kpz.ThermalCurrent.VertexTurn

/-!
# A sweep at intermediate angle

For any uniform bound on the commutators with the individual
generators, the bound after an entire sweep grows at most linearly
in its length. This uses operator norm with arbitrary spectators.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

variable {n : ℕ} (Z : Fin n → Matrix τ τ ℂ) (S : Finset (Fin n)) (t : ℝ)

def product :=
  ((S.sort (· ≤ ·)).reverse.map fun i => gate (Z i) t).prod

def path (X : Matrix τ τ ℂ) := (product Z S t)ᴴ * X * product Z S t

theorem product_zero : product Z S 0 = 1 := by simp [product,at_zero]

theorem path_zero (X : Matrix τ τ ℂ) : path Z S 0 X = X := by
  rw [path,product_zero,conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem path_empty (X : Matrix τ τ ℂ) : path Z ∅ t X = X := by simp [path,product]

variable {Z S}

theorem product_next {i : Fin n} (hi : ∀ j ∈ S, i < j) :
    product Z (insert i S) t = product Z S t * gate (Z i) t := by
  rw [product,product,Finset.sort_insert (· ≤ ·) (fun j hj => (hi j hj).le)
    (fun h => (hi i h).false),List.reverse_cons, List.map_append,List.prod_append,
    List.map_singleton,List.prod_singleton]

theorem path_next {i : Fin n} (hi : ∀ j ∈ S, i < j) :
    path Z (insert i S) t X = (gate (Z i) t)ᴴ * path Z S t X * gate (Z i) t := by
  rw [path,product_next t hi,conjTranspose_mul,path]
  simp only [Matrix.mul_assoc]

variable (hz : ∀ i, Valid (Z i))
include hz

theorem product_unitary (S : Finset (Fin n)) : (product Z S t)ᴴ * product Z S t = 1 := by
  induction S using Finset.induction_on_min with
  | empty => simp [product]
  | insert i S hi ih =>
    rw [product_next t hi,conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (product Z S t)ᴴ,ih, Matrix.one_mul,(hz i).unitary t]

variable [Nonempty τ]

theorem path_bound (S : Finset (Fin n)) (X : Matrix τ τ ℂ) : ‖path Z S t X‖ ≤ ‖X‖ :=
  sandwich_norm (product_unitary t hz S) X

theorem product_comm {ε : ℝ} (h : ∀ i, ‖adM Y (Z i)‖ ≤ ε) (S : Finset (Fin n)) :
    ‖adM Y (product Z S t)‖ ≤ (S.card:ℝ)*ε := by
  induction S using Finset.induction_on_min with
  | empty => simp [product,ad_apply]
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => (hi i h).false
    rw [product_next t hi,ad_mul,card_insert_of_notMem hn,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    rw [norm_unitary ((hz i).unitary t),norm_unitary (product_unitary t hz S),mul_one,one_mul]
    exact add_le_add ih ((gate_comm ..).trans (h i))

theorem path_comm {ε : ℝ} (h : ∀ i, ‖adM Y (Z i)‖ ≤ ε)
    (h₀ : Commute X Y) (S : Finset (Fin n)) :
    ‖adM Y (path Z S t X)‖ ≤ 2 * ‖X‖ * ((S.card:ℝ)*ε) := by
  let U := product Z S t
  have hu : Uᴴ * U = 1 := product_unitary t hz S
  have he : adM Y (path Z S t X) = adM (path Z S t X) (Uᴴ * Y * U - Y) := by
    have hc : Commute (path Z S t X) (Uᴴ * Y * U) := by
      change Uᴴ * X * U * (Uᴴ * Y * U) = Uᴴ * Y * U * (Uᴴ * X * U)
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp hu,
        Matrix.one_mul, Matrix.one_mul,← Matrix.mul_assoc X,h₀.eq, Matrix.mul_assoc Y]
    rw [map_sub,ad_eq_zero hc.eq,zero_sub,ad_skew]
  rw [he]
  exact (ad_bound _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (path_bound t hz S X) (by norm_num))
    ((sandwich_ad hu Y).trans (product_comm t hz h S)) (norm_nonneg _) (by positivity))

end Kpz.ThermalCurrent.Turn
