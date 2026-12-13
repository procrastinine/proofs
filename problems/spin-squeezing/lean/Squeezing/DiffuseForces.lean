module

public import Squeezing.DiffuseIncidence

@[expose] public section

/-!
# Summing the derivatives of all local probes
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}

abbrev Index (N : ℕ) := Fin N × Bool

def direction (x : Bool) := if x then X else Z

def probe (i : Index N) := localOp (direction i.2) i.1

theorem axis_direction (x : Bool) : Axis (direction x) := by
  cases x
  · exact z_axis
  · exact x_axis

theorem probe_norm (i : Index N) : ‖probe i‖ ≤ 1 := (axis_direction i.2).norm _

theorem total_eq (A : Op N) : total A = ∑ i, ‖ad (probe i) A‖ := by
  rw [Fintype.sum_prod_type]
  simp [total,grad,probe,direction]

theorem twice_eq (A : Op N) : twice A = ∑ i, ∑ j, ‖ad (probe j) (ad (probe i) A)‖ := by
  simp only [←total_eq]
  rw [Fintype.sum_prod_type]
  simp [twice,probe,direction]

theorem sum_probe (f : Op N → ℝ) :
    ∑ i, f (probe i) = ∑ d : Bool, ∑ i : Fin N, f (localOp (direction d) i) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem ad_left_sum {ι : Type*} [Fintype ι] (F : ι → Op N) (A : Op N) :
    ad (∑ i, F i) A = ∑ i, ad (F i) A := by
  simp only [ad_eq,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem forces (a : Expansion H k J R) (A : Op N) :
    ∑ i, ‖ad (ad (probe i) H) A‖ ≤ (8*k*J)*total A := by
  obtain ⟨ι,inst,B,S,ha,hb,hk,_,hj,_⟩ := a.parts
  have h (l : ι) : ∑ i, ‖ad (ad (probe i) (B l)) A‖ ≤
      (8*k)*(‖B l‖*∑ j ∈ S l, grad j A) := by
    rw [sum_probe (fun U => ‖ad (ad U (B l)) A‖),Fintype.sum_bool]
    linarith only [first_sum (hb l) (hk l) (axis_direction true) A,
      first_sum (hb l) (hk l) (axis_direction false) A]
  simp only [ha,map_sum,ad_left_sum]
  refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun l _ => h l).trans ?_
  rw [←Finset.mul_sum,mul_assoc (8*k:ℝ)]
  exact mul_le_mul_of_nonneg_left (incidence hj A) (by positivity)

theorem forces₂ (a : Expansion H k J R) (A : Op N) :
    ∑ i, ∑ j, ‖ad (ad (probe j) (ad (probe i) H)) A‖ ≤ (32*k^2*J)*total A := by
  obtain ⟨ι,inst,B,S,ha,hb,hk,_,hj,_⟩ := a.parts
  have h (l : ι) : ∑ i, ∑ j, ‖ad (ad (probe j) (ad (probe i) (B l))) A‖ ≤
      (32*k^2)*(‖B l‖*∑ j ∈ S l, grad j A) := by
    rw [sum_probe (fun U => ∑ j, ‖ad (ad (probe j) (ad U (B l))) A‖)]
    have h' (d : Bool) :
        ∑ i, ∑ j, ‖ad (ad (probe j) (ad (localOp (direction d) i) (B l))) A‖ ≤
          (16*k^2)*(‖B l‖*∑ j ∈ S l, grad j A) := by
      conv_lhs =>
        arg 2;ext i
        rw [sum_probe (fun U => ‖ad (ad U (ad (localOp (direction d) i) (B l))) A‖),
          Fintype.sum_bool]
      rw [Finset.sum_add_distrib]
      linarith only [second_sum (hb l) (hk l) (axis_direction d) (axis_direction true) A,
        second_sum (hb l) (hk l) (axis_direction d) (axis_direction false) A]
    rw [Fintype.sum_bool]
    linarith only [h' true,h' false]
  simp only [ha,map_sum,ad_left_sum]
  refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_
  conv_lhs => arg 2;ext;rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun l _ => h l).trans ?_
  rw [←Finset.mul_sum,mul_assoc (32*k^2:ℝ)]
  exact mul_le_mul_of_nonneg_left (incidence hj A) (by positivity)

end Squeezing.DiffuseSpin
