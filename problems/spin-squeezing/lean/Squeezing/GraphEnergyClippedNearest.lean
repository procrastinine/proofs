module

public import Squeezing.GraphEnergyClippedPaths
public import Squeezing.RadiusBonds

@[expose] public section

/-!
# The nearest-neighbor walk in arbitrary dimension

The coupling is the uniform average over both orientations of every
coordinate direction. Length two in one coordinate is allowed, so
opposite steps may have the same endpoint.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)
open Torus (Point cube cube_card)
open Radius.Cells (direction)
variable {d L m : ℕ} [NeZero d] [NeZero L]


omit [NeZero d] in
theorem direction_ne (a : Fin d × Bool) (hL : 2 ≤ L) : direction a L ≠ 0 := by
  have hu : (1:Fin L) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    rw [Fin.val_one',Nat.mod_eq_of_lt (show 1 < L by omega),Fin.val_zero] at hh
    omega
  intro h
  have he := congrFun h a.1
  cases a with
  | mk i b =>
    cases b <;> simp [Radius.Cells.direction,hu] at he

def nearest (d : ℕ) [NeZero d] (hL : 2 ≤ L) : Walk (Point d L) where
  w x := ∑ a : Fin d × Bool, if direction a L = x then ((2:ℝ)*d)⁻¹ else 0
  nonneg x := sum_nonneg fun _ _ => by split <;> positivity
  zero := sum_eq_zero fun a _ => ite_eq_right (direction_ne a hL)
  total := by
    have hd := NeZero.pos d
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_comm (d:ℝ) 2,
      mul_inv_cancel₀ (by positivity : 2*(d:ℝ) ≠ 0)]

theorem nearest_symbol (hL : 2 ≤ L) (k : Mode (Point d L)) :
    (d:ℝ) * (nearest d hL).rate k = ∑ i, step (direction (i,true) L) k := by
  have hh (i : Fin d) : step (direction (i,false) L) k = step (direction (i,true) L) k := by
    rw [show direction (i,false) L = -direction (i,true) L from rfl,step,step,
      k.map_neg_eq_conj,Complex.conj_re]
  have hd := NeZero.pos d
  simp only [rate,nearest,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,Fintype.sum_prod_type,Fintype.sum_bool,hh,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by field_simp; ring

open Fin.NatCast in
omit [NeZero d] in
theorem coordinate_path (x : Point d L) :
    (∑ i, (x i).val • direction (i,true) L) = x := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,Radius.Cells.direction,ite_true,
    smul_ite,smul_zero,sum_ite_eq,mem_univ,nsmul_one]
  exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (x j).isLt])

theorem nearest_step (hL : 2 ≤ L) (k : Mode (Point d L)) {x : Point d L}
    (hx : x ∈ cube d L m) :
    step x k ≤ (d:ℝ)^2 * (m:ℝ)^2 * (nearest d hL).rate k := by
  have hh := path_step k (fun i => direction (i,true) L) (m:=m) (a:=fun i => (x i).val)
    (fun i => ((mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2).le)
  rw [coordinate_path,Fintype.card_fin,←nearest_symbol hL] at hh
  exact hh.trans_eq (by ring)

theorem nearest_boxes (d : ℕ) [NeZero d] (hL : 2 ≤ L) :
    (nearest d hL).Boxes d L ((d:ℝ)^2) 2 := by
  have hd := NeZero.pos d
  apply boxes_of_cube _ (by positivity) (by norm_num)
  intro m _ hm k
  refine (sum_le_sum fun x hx => nearest_step hL k hx).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,cube_card d hm,Nat.cast_pow,Real.rpow_two]
  ring


def nearestCost (d : ℕ) := boxCost d ((d:ℝ)^2) 2

theorem nearest_trace (hd : 3 ≤ d) (hL : 2 ≤ L) (hμ : 0 ≤ μ) :
    (nearest d hL).trace μ ≤ nearestCost d * volume (Point d L) :=
  boxes_trace _ (nearest_boxes d hL) (by exact_mod_cast (show 2 < d by omega)) hμ

end Walk


end Squeezing.GraphEnergy.Clipped
