import Kpz.Profile.ScatterMomentLocal
import Kpz.Profile.ScatterMomentSeries

/-!
# Fourier fibres of current and charge differences

Absorption gives a fibre for each transported vector at every momentum.
This allows the absolutely convergent mixed correlations to be summed
before taking any scaling limit.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Kpz.LaxFamily Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Scatter Scatter.RectangleModule Cut Cut.Contact Cut.Innovation

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)
  {q : Matrix (Fin d) (Fin d) ℂ}

lemma row_fibred (u k : ℝ) :
    Fibred k (R.realGate S hS ha.le ha₁ u).Trow :=
  Gate.fibred_Trow _ (R.realGate_absorption S hS ha.le ha₁ u)
    (Real.sqrt_nonneg _) (half_pos (Casimir.decrease_pos (Casimir.d_one S)
      (positive_width ha₁ s) u)) zero_lt_one k

lemma current_fibre (q : Matrix (Fin d) (Fin d) ℂ) (u k : ℝ) :
    HasFib k (((Real.sqrt (chi q):ℂ)⁻¹) • rowCurrent R hS ha₁ ha q u)
      (((R.realGate S hS ha.le ha₁ u).Tf k (xk q k) - xk q k : Kf d) : Hs d) := by
  have h := hasFib_xv (q := q) k
  have he := ((row_fibred R hS ha₁ ha u k).hasFib_apply h).sub h
  rw [xv_eq,map_smul,← smul_sub] at he
  exact he

lemma charge_fibre (hh : qᴴ = q) (ht : trace q = 0) (u k : ℝ) :
    let b := cut R S hS ha₁ ha q u
    HasFib k (((Real.sqrt (chi q):ℂ)⁻¹) • (Sh (-1) b - b))
      (((R.realGate S hS ha.le ha₁ u).Tf k (ek q k) - ek q k : Kf d) : Hs d) := by
  have h := hasFib_ev ht k
  have he := ((row_fibred R hS ha₁ ha u k).hasFib_apply h).sub h
  rw [ev,map_smul,Gate.Trow_qv _ (row_charge R hS ha₁ ha hh ht u),zero_sub,bn_translate,
    ←smul_sub,sub_right_comm,add_sub_cancel_left] at he
  exact he

lemma diff_fibre (hh : qᴴ = q) (ht : trace q = 0) (u v k : ℝ) :
    let b := cut R S hS ha₁ ha q u - cut R S hS ha₁ ha q v
    HasFib k (((Real.sqrt (chi q):ℂ)⁻¹) • (Sh (-1) b - b))
      (((R.realGate S hS ha.le ha₁ u).Tf k (ek q k) -
        (R.realGate S hS ha.le ha₁ v).Tf k (ek q k) : Kf d) : Hs d) := by
  have he := (charge_fibre R hS ha₁ ha hh ht u k).sub (charge_fibre R hS ha₁ ha hh ht v k)
  rw [←Submodule.coe_sub,sub_sub_sub_cancel_right,←smul_sub] at he
  dsimp only
  rw [map_sub,sub_sub_sub_comm]
  exact he

variable {x y : Kf d} {X Y : Hs d} {c k : ℝ} {b : ℂ}

theorem normalized_fibre_pair (hc : 0 < c)
    (hx : HasFib k (((Real.sqrt c : ℂ)⁻¹) • X) (x : Hs d))
    (hy : HasFib k (((Real.sqrt c : ℂ)⁻¹) • Y) (y : Hs d))
    (hs : HasSum (fun m : ℤ => rowPhase k ^ m * ((c:ℂ)⁻¹ * ⟪X,Sh m Y⟫_ℂ)) b) :
    ⟪x,y⟫_ℂ = b := by
  have he (m : ℤ) : ⟪((Real.sqrt c:ℂ)⁻¹) • X,Sh m (((Real.sqrt c:ℂ)⁻¹) • Y)⟫_ℂ =
      (c:ℂ)⁻¹ * ⟪X,Sh m Y⟫_ℂ := by
    rw [map_smul,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
      ←mul_assoc,←mul_inv,←Complex.ofReal_mul,Real.mul_self_sqrt hc.le]
  have hs' := hs.summable.norm
  simp only [norm_mul,norm_zpow,rowPhase_norm,_root_.one_zpow,one_mul] at hs'
  have h := fiber_ip hx hy (by simp only [he,norm_mul];exact hs')
  simp only [he,ph_neg_eq] at h
  exact h.unique hs

theorem current_fibre_pair (hc : 0 < c)
    (hx : HasFib k (((Real.sqrt c : ℂ)⁻¹) • X) (x : Hs d))
    (hy : HasFib k (((Real.sqrt c : ℂ)⁻¹) • (Sh (-1) Y - Y)) (y : Hs d))
    (hs : HasSum (fun m : ℤ => rowPhase k ^ m * ((c:ℂ)⁻¹ * ⟪X,Sh m Y⟫_ℂ)) b) :
    ⟪x,y⟫_ℂ = (rowPhase k-1)*b := by
  apply normalized_fibre_pair hc hx hy
  convert first_difference hs using 1
  funext m
  rw [map_sub,Sh_add,← sub_eq_add_neg,inner_sub_right,mul_sub (c:ℂ)⁻¹]

theorem charge_fibre_pair (hc : 0 < c)
    (hx : HasFib k (((Real.sqrt c : ℂ)⁻¹) • (Sh (-1) X - X)) (x : Hs d))
    (hs : HasSum (fun m : ℤ => rowPhase k ^ m * ((c:ℂ)⁻¹ * ⟪X,Sh m X⟫_ℂ)) b) :
    ⟪x,x⟫_ℂ = ((Dk k ^ 2 : ℝ) : ℂ)*b := by
  apply normalized_fibre_pair hc hx hx
  convert second_difference hs using 1
  funext m
  rw [map_sub,Sh_add,←sub_eq_add_neg,inner_sub_left,Kpz.Fibre.inner_Sh_left,
    neg_neg,map_sub,Sh_add,Sh_add,show 1+(m-1)=m by ring,add_comm 1,
    inner_sub_right,inner_sub_right]
  ring

end Kpz.Profile.Optical
