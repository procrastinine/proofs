module

public import Squeezing.GraphEnergyVolumeGrid
public import Squeezing.GraphEnergyVolumeRecord

@[expose] public section

/-!
# A common measurement and a realization of the grid

Splitting the sites into two groups provides a simultaneous readout
of two planar coordinates. Each grid point is the rescaled mean of
a faithful polarized product in a suitable planar direction.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open Exchange ThermalQuench GraphDynamics GibbsSymmetry
variable {N : ℕ} {x y p β J Jz : ℝ} {A : Single} {i j : Fin N}
variable {P : Mat N}


theorem split_basis (hn : 2 ≤ N) :
    ∃ (e : OrthonormalBasis (Config N) ℂ (Space N)) (S : Finset (Fin N)),
      Reads e X S ∧ Reads e Y Sᶜ ∧ N ≤ 3*S.card ∧ N ≤ 3*Sᶜ.card := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show N/2 ≤ (univ : Finset (Fin N)).card by simp; omega)
  let A := fun i => if i ∈ S then X else Y
  have ha (i : Fin N) : Axis (A i) := by
    unfold A
    split
    · exact x_axis
    exact y_axis
  obtain ⟨e,he⟩ := SharpPressure.axes_basis ha
  refine ⟨e,S,?_,?_,by omega,?_⟩
  · intro z i hi
    simpa only [A,ite_eq_left hi] using he z i
  · intro z i hi
    simpa only [A,ite_eq_right (mem_compl.mp hi)] using he z i
  rw [card_compl,Fintype.card_fin]
  omega

theorem polar (x y : ℝ) : ∃ p a b : ℝ,
    0 ≤ p ∧ p^2 = x^2+y^2 ∧ a^2+b^2 = 1 ∧ a*p=x ∧ b*p=y := by
  let p := Real.sqrt (x^2+y^2)
  have he : p^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  rcases hp.eq_or_lt with h|h
  · refine ⟨p,1,0,hp,he,by norm_num,?_,?_⟩ <;>
      rw [←h] at he ⊢ <;> nlinarith only [he,sq_nonneg x,sq_nonneg y]
  refine ⟨p,x/p,y/p,hp,he,?_,div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne'⟩
  rw [div_pow,div_pow,←add_div,←he,div_self (by positivity)]

theorem realize {u : ℝ} (hn : 0 < N) (i j : Fin (side N u)) :
    ∃ p a b : ℝ, 0 ≤ p ∧ |p| < 1 ∧ N*p^2 ≤ width N u/2 ∧ a^2+b^2 = 1 ∧
      Real.sqrt N*(a*p) = i.val ∧ Real.sqrt N*(b*p) = j.val := by
  obtain ⟨p,a,b,hp,he,hu,hx,hy⟩ :=
    polar (i.val/Real.sqrt N) (j.val/Real.sqrt N)
  have hs : N*p^2 ≤ width N u/2 := by
    rw [he,div_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_add,
      mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),mul_div_cancel₀ _ (by positivity)]
    linarith only [grid_bound hn i,grid_bound hn j]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hw : width N u ≤ N := by nlinarith only [width_sq hn u,hN]
  have hh : p^2 ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
    linarith only [hs,hw]
  refine ⟨p,a,b,hp,by rw [abs_of_nonneg hp]; nlinarith,hs,hu,?_,?_⟩
  · rw [hx,mul_div_cancel₀ _ (by positivity)]
  rw [hy,mul_div_cancel₀ _ (by positivity)]

end Squeezing.GraphEnergy.Volume
