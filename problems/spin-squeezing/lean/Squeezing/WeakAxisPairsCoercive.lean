module

public import Squeezing.WeakAxisPairsRows
public import Squeezing.WeakAxisPairsInterval

@[expose] public section

/-!
# A lower bound on signed axial interactions

A path ordering controls the signed axial sum once its singlet energy
and the exchange energy with absolute weights are bounded by the
physical exchange Hamiltonian. The row sums can have a nonzero total
deviation from the nominal shear rate.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


variable {r : ℕ} {γ C : ℝ} {K : Op N}

theorem defect_nn (W : Mat N) (γ : ℝ) : 0 ≤ rowDefect W γ :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem scaled_interval (q : Fin (r+1) ≃ Fin N) (hb : 0 < b) (v : Space N)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    -(γ*(∑ e : Fin r, expval (site Z (q e.castSucc) * site Z (q e.succ)) v)) ≤
      (1+(N:ℝ)/b)*‖v‖^2 + 4*(b:ℝ)^2*expval (links q) v := by
  have hr : r+1 = N := by simpa using Fintype.card_congr q
  have hr' : (r:ℝ) ≤ N := by exact_mod_cast (show r ≤ N by omega)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h0 := links_nn q v
  rw [←mul_neg]
  refine (mul_le_mul_of_nonneg_left (interval_z q hb v) hγ).trans ?_
  refine (mul_le_of_le_one_left (by positivity) hγ').trans ?_
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ h0)
  · gcongr
  · nlinarith

theorem axial_lower (q : Fin (r+1) ≃ Fin N) (hw : Regular W) (hb : 0 < b)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (v : Space N) :
    -expval (component Z W) v ≤
      5*(b:ℝ)^2*(expval (links q) v + absoluteEnergy W v) +
        3*(1+rowDefect W γ + (N:ℝ)/b)*‖v‖^2 := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hh := (abs_le.mp (replace_rows q hw v γ (by positivity : 0 < (b:ℝ)))).1
  have hv := scaled_interval q hb v hγ hγ'
  have hl := links_nn q v
  have he := energy_nn W v
  have ht : (b:ℝ) ≤ (b:ℝ)^2 := by nlinarith
  have hs : 5*(N:ℝ)/(4*b) = 5/4*(N/b:ℝ) := by ring
  rw [hs] at hh
  linarith only [hh,hv,mul_le_mul_of_nonneg_right ht hl,mul_le_mul_of_nonneg_right ht he,
    mul_nonneg (sq_nonneg (b:ℝ)) he,sq_nonneg ‖v‖,
    mul_nonneg (defect_nn W γ) (sq_nonneg ‖v‖),
    mul_nonneg (show 0 ≤ (N:ℝ)/b by positivity) (sq_nonneg ‖v‖)]

theorem comparable_nn (q : Fin (r+1) ≃ Fin N) (hC : 0 < C)
    (hk : expval (links q) v + absoluteEnergy W v ≤ C*expval K v) : 0 ≤ expval K v :=
  nonneg_of_mul_nonneg_right ((add_nonneg (links_nn q v) (energy_nn W v)).trans hk) hC

theorem coercive_at (q : Fin (r+1) ≃ Fin N) (hw : Regular W) (hb : 0 < b)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hg : 0 ≤ g) (hC : 0 < C)
    (hs : 10*g*C*(b:ℝ)^2 ≤ 1)
    (hk : expval (links q) v + absoluteEnergy W v ≤ C*expval K v) :
    expval K v ≤ 2*expval (K + (g:ℂ) • component Z W) v +
        6*g*(1+rowDefect W γ + (N:ℝ)/b)*‖v‖^2 := by
  have hh := (axial_lower q hw hb hγ hγ' v).trans (add_le_add
    (mul_le_mul_of_nonneg_left hk (by positivity)) le_rfl)
  rw [form_add,expval_rsmul]
  linarith only [mul_le_mul_of_nonneg_left hh hg,
    mul_le_mul_of_nonneg_right hs (comparable_nn q hC hk)]


theorem choose_scale {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ b : ℕ, 0 < b ∧ x*(b:ℝ)^2 ≤ 1 ∧ (1:ℝ)/b ≤ 2*Real.sqrt x := by
  have ht := Real.sqrt_pos.mpr hx
  have hu : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx'
  let b := ⌊1/Real.sqrt x⌋₊
  have hb : 1 ≤ b := (Nat.one_le_floor_iff _).mpr ((one_le_div ht).mpr hu)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨b,hb,?_,?_⟩
  · have hh : (b:ℝ)*Real.sqrt x ≤ 1 := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
    have he := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow,Real.sq_sqrt hx.le,one_pow,mul_comm] at he
    exact he
  · have he : 1/Real.sqrt x < (b:ℝ)+1 := Nat.lt_floor_add_one _
    apply (div_le_iff₀ (show (0:ℝ) < b by linarith)).mpr
    linarith only [(div_lt_iff₀ ht).mp he,mul_le_mul_of_nonneg_right hb' ht.le]

/-- At the inverse square root length scale, each block and each unit
of row sum deviation costs a constant times the anisotropy. -/
theorem coercive (q : Fin (r+1) ≃ Fin N) (hw : Regular W)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hg : 0 < g) (hC : 0 < C)
    (hs : 10*g*C ≤ 1)
    (hk : expval (links q) v + absoluteEnergy W v ≤ C*expval K v) :
    expval K v ≤ 2*expval (K + (g:ℂ) • component Z W) v +
        6*g*(1+rowDefect W γ + 2*N*Real.sqrt (10*g*C))*‖v‖^2 := by
  obtain ⟨b,hb,hu,hd⟩ := choose_scale (by positivity) hs
  refine (coercive_at q hw hb hγ hγ' hg.le hC hu hk).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)) (sq_nonneg _))
  convert mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) N) using 1 <;> ring

end Pairs
end Squeezing.WeakAxis
