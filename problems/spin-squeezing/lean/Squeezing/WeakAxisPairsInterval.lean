module

public import Squeezing.WeakAxisPairsPath
public import Squeezing.GraphEnergyClippedPathCycleBounds

@[expose] public section

/-!
# A lower bound on an open chain at any scale

Cutting a path into smaller paths keeps every bond exactly once. An
endpoint shared by two subintervals carries no penalty because both
the exchange energy and the axial sum are indexed by bonds.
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


open Clipped.Path (energy bonds energy_nn)
variable {r m n : ℕ} {y z : ℝ}

def firstPart (q : Fin (m+n+1) ↪ Fin N) : Fin (m+1) ↪ Fin N where
  toFun i := q ⟨i.val,by omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val (q.injective h)
    exact Fin.ext he

def lastPart (q : Fin (m+n+1) ↪ Fin N) : Fin (n+1) ↪ Fin N where
  toFun i := q ⟨m+i.val,by omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val (q.injective h)
    exact Fin.ext (Nat.add_left_cancel he)

theorem sum_parts (q : Fin (m+n+1) ↪ Fin N) (f : Fin N → Fin N → ℝ) :
    (∑ e : Fin (m+n), f (q e.castSucc) (q e.succ)) =
    (∑ e : Fin m, f (firstPart q e.castSucc) (firstPart q e.succ)) +
    ∑ e : Fin n, f (lastPart q e.castSucc) (lastPart q e.succ) := by
  rw [Fin.sum_univ_add]
  rfl

theorem short (q : Fin (r+1) ↪ Fin N) (h : y^2+z^2=1) (hv : ‖v‖ = 1)
    (hr : r ≤ b) :
    -bonds q v y z ≤ 1 + 2*(b:ℝ)*(b+1)*energy q v := by
  refine (Clipped.Path.lower q h hv).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (energy_nn q v)))
  have hh : (r:ℝ) ≤ b := by exact_mod_cast hr
  gcongr

theorem interval (q : Fin (r+1) ↪ Fin N) (h : y^2+z^2=1) (hv : ‖v‖ = 1)
    (hb : 0 < b) :
    -bonds q v y z ≤ 1 + (r:ℝ)/b + 2*(b:ℝ)*(b+1)*energy q v := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r ≤ b
    · exact (short q h hv hr).trans (add_le_add
        (le_add_of_nonneg_right (by positivity)) le_rfl)
    obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hr)
    subst r
    have hu := ih n (by omega) (lastPart q)
    have hs := short (firstPart q) h hv (le_rfl : b ≤ b)
    have hb' : (b:ℝ) ≠ 0 := by positivity
    have he' : ((b+n:ℕ):ℝ)/b = 1+(n:ℝ)/b := by
      rw [Nat.cast_add,add_div,div_self hb']
    unfold Clipped.Path.bonds Clipped.Path.energy at hu hs ⊢
    rw [he',sum_parts q (fun i j => Radius.separation v i j^2),
      sum_parts q (fun i j => expval (Clipped.Path.field y z i * Clipped.Path.field y z j) v)]
    linarith only [hu,hs]


theorem interval_z (q : Fin (r+1) ≃ Fin N) (hb : 0 < b) (v : Space N) :
    -(∑ e : Fin r, expval (site Z (q e.castSucc) * site Z (q e.succ)) v) ≤
      (1 + (r:ℝ)/b)*‖v‖^2 + 2*(b:ℝ)*(b+1)*expval (links q) v := by
  by_cases hv : v = 0
  · simp [hv,expval]
  obtain ⟨u,hu,he⟩ := normalize_vector hv
  have hh := interval q.toEmbedding (by norm_num : (0:ℝ)^2+1^2=1) hu hb
  simp only [Clipped.Path.bonds,Clipped.Path.field_z,Clipped.Path.energy,
    Radius.separation,Equiv.coe_toEmbedding,←links_eval q u] at hh
  conv_lhs => rw [he]
  conv_rhs => rhs; rw [he]
  simp only [eval_scaled,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖v‖)]

end Pairs
end Squeezing.WeakAxis
