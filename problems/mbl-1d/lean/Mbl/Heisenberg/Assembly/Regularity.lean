module

public import Mbl.Heisenberg.Assembly.Overlap
public import Mbl.Heisenberg.Assembly.Error

/-!
# Regularity on a fixed choice of cuts

When the choices and field bins agree, the sector energy is Lipschitz
in the core fields. We keep its smaller coefficient on the controls to
use in the separation estimate.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows.System

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
  (D : w.System u mesh)

include D

lemma four_le : 1 ≤ u^4 := one_le_pow₀ D.large.le

lemma inv_four_le : (u^4)⁻¹ ≤ u^4 :=
  (inv_le_one_of_one_le₀ D.four_le).trans D.four_le

lemma core_bound {k : ℤ} (hk : k ∈ b.cells) (σ : w.Choice) {x y : Sample}
    (hx : D.good σ k x) (hy : D.good σ k y) (hs : mesh.same b.volume x y)
    (s : Config b.volume) :
    |D.coreEnergy k hk (σ (k-1)) (σ k) x s - D.coreEnergy k hk (σ (k-1)) (σ k) y s| ≤
      u^4 * ∑ z ∈ w.interior σ k, |x z-y z| +
      (u^4)⁻¹ * ∑ z ∈ w.control σ k, |x z-y z| := by
  let z := restrictConfig (w.controls_volume k hk (σ (k-1)) (σ k)) s
  refine (D.sol k hk (σ (k-1)) (σ k) z).E_bound x ?_ ((hx hk).2 z) y ?_ ((hy hk).2 z)
    (fun i hi => hs i (w.fields_volume k hk _ _ hi)) _
  · rw [w.problem_active]
    exact (hx hk).1
  · rw [w.problem_active]
    exact (hy hk).1

variable (σ : w.Choice) (k : ℤ) (hk : k ∈ b.cells) (x y : Sample)
include hk

lemma E_lip (hx : D.good σ k x) (hy : D.good σ k y) (hs : mesh.same b.volume x y)
    (a : ℝ) (ha : 0 ≤ a) (hd : ∀ i ∈ b.around k R, |x i-y i| ≤ a) (s : Config b.volume) :
    |D.E σ k x s - D.E σ k y s| ≤ Real.exp D.K * a := by
  have hu := D.pos
  have hsub := fields_near (w := w) hk le_rfl (by omega) (σ (k-1)) (σ k)
  have hcard {S : Finset ℤ} (h : S ⊆ w.region σ k) : (S.card:ℝ) ≤ u :=
    (show (S.card:ℝ) ≤ (w.region σ k).card by exact_mod_cast card_le_card h).trans
      (w.fields_le k hk _ _ D.hB)
  have hsum {S : Finset ℤ} (h : S ⊆ w.region σ k) : ∑ z ∈ S, |x z-y z| ≤ u*a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcard h) ha)
    simpa [nsmul_eq_mul] using sum_le_card_nsmul S (fun z => |x z-y z|) a
      (fun z hz => hd _ (hsub (h hz)))
  have hi := hsum (w.core_fields k (σ (k-1)) (σ k))
  have hc := hsum (w.controls_fields k (σ (k-1)) (σ k))
  have hm : w.middle k (σ k) ⊆ w.region σ k :=
    (w.middle_controls k _ _).trans (w.controls_fields k _ _)
  have hmid : |w.middleEnergy k hk (σ k) x s - w.middleEnergy k hk (σ k) y s| ≤ u^4*(u*a) := by
    refine (bare_energy_variation _ (fun i hi => hd i (hsub (hm hi)))).trans ?_
    exact (mul_le_mul (hcard hm) (by linarith : a/2 ≤ a) (by positivity) hu.le).trans
      (le_mul_of_one_le_left (by positivity) D.four_le)
  rw [E,E,dite_eq_left hk,dite_eq_left hk,add_sub_add_comm]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ((D.core_bound hk σ hx hy hs s).trans
    (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
      (mul_le_mul D.inv_four_le hc (by positivity) (by positivity)))) hmid) ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (D.power_for_K (by linarith [D.hu] : 3 ≤ u)) ha)
  exact le_of_eq (by ring)

theorem regularity (hm : corePower r ≤ w.m)
    (hx : D.good σ k x) (hx' : D.good σ (k+1) x) (hy : D.good σ k y) (hy' : D.good σ (k+1) y)
    (hs : mesh.same b.volume x y) (a : ℝ) (ha : 0 ≤ a)
    (hd : ∀ i ∈ b.around k R, |x i-y i| ≤ a) :
    (∀ s, |D.E σ k x s - D.E σ k y s| ≤ Real.exp D.K * a) ∧
      ‖D.P σ k x - D.P σ k y‖ ≤ Real.exp (-D.Q) * a :=
  ⟨D.E_lip σ k hk x y hx hy hs a ha hd,D.P_lip σ k x y hm hx hx' hy hy' hs a ha hd⟩

end Mbl.Heisenberg.Rotation.Windows.System
