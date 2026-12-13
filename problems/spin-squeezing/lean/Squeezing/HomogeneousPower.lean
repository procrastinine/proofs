module

public import Squeezing.HomogeneousDistance

@[expose] public section

/-!
# Late readouts for summable power laws on periodic lattices
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open GraphEnergy GraphDynamics GraphEnergy.Torus

variable {N d L : ℕ} [NeZero L] {J Jz p : ℝ}

/-- Each zero-diagonal matrix uses the minimum Euclidean distance on the torus. -/
def distances (e : Fin N ≃ Point d L) : Mat N :=
  Matrix.of fun i j => Real.log (radius (e i-e j))

theorem distance_formula (e : Fin N ≃ Point d L) (p : ℝ) (i j : Fin N) :
    radial (distances e) p i j = Torus.weight p (e i-e j) := by
  by_cases h : i = j
  · subst j
    simp [radial,weight_zero]
  have h' : e i-e j ≠ 0 := sub_ne_zero.mpr (e.injective.ne h)
  have h0 : 0 < radius (e i-e j) := lt_of_lt_of_le zero_lt_one (radius_lower h')
  rw [radial,Matrix.of_apply,ite_eq_right h,distances,Matrix.of_apply,Torus.weight,ite_eq_right h',
    Real.rpow_def_of_pos h0,mul_comm]

def unnormalized (hd : 0 < d) (p J Jz : ℝ) (k : ℕ) : Op (extra d k+2) :=
  xxz 0 J Jz (Matrix.of (fun i j => Torus.weight p (label hd k i - label hd k j)))

theorem physical (hd : 0 < d) (p J Jz : ℝ) (k : ℕ) :
    unnormalized hd p J Jz k =
      exchange J Jz (distances (label hd k)) (distances (label hd k)) p := by
  have h : radial (distances (label hd k)) p =
      Matrix.of (fun i j => Torus.weight p (label hd k i - label hd k j)) :=
    Matrix.ext (distance_formula _ _)
  rw [unnormalized,bonds_eq,exchange,h]

theorem normalization (hd : 0 < d) (hp : 0 ≤ p) (J Jz : ℝ) (k : ℕ) :
    unnormalized hd p J Jz k =
      (mass d (k+2) p:ℂ) • power hd p J Jz k := by
  have hm : 0 < mass d (k+2) p := mass_pos hd (by omega) hp
  have h : Matrix.of (fun i j => Torus.weight p (label hd k i - label hd k j)) =
      mass d (k+2) p • Torus.profile (label hd k) p := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,Torus.profile,Matrix.of_apply,Matrix.of_apply,
      mul_div_cancel₀ _ hm.ne']
  rw [unnormalized,h,power,bonds_eq,bonds_eq,bonds,bonds,smul_comm J,smul_comm Jz,V_scale]
  module

theorem normalized_physical (hd : 0 < d) (p J Jz : ℝ) (k : ℕ) :
    SpinHamiltonian (power hd p J Jz k) := by
  rw [power,bonds_eq]
  exact bonds_physical _ _

theorem affine_twists {A B : Op N} (ha : SpinHamiltonian A) (hb : AffineImage A B)
    (ht : Twists B) : Twists A := by
  obtain ⟨c,r,rfl⟩ := hb
  obtain ⟨b,e,q,j⟩ := joint_exists ha.1 ha.2
  exact j.twists (relative_pull ((j.affine c r).twists_iff.mp ht))

/-- A single exponent works for the entire size sequence and both time conventions.
The exceptional set is at most countable and the statement has no upper time bound. -/
theorem torus (hd : 0 < d) (hs : Separates J Jz) :
    ∀ᶠ p in cocountable, LateGain (unnormalized hd p J Jz) ∧
       (0 ≤ p → LateGain (power hd p J Jz)) := by
  have h : ∀ᶠ p in cocountable, ∀ k, Twists (unnormalized hd p J Jz k) :=
    generic_forall fun k => by
      simp_rw [physical]
      exact exchange_twists _ _ hs
  filter_upwards [h] with p hp
  refine ⟨optimum (extra_top hd) hp,fun h0 => optimum (extra_top hd) fun k => ?_⟩
  apply affine_twists (normalized_physical hd p J Jz k) _ (hp k)
  refine ⟨mass d (k+2) p,0,?_⟩
  rw [normalization hd h0,Complex.ofReal_zero]
  module

end Squeezing.Homogeneous
