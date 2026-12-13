module

public import Quench.Three.Characters.Normalized
public import Quench.Three.Characters.Expansion

/-!
# The series of descendant multiplicities in a fixed conformal family

Removing the two powers of the primary gives an ordinary bivariate
series. Summation in one coordinate at a time is justified by the
thermal bound, including on a slice with a fixed descendant index.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase

variable {z t : ℂ}

def location (i : Index) (p : ℕ × ℕ) := Label.mk i p.2 p.1

def coeff (i : Index) (m n : ℕ) := count ⟨i,m,n⟩

def biMode (i : Index) (z t : ℂ) (p : ℕ × ℕ) :=
  (coeff i p.2 p.1:ℂ) * turn p.2 z * turn p.1 t

def fringe (i : Index) (z : ℂ) (n : ℕ) :=
  ∑' m, (coeff i m n:ℂ) * turn m z

theorem location_injective (i : Index) : Function.Injective (location i) := by
  rintro ⟨n,m⟩ ⟨k,r⟩ h
  simp only [location,Label.mk.injEq] at h
  exact Prod.ext h.2.2 h.2.1

theorem group_reindex (i : Index) (z t : ℂ) :
    (∑' p, groupMode i (location i p) z t) = group i z t := by
  apply (location_injective i).tsum_eq (f := fun a => groupMode i a z t)
  rintro ⟨j,m,n⟩ h
  by_cases hj : j = i
  · subst j
    exact ⟨(n,m),rfl⟩
  exact False.elim (h (ite_eq_right hj))

theorem biMode_eq (i : Index) (z t : ℂ) (p : ℕ × ℕ) :
    biMode i z t p = groupMode i (location i p) z t /
      (turn (rho i) z * turn (rho i) t) := by
  simp only [groupMode,location,ite_true,mode,Label.chiralL,Label.chiralR,
    turn_add,biMode,coeff]
  have h₁ : turn (rho i) z ≠ 0 := exp_ne_zero _
  have h₂ : turn (rho i) t ≠ 0 := exp_ne_zero _
  field_simp

theorem biMode_sum (i : Index) (hz : 0 < z.im) (ht : 0 < t.im) :
    HasSum (biMode i z t) (weight i * normalized i z * normalized i t) := by
  have hs : Summable (biMode i z t) :=
    (((group_summable i hz ht).comp_injective (location_injective i)).div_const
      (turn (rho i) z * turn (rho i) t)).congr (fun p => (biMode_eq _ _ _ p).symm)
  apply hs.hasSum_iff.mpr
  simp_rw [biMode_eq,tsum_div_const,group_reindex,family_identity i hz ht,normalized]
  ring_nf

theorem fringe_summable (i : Index) (n : ℕ) (hz : 0 < z.im) :
    Summable (fun m => (coeff i m n:ℂ) * turn m z) := by
  have h := (biMode_sum i hz (t := I) (by simp)).summable.prod_factor n
  refine (h.div_const (turn n I)).congr fun m => ?_
  exact mul_div_cancel_right₀ _ (show turn n I ≠ 0 from exp_ne_zero _)

theorem fringe_expansion (i : Index) (hz : 0 < z.im) :
    Expansion (fringe i z) (fun t => weight i * normalized i z * normalized i t) := by
  intro t ht
  refine (biMode_sum i hz ht).prod_fiberwise ?_
  intro n
  exact (fringe_summable i n hz).hasSum.mul_right (turn n t)

end Quench.Potts.Three.Modular
end
