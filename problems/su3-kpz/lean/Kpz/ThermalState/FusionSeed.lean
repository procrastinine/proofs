import Kpz.ThermalState.FusionKernel

/-!
# Height and width differences of the seed solution
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def axis (n : ℕ) (a : Jet.Plane d) := (n:ℤ) + a.val + 2

def area (d b : ℕ) : ℂ := (b:ℂ)*(d-b)

lemma area_eq (a : Jet.Plane d) : area d (a.val+1) = (amplitude a:ℂ) := by
  unfold area amplitude height
  push_cast
  rfl

def seed (d : ℕ) : Layers d := fun n a =>
  ((size d n:ℂ)/d) • kernel (axis n a)

lemma seed_bounded (d : ℕ) : BoundedBelow (seed d) :=
  ⟨1,fun _ _ => (kernel_supported (by unfold axis; omega)).smul _⟩

lemma seed_prior (a : Jet.Plane d) (n : ℕ) :
    prior d n (seed d) a = ((n:ℂ)*(n+d)/d) • kernel (axis n a - 1) := by
  cases n with
  | zero => simp [prior_zero]
  | succ n =>
    rw [prior_succ,seed,show axis (n+1) a-1 = axis n a by unfold axis;omega,size]
    push_cast
    rfl

lemma seed_side (a : Jet.Plane d) (n : ℕ) :
    ∑ b ∈ adjacent a, ((amplitude b:ℂ)/d) • kernel (axis n b) =
      (area d a.val/d) • kernel (axis n a - 1) +
      (area d (a.val+2)/d) • kernel (axis n a + 1) := by
  have he := across_adjacent a
    (fun j => (area d j/d) • kernel ((n:ℤ)+j+1))
    (by simp [area]) (by simp [area])
  simp only [area_eq] at he
  have h (b : Jet.Plane d) : (n:ℤ) + ((b.val+1:ℕ):ℤ)+1 = axis n b := by
    unfold axis; omega
  simp only [h,show (n:ℤ) + (a.val:ℤ)+1 = axis n a-1 by unfold axis;omega,
    show (n:ℤ) + ((a.val+2:ℕ):ℤ)+1=axis n a+1 by unfold axis;omega] at he
  exact he

lemma seed_step (a : Jet.Plane d) (n : ℕ) :
    step d n (seed d n) a =
      (((size d n:ℂ) + (amplitude a:ℂ))/d) • Z (kernel (axis n a)) -
      ((area d a.val/d) • kernel (axis n a - 1) +
        (area d (a.val+2)/d) • kernel (axis n a + 1)) := by
  have h (b : Jet.Plane d) :
      (size d n:ℂ)⁻¹ * ((amplitude b:ℂ) * ((size d n:ℂ) / d)) = (amplitude b:ℂ)/d := by
    have h₀ : (size d n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos d n).ne'
    rw [←mul_assoc,mul_comm _ (amplitude b:ℂ),mul_assoc,←mul_div_assoc,
      inv_mul_cancel₀ h₀,mul_one_div]
  rw [←seed_side]
  simp only [step,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    lateral_apply,across_apply,seed,map_smul,smul_sub,Finset.smul_sum,smul_smul,h]
  rw [←add_sub_assoc,←add_smul,add_div]

theorem equation_seed (d : ℕ) : equation d (seed d) = point d 1 1 := by
  funext n a
  let c := ((n:ℂ)+d-a.val)/d
  let k := axis n a
  have h₀ : ((size d n:ℂ)+(amplitude a:ℂ))/d = c*(k:ℂ) := by
    unfold c k axis size amplitude height
    push_cast;ring
  have h₁ : area d a.val/d + (n:ℂ)*(n+d)/d = c*((k:ℂ)-2) := by
    unfold c k axis area
    push_cast;ring
  have h₂ : area d (a.val+2)/d + (size d (n+1):ℂ)/d = c*((k:ℂ)+2) := by
    unfold c k axis area size
    push_cast;ring
  have h₃ : axis (n+1) a = k+1 := by unfold k axis;omega
  have ha : 2 ≤ k := by unfold k axis;omega
  rw [equation_apply,Pi.sub_apply,Pi.sub_apply,seed_step,seed_prior,seed,h₃]
  have rearrange (x y z u v : Atoms) : x-(y+z)-u-v=x-(y+u)-(z+v) := by abel
  rw [rearrange,←add_smul,←add_smul,h₀,h₁,h₂,mul_smul,mul_smul,mul_smul,
    ←smul_sub,←smul_sub,kernel_relation ha,point]
  have he : k=2 ↔ a.val+1=1 ∧ n+1=1 := by unfold k axis;omega
  simp only [←he]
  split
  · rename_i hk
    obtain ⟨he₁,he₂⟩ := he.mp hk
    have hn : n = 0 := by omega
    have ha' : a.val = 0 := by omega
    have hd : 0 < d := by omega
    simp [c,hn,ha',hd.ne']
  · exact smul_zero _

theorem Resolvent.fundamental (R : Resolvent d) : R.value 1 1 = seed d :=
  equation_unique (R.bounded _ _) (seed_bounded d) ((R.solves _ _).trans (equation_seed d).symm)

end Kpz.ThermalState.Fusion
