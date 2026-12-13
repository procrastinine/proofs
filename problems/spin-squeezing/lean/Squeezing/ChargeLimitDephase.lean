module

public import Squeezing.ChargeLimitDiagonal
public import Squeezing.MixedDephasing

@[expose] public section

/-!
# Local spin observables under independent sign averaging
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open ChainOperators (flip)
variable {i j : Fin N}

def FlipRow (A : Op N) (i : Fin N) :=
  ∃ f : Config N → ℂ, ∀ (v : Space N) (x : Config N), A v x = f x * v (flip i x)

theorem x_row (i : Fin N) : FlipRow (sx i) i :=
  ⟨fun _ => 1/2,fun _ _ => rfl⟩

abbrev siteY (i : Fin N) := transverseSite i 1 0

theorem y_entry (i : Fin N) (v : Space N) (x : Config N) :
    siteY i v x = (Exchange.z x i * -Complex.I) * v (flip i x) := by
  change Exchange.z x i * (((0:ℝ):ℂ)*v x + (-((1:ℝ):ℂ)*Complex.I)*v (flip i x)) = _
  simp [mul_assoc]

theorem y_row (i : Fin N) : FlipRow (siteY i) i :=
  ⟨fun x => Exchange.z x i * -Complex.I,y_entry i⟩

theorem y_sq (i : Fin N) : siteY i * siteY i = ((1/4:ℝ):ℂ) • (1:Op N) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  rw [mul_apply_eq_comp,y_entry,y_entry,show flip i (flip i x) = x from (flip i).left_inv x]
  change _ = ((1/4:ℝ):ℂ)*v x
  cases he : x i <;> simp [Exchange.z,ChainOperators.flip,he] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem FlipRow.right (h : FlipRow A i) : FlipRow (A*jz N) i := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun x => f x * (∑ k,Exchange.z (ChainOperators.flip i x) k),?_⟩
  intro w x
  rw [mul_apply_eq_comp,hf,jz,diagonal_apply,mul_assoc]

theorem FlipRow.left (h : FlipRow A i) : FlipRow (jz N*A) i := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun x => (∑ k,Exchange.z x k)*f x,?_⟩
  intro w x
  rw [mul_apply_eq_comp,jz,diagonal_apply,hf,mul_assoc]

theorem multiplier_one (i : Fin N) (x : Config N) (p : ℝ) :
    ∏ j, multiplier p ((flip i x) j) (x j) = (p:ℂ) := by
  rw [Finset.prod_eq_single i]
  · cases h : x i <;> simp [ChainOperators.flip,h,multiplier]
  · intro j _ hj
    simp [ChainOperators.flip,hj,multiplier]
  · simp

theorem multiplier_two (hij : i ≠ j) (x : Config N) (p : ℝ) :
    ∏ k, multiplier p ((flip j (flip i x)) k) (x k) = ((p^2:ℝ):ℂ) := by
  rw [Complex.ofReal_pow,sq]
  calc
    _ = ∏ k, multiplier p ((flip i x) k) (x k) * multiplier p ((flip j x) k) (x k) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k=j
      · subst k
        simp [ChainOperators.flip,hij.symm,multiplier]
      simp [ChainOperators.flip,hk,multiplier]
    _ = _ := by rw [Finset.prod_mul_distrib,multiplier_one,multiplier_one]

theorem changed_mean (σ : Op N) (g : Config N → Config N) (f : Config N → ℂ)
    (hf : ∀ (v : Space N) (x : Config N), A v x = f x * v (g x))
    (p : ℝ) (hh : ∀ x, ∏ j, multiplier p (g x j) (x j) = (b:ℂ)) :
    mean (dephase p σ) A = b * mean σ A := by
  have he (ρ : Op N) : basisTrace (ρ*A) = ∑ x : Config N, f x * element ρ (g x) x := by
    rw [cyclic,basisTrace]
    simp only [mul_apply_eq_comp,hf,element_apply]
  rw [mean,he,mean,he]
  simp only [dephase_element,hh,mul_left_comm (f _) (b:ℂ),←Finset.mul_sum,Complex.re_ofReal_mul]

theorem FlipRow.mean (h : FlipRow A i) (σ : Op N) (p : ℝ) :
    Mixed.mean (dephase p σ) A = p * Mixed.mean σ A := by
  obtain ⟨f,hf⟩ := h
  exact changed_mean σ (flip i) f hf p (fun x => multiplier_one i x p)

theorem FlipRow.pair (h : FlipRow A i) (h' : FlipRow B j) (hij : i ≠ j) (σ : Op N) (p : ℝ) :
    Mixed.mean (dephase p σ) (A*B) = p^2 * Mixed.mean σ (A*B) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  refine changed_mean σ (fun x => flip j (flip i x)) (fun x => f x * g (flip i x)) ?_ p
    (fun x => multiplier_two hij x p)
  intro w x
  rw [mul_apply_eq_comp,hf,hg,mul_assoc]

end Squeezing.ChargeLimit
