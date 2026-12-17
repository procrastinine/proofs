import Kpz.YangianCorrected.Jets
import Kpz.YangianCorrected.Fusion
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Taylor coefficients of shifted arguments

The spectral shift enters each doublet through a scalar geometric
series. This lets us express the relevant unitarity and cut identities
entirely in terms of formal power series, before taking any limit.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Asymptotics Topology Filter Finset
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B]

namespace Jet
open PowerSeries
variable {m : ℕ}

theorem jet_partial (P : PowerSeries A) : Jet m (jetSum m P) P := by
  refine ⟨(jetSum_continuous ..).continuousAt,?_⟩
  simp only [sub_self]
  exact isLittleO_zero _ _

theorem variable_jet (m : ℕ) : Jet m (fun z : ℂ => z) PowerSeries.X := by
  refine ⟨continuousAt_id,?_⟩
  cases m with
  | zero =>
    simp only [jetSum,Doublet.trunc,Nat.zero_add,sum_range_one,PowerSeries.coeff_X,zero_ne_one,
      ↓reduceIte,smul_zero,sub_zero,pow_zero]
    exact (isLittleO_one_iff ℝ).mpr tendsto_id
  | succ m =>
    have he (z : ℂ) : jetSum (m+1) (PowerSeries.X : PowerSeries ℂ) z = z := by
      rw [← ev_jetSum,trunc_X]
      change Polynomial.eval₂ (RingHom.id ℂ) (algebraMap ℂ ℂ z) Polynomial.X = z
      rw [Polynomial.eval₂_X]
      rfl
    simp only [he,sub_self]
    exact isLittleO_zero _ _

theorem scalar_inverse {f : ℂ → ℂ} {P : PowerSeries ℂ} (h : Jet m f P)
    (hf : f 0 ≠ 0) (hp : constantCoeff P ≠ 0) : Jet m (fun z => (f z)⁻¹) P⁻¹ := by
  have hc := h.1.inv₀ hf
  refine ⟨hc,?_⟩
  have h₁ := h.mul (jet_partial P⁻¹)
  rw [PowerSeries.mul_inv_cancel _ hp] at h₁
  have h₂ := (isBigO_const_of_tendsto hc.tendsto (one_ne_zero : (1:ℝ) ≠ 0)).mul_isLittleO
    ((Jet.one (A:=ℂ) (m:=m)).cancel h₁)
  simp only [one_mul] at h₂
  refine h₂.congr' ?_ EventuallyEq.rfl
  filter_upwards [h.1.eventually_ne hf] with z hz
  simp [mul_sub,hz]

def argument (s : ℕ) (c : ℂ) : PowerSeries ℂ :=
  X * (C ((s:ℂ) * Complex.I) - C c * X)⁻¹

theorem shifted {s : ℕ} (hs : 0 < s) (c : ℂ) (m : ℕ) :
    Jet m (Doublet.shifted s c) (argument s c) := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hu := (const (m:=m) ((s:ℂ)*Complex.I)).sub ((const c).mul (variable_jet m))
  have hi := hu.scalar_inverse (by simp [hs']) (by simp [hs'])
  unfold Doublet.shifted
  simpa only [argument,div_eq_mul_inv] using (variable_jet m).mul hi

def times (P : PowerSeries ℂ) (x : A) : PowerSeries A :=
  PowerSeries.mk fun n => coeff n P • x

theorem times_const {f : ℂ → ℂ} {P : PowerSeries ℂ} (h : Jet m f P) (x : A) :
    Jet m (fun z => f z • x) (times P x) :=
  h.map ((ContinuousLinearMap.id ℂ ℂ).smulRight x)

theorem sum {ι : Type*} {f : ι → ℂ → A} {P : ι → PowerSeries A} (s : Finset ι)
    (h : ∀ i ∈ s, Jet m (f i) (P i)) :
    Jet m (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Jet.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem product {ι : Type*} {f : ι → ℂ → A} {P : ι → PowerSeries A} (l : List ι)
    (h : ∀ i, Jet m (f i) (P i)) :
    Jet m (fun z => (l.map fun i => f i z).prod) (l.map P).prod := by
  induction l with
  | nil => exact Jet.one
  | cons i l ih => exact (h i).mul ih

end Jet
end Kpz.Yangian.Corrected
