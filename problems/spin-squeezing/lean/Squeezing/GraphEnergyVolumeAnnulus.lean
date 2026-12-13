module

public import Squeezing.GraphEnergyVolumeScore

@[expose] public section

/-!
# Packing near the ordered phase

For a radius R in units of measurement error, an interval of R
horizontal coordinates allows vertical columns of height √N/R.
Starting each column on the same circle keeps the deviation of
the squared radius at most 4√N, even close to the transition.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

variable {N : ℕ} {u v p x y r t s : ℝ}
variable {m δ : ℝ}


theorem annulus (ht : 0 < t) (hr : 0 ≤ r) :
    ∃ (M L : ℕ) (d : Fin M → ℝ),
      0 < M ∧ 0 < L ∧ t ≤ (M:ℝ)*L ∧
      ∀ i : Fin M, ∀ j : Fin L,
        r ≤ (i.val:ℝ)^2 + (d i + j.val)^2 ∧
        (i.val:ℝ)^2 + (d i + j.val)^2 ≤ r+4*t := by
  let R := Real.sqrt (r+t)
  have hR : 0 < R := by unfold R; positivity
  have hR' : R^2 = r+t := Real.sq_sqrt (by positivity)
  let M := ⌊R⌋₊+1
  let L := ⌊t/R⌋₊+1
  let d := fun i : Fin M => Real.sqrt (R^2-(i.val:ℝ)^2)
  refine ⟨M,L,d,Nat.succ_pos _,Nat.succ_pos _,?_,fun i j => ?_⟩
  · have hm : R ≤ (M:ℝ) := by simpa only [M,Nat.cast_add,Nat.cast_one] using
      (Nat.lt_floor_add_one R).le
    have hl : t/R ≤ (L:ℝ) := by simpa only [L,Nat.cast_add,Nat.cast_one] using
      (Nat.lt_floor_add_one (t/R)).le
    exact (mul_div_cancel₀ t hR.ne').symm.le.trans
      (mul_le_mul hm hl (by positivity) (by positivity))
  have hi : (i.val:ℝ) ≤ R :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le hR.le)
  have hj : (j.val:ℝ) ≤ t/R :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans (Nat.floor_le (by positivity))
  have hd : d i ^2 = R^2-(i.val:ℝ)^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hi 2))
  have h₁ : 0 ≤ d i := Real.sqrt_nonneg _
  have h₂ : d i ≤ R := by nlinarith only [hd,hR,sq_nonneg (i.val:ℝ)]
  have h₃ : (j.val:ℝ) * R ≤ t := (le_div_iff₀ hR).mp hj
  have h₄ : (j.val:ℝ) ≤ R :=
    hj.trans ((div_le_iff₀ hR).mpr (by linarith only [hr,hR']))
  have h₅ := Nat.cast_nonneg (α:=ℝ) j.val
  constructor
  · nlinarith only [hd,hR',ht,mul_nonneg h₁ h₅,sq_nonneg (j.val:ℝ)]
  nlinarith only [hd,hR',h₃,mul_le_mul_of_nonneg_left h₂ h₅,
    mul_le_mul_of_nonneg_left h₄ h₅]

theorem ring_trials (hn : 0 < N) (r : ℝ) :
    ∃ (M L : ℕ) (d : Fin M → ℝ),
      0 < M ∧ 0 < L ∧ Real.sqrt N ≤ (M:ℝ)*L ∧
      ∀ i : Fin M, ∀ j : Fin L, ∃ p a b : ℝ,
        r ≤ p ∧ p^2-r^2 ≤ 4*Gaussian.step N ∧ a^2+b^2=1 ∧
        Real.sqrt N*(a*p)=i.val ∧ Real.sqrt N*(b*p)=d i+j.val := by
  obtain ⟨M,L,d,hM,hL,ht,hd⟩ := annulus (r:=(N:ℝ)*r^2)
    (by positivity : 0 < Real.sqrt N) (by positivity)
  refine ⟨M,L,d,hM,hL,ht,fun i j => ?_⟩
  obtain ⟨p,a,b,hp,he,hu,hx,hy⟩ :=
    polar (i.val/Real.sqrt N) ((d i+j.val)/Real.sqrt N)
  have hs : N*p^2 = (i.val:ℝ)^2 + (d i+j.val)^2 := by
    rw [he,div_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_add,
      mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),mul_div_cancel₀ _ (by positivity)]
  have hN : (0:ℝ) < N := by positivity
  have hq : (N:ℝ)*Gaussian.step N = Real.sqrt N := by
    rw [Gaussian.step,←div_eq_mul_inv,div_eq_iff (by positivity),←sq,
      Real.sq_sqrt hN.le]
  refine ⟨p,a,b,?_,?_,hu,?_,?_⟩
  · have hh := le_of_mul_le_mul_left ((hd i j).1.trans_eq hs.symm) hN
    nlinarith only [hh,hp]
  · apply le_of_mul_le_mul_left _ hN
    linarith only [hs,hq,(hd i j).2]
  · rw [hx,mul_div_cancel₀ _ (by positivity)]
  rw [hy,mul_div_cancel₀ _ (by positivity)]

end Squeezing.GraphEnergy.Volume
