module

public import Squeezing.HomogeneousLocus
public import Squeezing.GraphSpinResolution
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# Separating the spin and charge parts of a collective energy
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open GraphSpin HybridCasimir GuardHilbert

variable {ι : Type*} [Fintype ι] {N : ℕ} {J Jz : ℝ}

/-- A pure charge Hamiltonian or an irrational ratio of axial to planar exchange. -/
def Separates (J Jz : ℝ) : Prop := (J = 0 ∧ Jz ≠ 0) ∨ Irrational (Jz/J)

theorem Separates.cancel (hs : Separates J Jz) {a b : ℤ}
    (h : (J-Jz)*(a:ℝ) - J*(b:ℝ) = 0) : a = 0 := by
  rcases hs with ⟨rfl,hz⟩ | hi
  · exact_mod_cast (mul_eq_zero.mp (show Jz*(a:ℝ) = 0 by linarith)).resolve_left hz
  have hj : J ≠ 0 := by
    intro h0
    exact hi.ne_rational 0 1 (by simp [h0])
  by_contra ha
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  apply hi.ne_rational (a-b) a
  rw [Int.cast_sub,div_eq_div_iff hj ha']
  linarith

def Quarter (f : ι → ℝ) : Prop := ∀ i, ∃ a : ℤ, 4*f i = (a:ℝ)

theorem Quarter.linear {f : ι → ℝ} (h : Quarter f) (n : ι → ℤ) :
    ∃ a : ℤ, 4*dot n f = (a:ℝ) := by
  choose a ha using h
  refine ⟨∑ i, n i * a i, ?_⟩
  simp only [dot,Finset.mul_sum,Int.cast_sum,Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [←ha]
  ring

theorem quarter_charge {H : Op N} {b : OrthonormalBasis ι ℂ (Space N)} {E q : ι → ℝ}
    (h : Joint H b E q) : Quarter (fun i => q i^2) := by
  intro i
  obtain ⟨x,hx⟩ := FieldGround.actual_charge (h.charge i) (b.norm_eq_one i)
  obtain ⟨k,hk⟩ := FieldGround.charge_difference (fun _ => true) x
  have ht : SpinBath.bathCharge (n:=N) (fun _ => true) = (N:ℝ) := by
    simp [SpinBath.bathCharge]
  rw [ht,hx] at hk
  refine ⟨((N:ℤ) - 2*k)^2, ?_⟩
  dsimp only
  rw [show q i = N/2-(k:ℝ) by linarith]
  push_cast
  ring

theorem quarter_spin {K : Op N} (s : QuarticThermal.Levels (casimir N) K) :
    Quarter s.E := by
  intro i
  obtain ⟨l,_,hl⟩ := sector_label s i
  refine ⟨((N:ℤ)-2*l)*((N:ℤ)-2*l+2), ?_⟩
  rw [hl,GraphSpin.value,GraphSpin.spin]
  push_cast
  ring

theorem Separates.spans (hs : Separates J Jz) {C q : ι → ℝ}
    (hc : Quarter C) (hq : Quarter (fun i => q i^2)) (N : ℕ) (c : ℝ) :
    RelativeSpans (fun i => ((J-Jz)*q i^2-J*C i)/2+c) (centeredSquare N q) := by
  intro n hn he
  have zero (r : ℝ) : (∑ i, (n i:ℝ))*r = 0 := by
    rw [←Int.cast_sum,hn,Int.cast_zero,zero_mul]
  let f := fun i => q i^2
  obtain ⟨a,ha⟩ := hq.linear n
  obtain ⟨b,hb⟩ := hc.linear n
  have h : (J-Jz)*dot n f-J*dot n C = 0 := by
    rw [←show (2:ℝ)*(0:ℝ) = 0 by ring,←he]
    conv_rhs => rw [←sub_zero (dot n _),←zero c]
    unfold dot f
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,
      ←Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ha' : a = 0 := hs.cancel (b:=b) (by rw [←ha,←hb]; dsimp only [f] at h; linarith)
  have hf : dot n f = 0 := by
    rw [ha',Int.cast_zero] at ha
    change 4*dot n f = 0 at ha
    linarith
  rw [show dot n (centeredSquare N q) = dot n f - (∑ i, (n i:ℝ))*((N:ℝ)/4) by
    simp [dot,centeredSquare,f,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]]
  rw [hf,zero,sub_zero]

end Squeezing.Homogeneous
