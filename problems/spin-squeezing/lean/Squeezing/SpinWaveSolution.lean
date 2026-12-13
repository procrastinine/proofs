module

public import Squeezing.SpinWaveModes

@[expose] public section

/-!
# Exact uniform reading of a wave, including zero frequencies
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology
open WaveLocalization WaveLocalization.Pair
open scoped InnerProductSpace
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {C L : Operator ι} {K γ m q t : ℝ}

namespace Modes

variable (D : Modes ι' C L K)

def first (v : Vectors ι') (t : ℝ) := D.T (mulBy (fun i => cos (t*D.ω i)) v)

def second (v : Vectors ι') (t : ℝ) := D.S (mulBy (fun i => t*sinc (t*D.ω i)) v)

@[simp] theorem first_zero (v : Vectors ι') : D.first v 0 = D.T v := by
  unfold first
  congr 1
  apply PiLp.ext
  intro i
  simp

@[simp] theorem second_zero (v : Vectors ι') : D.second v 0 = 0 := by
  unfold second
  rw [ContinuousLinearEquiv.map_eq_zero_iff]
  apply PiLp.ext
  intro i
  simp

theorem first_deriv (v : Vectors ι') (s : ℝ) :
    HasDerivAt (D.first v) (-(L (D.second v s))) s := by
  have hh := hasDerivAt_mulBy (f:=fun t i => cos (t * D.ω i))
    (fun i => hasDerivAt_cosine (D.ω i) s) v
  rw [second,D.planar,←map_neg]
  convert D.T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hh using 1
  · rfl
  change D.T _ = D.T _
  congr 1
  apply PiLp.ext
  intro i
  simp [mul_assoc]

theorem second_deriv (v : Vectors ι') (s : ℝ) :
    HasDerivAt (D.second v) (C (D.first v s)) s := by
  have hh := hasDerivAt_mulBy (f:=fun t i => t*sinc (t * D.ω i))
    (fun i => hasDerivAt_sine (D.ω i) s) v
  rw [first,D.axial]
  exact D.S.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hh

include D in
theorem combine (u v a b : Vectors ι) :
    ⟪a,C v⟫_ℝ + ⟪L b,u⟫_ℝ + (⟪b,-L u⟫_ℝ + ⟪-C a,v⟫_ℝ) = 0 := by
  rw [inner_neg_right,inner_neg_left,D.selfC,D.selfL]
  ring

/-- Pair a solution of the wave equation at time t-s with its
dual at time s. The real inner product is independent of s. -/
theorem solve (v : Vectors ι') (u : Vectors (ι ⊕ ι)) (t : ℝ) :
    ⟪join (D.first v t) (D.second v t),u⟫_ℝ =
    ⟪join (D.T v) 0,wave (generator C L) t u⟫_ℝ := by
  let G (s : ℝ) := wave (generator C L) s u
  let f (s : ℝ) := ⟪D.first v (t-s),y (G s)⟫_ℝ + ⟪D.second v (t-s),z (G s)⟫_ℝ
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hh : HasDerivAt (fun r => t-r) (-1) s := by
      exact (hasDerivAt_id' s).const_sub t
    have h1 := HasDerivAt.inner ℝ ((D.first_deriv v (t-s)).scomp s hh)
      (y_derivative C L u s)
    have h2 := HasDerivAt.inner ℝ ((D.second_deriv v (t-s)).scomp s hh)
      (z_derivative C L u s)
    have h := h1.add h2
    simp only [neg_one_smul,neg_neg,Function.comp_apply,D.combine] at h
    exact h
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 t
  rw [inner_split,inner_split (join (D.T v) 0)]
  simpa only [f,G,sub_zero,sub_self,wave_zero,one_apply_eq_self,
    first_zero,second_zero,y_join,z_join] using hc

theorem coefficients (e : Vectors ι) (t : ℝ) :
    ContinuousLinearMap.adjoint (wave (generator C L) t) (join e 0) =
      join (D.first (D.a e) t) (D.second (D.a e) t) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,D.solve,T_a]

end Modes
end Squeezing.SpinWave
