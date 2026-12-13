module

public import Squeezing.LayerHamiltonian
public import Squeezing.MixedPartialTrace
public import Squeezing.MixedSigns
public import Squeezing.MixedNoiseGaussian

@[expose] public section

/-!
# Polarized input and partial trace of the hidden spins

Projecting the polarized input onto a hidden computational-basis
word gives the same measured spin vector in every block. Tracing out
the hidden spins therefore averages the block evolutions with equal
weights. The partial trace is the Gram matrix of the hidden vectors.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange QuarticThermal.Spectator Mixed GuardHilbert
open scoped InnerProductSpace

variable {N M : ℕ}

theorem plus_tensor (N M : ℕ) :
    plusX (N+M) = tensor (plusX N) (plusX M) := by
  apply PiLp.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv N M).surjective z
  change plusX (N+M) (Fin.append x y) = tensor _ _ (Fin.append x y)
  rw [tensor_append]
  simp [plusX,Config,pow_add,Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^N),mul_comm]

theorem slice_plus (y : Config M) :
    slice N y (plusX (N+M)) = plusX M y • plusX N := by
  rw [plus_tensor,slice_tensor]

theorem plus_weight (y : Config M) : plusX M y * star (plusX M y) = (law 0 y:ℂ) := by
  have h := coherent_element y y
  rw [element_projector] at h
  rw [h,law_fair]
  push_cast
  rfl

theorem block_energy (F : Config M → Op N) :
    expval (block F) (plusX (N+M)) =
      average (law 0) (fun y => expval (F y) (plusX N)) := by
  rw [expval,slice_inner,Complex.re_sum,average]
  apply Finset.sum_congr rfl
  intro y _
  rw [slice_block,slice_plus,map_smul,inner_smul_left,inner_smul_right,
    ←mul_assoc,mul_comm _ (plusX M y),show (plusX M y)*(starRingEnd ℂ) (plusX M y) = _ from plus_weight y,Complex.re_ofReal_mul]
  rfl

def register (v : Space (N+M)) (x : Config N) : Space M :=
  WithLp.toLp 2 (fun y => v (Fin.append x y))

def marginal (M : ℕ) (v : Space (N+M)) : Op N := partialTrace (register v)

def reduced (M : ℕ) (H : Op (N+M)) (t : ℝ) : Op N :=
  marginal M (propagator H t (plusX (N+M)))

def mixture (F : Config M → Op N) := ∑ y, (law 0 y:ℂ) • F y

theorem mixture_element (F : Config M → Op N) (x z : Config N) :
    element (mixture F) x z = ∑ y, (law 0 y:ℂ) * element (F y) x z := by
  simp only [element,mixture,sum_apply,smul_apply,inner_sum,inner_smul_right]

theorem mixture_const (M : ℕ) (A : Op N) : mixture (M:=M) (fun _ => A) = A := by
  apply element_ext
  intro x z
  rw [mixture_element,←Finset.sum_mul,←Complex.ofReal_sum,law_total,Complex.ofReal_one,one_mul]

theorem mixture_mean (F : Config M → Op N) (A : Op N) :
    mean (mixture F) A = average (law 0) (fun y => mean (F y) A) := by
  change (MixedNoise.readoutC A (mixture F)).re =
    average (law 0) (fun y => (MixedNoise.readoutC A (F y)).re)
  simp only [mixture,map_sum,map_smul,Complex.re_sum,smul_eq_mul,Complex.re_ofReal_mul,average]

theorem marginal_element (v : Space (N+M)) (x z : Config N) :
    element (marginal M v) x z = ∑ y : Config M, slice N y v x * star (slice N y v z) := by
  rw [marginal,partial_element,PiLp.inner_apply]
  rfl

theorem reduced_block (F : Config M → Op N) (t : ℝ) :
    reduced M (block F) t =
      mixture (fun y => evolve (propagator (F y) t) (projector (plusX N))) := by
  apply element_ext
  intro x z
  rw [reduced,marginal_element,mixture_element]
  apply Finset.sum_congr rfl
  intro y _
  rw [slice_propagator,slice_plus,map_smul,evolve_projector,element_projector,
    PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,star_mul,←plus_weight]
  ring

end Squeezing.Layer
