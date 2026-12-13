module

public import Squeezing.ProductEnergyQuench

@[expose] public section

/-!
# A field-pressure criterion with arbitrary rotational interactions

Let K commute with the three spin components. Add a uniform exchange
and an easy-plane term to form the reference magnet, and select the
preparation by applying a field along x to K alone. We shall compare
these two states using the ordinary partition function of K in a field.
Rotation invariance lets us evaluate this partition function on the
charge ladders. The field can be applied before any spectral reduction.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Collective

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed Ward
open Velocity GibbsSymmetry GraphCost TowerIdentity QuarticThermal.Distance

variable {N : ℕ} {K : Op N} {β J a m c A : ℝ}

def axial (K : Op N) (J x : ℝ) := K - ((J*x:ℝ):ℂ) • jz N
def selected (K : Op N) (J x : ℝ) := K - ((J*x:ℝ):ℂ) • jx N
def magnet (K : Op N) (J a : ℝ) := K + reference N J a
def initial (K : Op N) (β J m : ℝ) := Pointer.base (selected K J m) β

def pressure (K : Op N) (β J x : ℝ) :=
  logZ (axial K J x) β - (β*J/2)*N*x^2

/-- A size-independent quadratic gap is needed only outside a window
of order the inverse square root of the volume. A fixed additive slack
in the total logarithm is harmless. -/
structure Gap (K : Op N) (β J m A c : ℝ) : Prop where
  scale : 0 < β*J/2
  radius : 0 < m
  cap : m ≤ 1
  curvature : 0 < c
  bound : ∀ x ∈ Set.Icc (0:ℝ) 1,
    pressure K β J x ≤ pressure K β J m + A - c*N*(x-m)^2

theorem Gap.maximal (h : Gap K β J m A c) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    pressure K β J x ≤ pressure K β J m + A :=
  (h.bound x hx).trans (sub_le_self _ (mul_nonneg
    (mul_nonneg h.curvature.le (Nat.cast_nonneg _)) (sq_nonneg _)))

theorem selected_symmetric (hk : Rotational K) (J x : ℝ) :
    (selected K J x).toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  have he : star K = K :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hk.symmetric
  have hx : star (jx N) = jx N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jx_symmetric
  change star (selected K J x) = _
  rw [selected,star_sub K (((J*x:ℝ):ℂ) • jx N),star_smul,he,hx,
    Complex.star_def,Complex.conj_ofReal]

theorem magnet_symmetric (hk : Rotational K) (J a : ℝ) :
    (magnet K J a).toLinearMap.IsSymmetric :=
  hk.symmetric.add (reference_symmetric N J a)

theorem magnet_charge (hk : Rotational K) (J a : ℝ) :
    Commute (magnet K J a) (jz N) :=
  hk.z.add_left ((rotational N J).z.add_left (ideal_charge N a))

abbrev Spectrum (K : Op N) := QuarticThermal.Levels (casimir N) K

def levels (hk : Rotational K) : Spectrum K := Classical.choice
  (QuarticThermal.levels (Rotational.total_spin N) hk
    (((hk.x.pow_right 2).add_right (hk.y.pow_right 2)).add_right (hk.z.pow_right 2)).symm)

variable (s : Spectrum K)

def fieldE (J x : ℝ) (i : Fin (2^N)) := s.b i - J*x*s.m i
def magnetE (J a : ℝ) (i : Fin (2^N)) :=
  s.b i + (-J/(2*N)*s.E i + a/(2*N)*(s.m i)^2)
def bare (β : ℝ) (i : Fin (2^N)) := Real.exp (-β*s.b i)
def tilted (β J : ℝ) (i : Fin (2^N)) :=
  bare s β i * Real.exp ((β*J/2)*s.E i/N)

theorem axial_level (J x : ℝ) (i : Fin (2^N)) :
    axial K J x (s.B i) = (fieldE s J x i:ℂ) • s.B i := by
  rw [axial,sub_apply,smul_apply,s.hm,s.hb,smul_smul,←sub_smul,fieldE,
    Complex.ofReal_sub,Complex.ofReal_mul (J*x)]

theorem magnet_level (J a : ℝ) (i : Fin (2^N)) :
    magnet K J a (s.B i) = (magnetE s J a i:ℂ) • s.B i := by
  rw [magnet,reference,exchange,ideal,add_apply,add_apply,smul_apply,smul_apply,
    power_eigen (s.hm i),s.hE,s.hb,smul_smul,smul_smul,←add_smul,←add_smul,magnetE]
  push_cast
  rfl

theorem fixed (i j : Fin (2^N)) (h : s.d.normalize.p i j ≠ 0) : s.b j = s.b i :=
  s.fixed i j (fun he => h (by change s.d.a i j / s.r i = 0; rw [he,zero_div]))

theorem fixed_weight (β J : ℝ) (i j : Fin (2^N)) (h : s.d.normalize.p i j ≠ 0) :
    tilted s β J i = tilted s β J j := by
  rw [tilted,tilted,bare,bare,fixed s i j h,s.d.conserved i j h]

theorem spin_identity (i : Fin (2^N)) : s.E i = s.r i+s.m i+s.m i^2 :=
  (level_expval _ _ _ (s.B.norm_eq_one i) (s.hE i)).symm.trans (s.casimir i)

theorem highest (i : Fin (2^N)) (hi : s.r i = 0) :
    0 ≤ s.m i ∧ s.E i = s.m i*(s.m i+1) :=
  ⟨by linarith only [s.d.col_nonneg i,hi],
    by linarith only [spin_identity s i,hi]⟩

theorem field_weight (β J x : ℝ) (i : Fin (2^N)) :
    boltzmann (fieldE s J x) β i =
      bare s β i * Real.exp (2*(β*J/2*x)*s.m i) := by
  rw [boltzmann,fieldE,bare,←Real.exp_add]
  congr 1
  ring

theorem field_sum (β J x : ℝ) :
    ∑ i, bare s β i * Real.exp (-(β*J/2*N*x^2) + 2*(β*J/2*x)*s.m i) =
      Real.exp (pressure K β J x) := by
  rw [pressure,logZ_eq (axial_level s J x),sub_eq_add_neg,Real.exp_add,
    Real.exp_log (partition_pos _ _),partition,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [field_weight,Real.exp_add]
  ring

theorem magnet_weight (β J a : ℝ) (i : Fin (2^N)) :
    boltzmann (magnetE s J a) β i =
      tilted s β J i * Real.exp (-(β*a/2*(s.m i)^2/N)) := by
  rw [boltzmann,magnetE,tilted,bare,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem magnet_sum (β J a : ℝ) :
    ∑ i, tilted s β J i * Real.exp (-(β*a/2*(s.m i)^2/N)) =
      Real.exp (logZ (magnet K J a) β) := by
  rw [logZ_eq (magnet_level s J a),Real.exp_log (partition_pos _ _),partition]
  exact Finset.sum_congr rfl fun i _ => (magnet_weight s β J a i).symm

theorem geometric {u : ℝ} (w g : Fin (2^N) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 ≤ g i)
    (he : ∀ i j, s.d.normalize.p i j ≠ 0 → w i = w j)
    (ht : ∀ i, s.r i = 0 → w i*Real.exp (u*s.m i) ≤ g i) :
    (1-Real.exp (-u)) * (∑ i, w i*Real.exp (u*s.m i)) ≤ ∑ i, g i := by
  have hf (t : ℝ) : (1-Real.exp (-u))*Real.exp (u*t) =
      Real.exp (u*t)-Real.exp (u*(t-1)) := by
    rw [sub_mul,one_mul,←Real.exp_add,show -u+u*t=u*(t-1) by ring]
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (1-Real.exp (-u)) (w _),hf,mul_sub (w _)]
  refine sum_along s.d (fun i => w i*Real.exp (u*(s.m i-1)))
    (fun i => w i*Real.exp (u*s.m i)) g
    (fun i => mul_nonneg (hw i) (Real.exp_pos _).le)
    (fun i => mul_nonneg (hw i) (Real.exp_pos _).le) hg ?_ ht
  intro i j h
  rw [he i j h,s.d.normalize.step i j h,add_sub_cancel_right]

end Squeezing.ProductEnergy.Collective
