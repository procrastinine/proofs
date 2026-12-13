module

public import Squeezing.ProductEnergyCollectiveTrace

@[expose] public section

/-!
# Concentration in the selected ensemble

Multiplying the field weights by the exponential of half the centered
spin square leaves a strictly positive field. Each charge ladder then
has a geometric summation bound. At its top the square completion
interpolates halfway toward a mesh field. This interpolation supplies
a Gaussian decay even when the pressure maximum has zero curvature.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Collective

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed Ward
open Velocity GibbsSymmetry GraphCost TowerIdentity
open QuarticThermal.Distance (partition boltzmann partition_pos)

variable {N : ℕ} {K : Op N} {β J u m A : ℝ}

structure Peak (K : Op N) (β J m A : ℝ) : Prop where
  scale : 0 < β*J/2
  radius : 0 < m
  cap : m ≤ 1
  bound : ∀ x ∈ Set.Icc (0:ℝ) 1, pressure K β J x ≤ pressure K β J m + A

theorem Gap.peak {c : ℝ} (h : Gap K β J m A c) : Peak K β J m A :=
  ⟨h.scale,h.radius,h.cap,fun _ hx => h.maximal hx⟩

variable (s : Spectrum K)

def radial (m : ℝ) (i : Fin (2^N)) :=
  s.E i - 2*N*m*s.m i + (N*m)^2

theorem radial_nonneg (m : ℝ) (i : Fin (2^N)) :
    0 ≤ s.E i - s.m i^2 ∧ 0 ≤ radial s m i := by
  have h := spin_identity s i
  have hr := s.d.row_nonneg i
  have hc := s.d.col_nonneg i
  refine ⟨by linarith only [h,hr,hc],?_⟩
  unfold radial
  linarith only [h,hr,hc,sq_nonneg (s.m i-N*m)]

def midpointCost (u m : ℝ) :=
  Real.exp (3*(u/2)/2) * (8*(1+4/(u/4))) / (1-Real.exp (-(u*m)))

theorem midpoint_pos (hu : 0 < u) (hm : 0 < m) : 0 < 1-Real.exp (-(u*m)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hu hm)))

theorem midpointCost_pos (hu : 0 < u) (hm : 0 < m) : 0 < midpointCost u m :=
  div_pos (by positivity) (midpoint_pos hu hm)

def endpoint (β J m : ℝ) (i : Fin (2^N)) :=
  bare s β i * Real.exp (-(β*J/2/2*N*m^2) + β*J/2*m*s.m i) *
    envelope N (β*J/2/2) (s.m i)

theorem midpoint_sum (β J x m : ℝ) :
    (∑ i, bare s β i * Real.exp (-(β*J/2/2*N*m^2) + β*J/2*m*s.m i) *
      Real.exp (-(β*J/2/2*N*x^2) + 2*(β*J/2/2*x)*s.m i)) =
      Real.exp (pressure K β J ((m+x)/2)) * Real.exp (-(β*J/2/4*N*(x-m)^2)) := by
  rw [←field_sum s,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc (bare s β i),mul_assoc (bare s β i),←Real.exp_add,←Real.exp_add]
  congr 2
  ring

theorem endpoint_sum (β J m : ℝ) :
    ∑ i, endpoint s β J m i = Real.exp (3*(β*J/2/2)/2) *
      ∑ j : Fin (steps N), Real.exp (pressure K β J ((m+mesh N j)/2)) *
        Real.exp (-(β*J/2/4*N*(mesh N j-m)^2)) := by
  unfold endpoint envelope
  simp_rw [mul_left_comm (bare s β _ * Real.exp _) (Real.exp _),←Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => midpoint_sum s β J _ m

theorem endpoint_bound (hN : 0 < N) (h : Peak K β J m A) :
    ∑ i, endpoint s β J m i ≤
      Real.exp (3*(β*J/2/2)/2) * (Real.exp (pressure K β J m+A) *
        (8*(1+4/(β*J/2/4)))) := by
  rw [endpoint_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mesh_gaussian hN m (div_pos h.scale (by norm_num : (0:ℝ) < 4))) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (h.bound _ ?_)) (Real.exp_pos _).le
  obtain ⟨hl,hr⟩ := mesh_bounds N j
  exact ⟨by linarith only [hl,h.radius],by linarith only [hr,h.cap]⟩

def prob (β J m : ℝ) := QuarticThermal.Distance.law (fieldE s J m) β

theorem radial_identity (hN : 0 < N) (β J m : ℝ) (i : Fin (2^N)) :
    Real.exp (pressure K β J m) * (prob s β J m i *
      Real.exp ((β*J/2)*radial s m i/N/2)) =
    (bare s β i * Real.exp (β*J/2/2*s.E i/N) * Real.exp (-(β*J/2/2*N*m^2))) *
      Real.exp (β*J/2*m*s.m i) := by
  rw [pressure,logZ_eq (axial_level s J m),Real.exp_sub,Real.exp_log (partition_pos _ _),
    prob,QuarticThermal.Distance.law,field_weight]
  have he : -(β*J/2*N*m^2) + (2*(β*J/2*m)*s.m i+(β*J/2)*radial s m i/N/2) =
      β*J/2/2*s.E i/N + -(β*J/2/2*N*m^2) + β*J/2*m*s.m i := by
    rw [radial]
    field_simp
    ring
  have hh := congrArg Real.exp he
  simp only [Real.exp_add,Real.exp_neg] at hh
  have hp := partition_pos (fieldE s J m) β
  rw [Real.exp_neg]
  field_simp at hh ⊢
  linarith only [congrArg (fun x => x*bare s β i) hh]

theorem radial_exp (hN : 0 < N) (h : Peak K β J m A) :
    ∑ i, prob s β J m i * Real.exp ((β*J/2)*radial s m i/N/2) ≤
      Real.exp A * midpointCost (β*J/2) m := by
  let u := β*J/2
  let w := fun i => bare s β i * Real.exp (u/2*s.E i/N) * Real.exp (-(u/2*N*m^2))
  have hh := geometric s (u:=u*m) w (endpoint s β J m)
    (fun _ => by unfold w bare; positivity)
    (fun _ => by unfold endpoint envelope bare; positivity)
    (fun i j hij => by unfold w bare; rw [fixed s i j hij,s.d.conserved i j hij])
    (fun i hi => by
      obtain ⟨hl,he⟩ := highest s i hi
      have hf := envelope_bound hN (half_pos h.scale) hl ((le_abs_self _).trans (s.charge_cap i))
      unfold w endpoint u
      rw [he,Real.exp_add]
      exact le_trans (le_of_eq (by ring : _ =
        bare s β i * (Real.exp (-(β*J/2/2*N*m^2)) * Real.exp (β*J/2*m*s.m i)) *
        Real.exp (β*J/2/2*(s.m i*(s.m i+1))/N))) (mul_le_mul_of_nonneg_left hf
          (by unfold bare; positivity)))
  have hsum := hh.trans (endpoint_bound s hN h)
  unfold w u at hsum
  simp_rw [←radial_identity s hN β J m] at hsum
  rw [←Finset.mul_sum,Real.exp_add] at hsum
  rw [midpointCost,←mul_div_assoc,le_div_iff₀ (midpoint_pos h.scale h.radius)]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (pressure K β J m))
  linarith only [hsum]

end Squeezing.ProductEnergy.Collective
