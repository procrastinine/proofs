module

public import Squeezing.ProductEnergyLadder
public import Squeezing.ProductEnergyPressure
public import Squeezing.ProductEnergyGibbs
public import Squeezing.GraphCostPure

@[expose] public section

/-!
# Partition function of a collective magnet with easy-plane anisotropy

The top of each charge ladder has spin equal to its charge. A mesh
of fields spaced by the inverse square root of the volume therefore
dominates its Casimir weight up to a constant. The partition function
in each field is an exact binomial generating function, and a quadratic
pressure gap bounds their sum uniformly after normalization.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators HybridCasimir HybridGibbs GuardHilbert Layer.Thermal
open QuarticThermal.Distance

variable {N : ℕ} {K : Op N} {u v m β J a c : ℝ}

def exchange (N : ℕ) (J : ℝ) := ((-J/(2*N):ℝ):ℂ) • casimir N

def reference (N : ℕ) (J a : ℝ) := exchange N J + GraphCost.ideal N a

theorem rotational (N : ℕ) (J : ℝ) : Rotational (exchange N J) :=
  (Rotational.total_spin N).scalar _

theorem reference_symmetric (N : ℕ) (J a : ℝ) :
    (reference N J a).toLinearMap.IsSymmetric :=
  (rotational N J).symmetric.add (GraphCost.ideal_symmetric N a)

theorem field_trace (s : QuarticThermal.Levels (casimir N) K) (t : ℝ) :
    (∑ i, Real.exp (2*t*s.m i)) = Real.exp (N*Real.log (2*Real.cosh t)) := by
  have hu : 0 < 2*Real.cosh t := mul_pos (by norm_num) (Real.cosh_pos t)
  have he (i : Fin (2^N)) : Real.exp (2*t*s.m i) =
      Real.exp (2*t*(s.m i-(N:ℝ)/2)) * Real.exp ((N:ℝ)*t) := by
    rw [←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [←Finset.sum_mul,s.binomial,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hu,←mul_pow]
  congr 1
  rw [add_mul,one_mul,←Real.exp_add,Real.cosh_eq,show -(2*t)+t = -t by ring]
  ring

def envelope (N : ℕ) (u t : ℝ) := Real.exp (3*u/2) *
  ∑ i : Fin (steps N), Real.exp (-(u*N*(mesh N i)^2) + 2*(u*mesh N i)*t)

theorem envelope_trace (s : QuarticThermal.Levels (casimir N) K) (u : ℝ) :
    ∑ i, envelope N u (s.m i) =
      Real.exp (3*u/2) * ∑ j : Fin (steps N), Real.exp (N*pressure u (mesh N j)) := by
  unfold envelope
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Real.exp_add]
  rw [←Finset.mul_sum,field_trace,←Real.exp_add,pressure]
  congr 1
  ring

theorem envelope_bound (hN : 0 < N) (hu : 0 < u) {t : ℝ} (ht : 0 ≤ t)
    (hp : t ≤ N/2) : Real.exp (u*(t*(t+1))/N) ≤ envelope N u t := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨i,hl,hr⟩ := mesh_close N (div_nonneg ht hn.le)
    ((div_lt_one hn).mpr (show t < N by linarith only [hp,hn]))
  have hs := steps_pos N
  have hm : N*(t/N-mesh N i)^2 ≤ 1 := by
    apply le_trans (mul_le_mul (steps_lower N).le
      (pow_le_pow_left₀ (sub_nonneg.mpr hl) hr 2) (sq_nonneg _) (sq_nonneg _))
    field_simp
    exact le_rfl
  unfold envelope
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j : Fin (steps N) =>
      Real.exp (-(u*N*(mesh N j)^2) + 2*(u*mesh N j)*t))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)) (Real.exp_pos _).le)
  rw [←Real.exp_add,Real.exp_le_exp]
  have ht' : t/(N:ℝ) ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith only [hp])
  have h := mul_le_mul_of_nonneg_left (add_le_add hm ht') hu.le
  field_simp at h ⊢
  linarith only [h]

def total (s : QuarticThermal.Levels (casimir N) K) (u v : ℝ) :=
  ∑ i, Real.exp (u*s.E i/N) * Real.exp (-(v*(s.m i)^2/N))

theorem total_pos (s : QuarticThermal.Levels (casimir N) K) (u v : ℝ) :
    0 < total s u v := by unfold total; positivity

theorem total_log (s : QuarticThermal.Levels (casimir N) K) (J a β : ℝ) :
    logZ (reference N J a) β = Real.log (total s (β*J/2) (β*a/2)) := by
  let E := fun i : Fin (2^N) => -J/(2*N)*s.E i + a/(2*N)*(s.m i)^2
  have he (i : Fin (2^N)) : reference N J a (s.B i) = (E i:ℂ) • s.B i := by
    rw [reference,exchange,GraphCost.ideal,add_apply,smul_apply,smul_apply,
      sq,mul_apply_eq_comp,s.hm,map_smul,s.hm,s.hE]
    unfold E
    push_cast
    simp only [smul_smul,←add_smul]
    congr 1
    ring
  rw [logZ_eq he,partition,total]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [boltzmann,←Real.exp_add]
  congr 1
  unfold E
  ring

theorem total_bound (s : QuarticThermal.Levels (casimir N) K) (hN : 0 < N)
    (hu : 0 < u) (hv : 0 < v) :
    total s u v ≤ axialBound N v * ∑ i, envelope N u (s.m i) := by
  refine gaussian_ladder s.d hN hv (fun i => Real.exp (u*s.E i/N))
    (fun i => envelope N u (s.m i)) (fun _ => (Real.exp_pos _).le)
    (fun _ => by unfold envelope; positivity) ?_ ?_
  · intro i j h
    rw [s.d.conserved i j h]
  intro i hi
  have ht := (level_expval _ _ _ (s.B.norm_eq_one i) (s.hE i)).symm.trans (s.casimir i)
  have hh : s.E i = s.m i*(s.m i+1) := by nlinarith only [ht,hi]
  rw [hh]
  exact envelope_bound hN hu (by linarith only [hi,s.d.col_nonneg i])
    ((le_abs_self _).trans (s.charge_cap i))

def upperFactor (u v c : ℝ) := 8*(1+1/v) * Real.exp (3*u/2) * (8*(1+4/c))

theorem total_upper (s : QuarticThermal.Levels (casimir N) K) (hN : 0 < N)
    (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hd : Drop u m c) :
    total s u v ≤ Real.exp (N*pressure u m)*(steps N:ℝ) * upperFactor u v c := by
  apply (total_bound s hN hu hv).trans
  rw [envelope_trace,axialBound,upperFactor]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mesh_pressure hN hc hd) (Real.exp_pos _).le)
    (by positivity))
  exact le_of_eq (by ring)

theorem reference_upper (hN : 0 < N) (hu : 0 < β*J/2) (hv : 0 < β*a/2)
    (hc : 0 < c) (hd : Drop (β*J/2) m c) :
    logZ (reference N J a) β ≤ N*pressure (β*J/2) m + Real.log (steps N) +
      Real.log (upperFactor (β*J/2) (β*a/2) c) := by
  obtain ⟨s⟩ := QuarticThermal.levels (Rotational.total_spin N)
    (Rotational.total_spin N) (Commute.refl _)
  have hs := steps_pos N
  rw [total_log s,←Real.log_exp (N*pressure _ _),←Real.log_mul (by positivity)
    (by positivity),←Real.log_mul (by positivity) (by unfold upperFactor; positivity)]
  exact Real.log_le_log (total_pos _ _ _) (total_upper s hN hu hv hc hd)

end Squeezing.ProductEnergy
