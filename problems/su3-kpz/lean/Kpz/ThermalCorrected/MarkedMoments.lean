import Kpz.ThermalCorrected.MarkedCells

/-!
# The distribution of a marked bond

Before multiplying by the intensity, the total mass of the core is
one mean cell length. Thus multiplying by the intensity implements
the stationary law with a uniformly chosen position in a size-biased
cell. Added cells use the same factor per join as unmarked collections.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

variable {L : Law}


lemma spot_sum {p : Cell m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : HasSum (fun i => p i * (Cell.size i:ℝ)) r) :
    HasSum (fun j : Spot m => p j.1) r := by
  have he (i : Cell m) : HasSum (fun _ : Fin (Cell.size i) => p i)
      (p i * (Cell.size i:ℝ)) := by
    simpa [mul_comm] using hasSum_fintype (fun _ : Fin (Cell.size i) => p i)
  have hs : Summable (fun j : Spot m => p j.1) := by
    apply (summable_sigma_of_nonneg (fun j => hp j.1)).mpr
    exact ⟨fun i => (he i).summable,h.summable.congr fun i => (he i).tsum_eq.symm⟩
  exact hs.hasSum_iff.mpr ((hs.hasSum.sigma he).unique h)

lemma core_sum {p : Cell m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : HasSum p q) (h' : HasSum (fun i => p i * (Cell.size i:ℝ)) r) :
    HasSum (fun x : Core m => weight p (Core.cells x)) (q * (r * (q*q))) := by
  have he := independent (fun i : Spot m => hp i.1)
    (fun j : Cell m × Cell m => mul_nonneg (hp j.1) (hp j.2))
    (spot_sum hp h') (independent hp hp h h)
  refine (independent hp (fun j : Spot m × Cell m × Cell m =>
    mul_nonneg (hp j.1.1) (mul_nonneg (hp j.2.1) (hp j.2.2))) h he).congr_fun ?_
  intro x
  simp [Core.cells,weight]

theorem Core.total (L : Law) (m : ℕ) :
    HasSum (fun x : Core m => mass L x) (Cell.intensity L m)⁻¹ := by
  simpa only [Core.mass,one_mul,mul_one] using
    core_sum (fun i => (Cell.positive L i).le) (Cell.normalized L m) (Cell.mean L m)

namespace Cluster.Rates

variable (R : Rates L m)

theorem cell_moment (k : ℕ) :
    Summable (fun i : Cell m =>
      Cell.prob L i * Real.exp (R.c*Cell.size i) * (Cell.size i:ℝ)^k) := by
  have ht := (R.moment k).comp_injective
    (show Function.Injective (fun i : Cell m => (i, ([] : List (Cell m))))
      from fun _ _ h => congrArg Prod.fst h)
  refine ht.congr fun i => ?_
  simp [Function.comp_def,mass,weight,chain,size,duration,links]

theorem list_moment :
    Summable (fun t : List (Cell m) =>
      weight (Cell.prob L) t * R.q^t.length * Real.exp (R.c*duration Cell.size t)) := by
  let i : Cell m := ([],0)
  have ht := (R.moment 0).comp_injective
    (show Function.Injective (fun t : List (Cell m) => (i,t))
      from fun _ _ h => congrArg Prod.snd h)
  refine (ht.div_const (Cell.prob L i*Real.exp (R.c*Cell.size i))).congr fun t => ?_
  have hz := Cell.positive L i
  simp only [Function.comp_def,mass,weight,chain,size,duration,links,List.map_cons,
    List.sum_cons,List.prod_cons,Nat.cast_add,mul_add,Real.exp_add,pow_zero,mul_one]
  field_simp

theorem core_moment :
    Summable (fun x : Core m => Core.mass L x * Real.exp (R.c*Core.size x)) := by
  have h := R.cell_moment 0
  simp only [pow_zero,mul_one] at h
  have ht := core_sum (fun i => mul_nonneg (Cell.positive L i).le (Real.exp_pos _).le)
    h.hasSum (by simpa only [pow_one] using (R.cell_moment 1).hasSum)
  refine ht.summable.congr fun x => ?_
  simp only [Core.cells,weight,Core.mass,Core.size,duration,List.map_cons,List.sum_cons,
    List.prod_cons,List.map_nil,List.prod_nil,List.sum_nil,Nat.cast_add,Nat.cast_zero,
    mul_add,mul_zero,Real.exp_add,Real.exp_zero]
  ring

theorem marked_exp :
    Summable (fun x : Margin m =>
      Margin.mass L x * R.q^Margin.links x * Real.exp (R.c*Margin.size x)) := by
  have hp (t : List (Cell m)) :
      0 ≤ weight (Cell.prob L) t * R.q^t.length * Real.exp (R.c*duration Cell.size t) :=
    mul_nonneg (mul_nonneg (weight_nonneg (fun i => (Cell.positive L i).le) t)
      (pow_nonneg R.pos.le _)) (Real.exp_pos _).le
  have h := independent hp hp R.list_moment.hasSum R.list_moment.hasSum
  have he := independent (fun x => mul_nonneg (Core.positive L x) (Real.exp_pos (R.c*Core.size x)).le)
    (fun y : List (Cell m) × List (Cell m) => mul_nonneg (hp y.1) (hp y.2)) R.core_moment.hasSum h
  refine he.summable.congr fun x => ?_
  rw [Margin.mass_eq,Margin.links,Margin.size_eq,pow_add]
  simp only [Nat.cast_add,mul_add,Real.exp_add]
  ring

theorem marked (k : ℕ) :
    Summable (fun x : Margin m => Margin.mass L x * R.q^Margin.links x *
      Real.exp (R.c/2*Margin.size x) * (Margin.size x:ℝ)^k) := by
  have h := R.marked_exp
  simp_rw [mul_comm R.c,Real.exp_nat_mul] at h
  simp_rw [mul_comm (R.c/2),Real.exp_nat_mul]
  exact power_moment (fun x => mul_nonneg (Margin.positive L x) (pow_nonneg R.pos.le _))
    h (Real.exp_pos _) (Real.exp_lt_exp.mpr (half_lt_self R.tilt)) k

end Cluster.Rates

end Kpz.ThermalTransport.FiniteRow.Renewal

