import Kpz.Profile.ScatterGaugeColours
import Kpz.Profile.ScatterGaugeSpins
import Kpz.Profile.ScatterClassicalExpectation

/-!
# Centred spins and scalar cut charges

Under an invariant law on planes of a fixed rank, the mean plane
is a scalar matrix. Scalar centring makes the spins traceless and
does not change any of the charge tests.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Kpz.CurrentBound Kpz.LaxFamily
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {X Y q : Matrix (Fin d) (Fin d) ℂ}

lemma mean_plane_rank {a : ℕ} (ha : a ≤ d) :
    meanPlane (orbitLaw (firstBlock d a)) = ((a:ℂ)/d) • (1:Matrix (Fin d) (Fin d) ℂ) := by
  let ρ := orbitLaw (firstBlock d a)
  have h : ∀ i j, Commute (single i j (1:ℂ)) (meanPlane ρ) :=
    fun i j => (meanPlane_commute ρ (orbitLaw_invariant _) _).symm
  obtain ⟨z,hz⟩ := Matrix.mem_range_scalar_of_commute_single (fun i j _ => h i j)
  rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal] at hz
  have ht : trace (meanPlane ρ) = a := by
    let T := (Matrix.traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap
    have hi : Integrable (fun P : Plane (Fin d) => P.val) ρ :=
      Coherent.integrable_cont continuous_subtype_val
    change T (∫ P, P.val ∂ρ) = _
    rw [← T.integral_comp_comm hi]
    calc
      _ = ∫ _P, (a:ℂ) ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [orbitLaw_supported (firstBlock d a)] with P hP
        obtain ⟨u,hu⟩ := hP
        change rotatePlane u (firstBlock d a) = P at hu
        rw [←hu]
        exact (rotate_trace (UnitaryGroup.star_mul_self u) _).trans (trace_firstBlock ha)
      _ = _ := by simp
  rw [←hz,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at ht
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  exact hz.symm.trans (congrArg (fun t : ℂ => t • (1:Matrix (Fin d) (Fin d) ℂ))
    ((eq_div_iff hd).mpr ht))

structure Balanced (X : Matrix (Fin d) (Fin d) ℂ) : Prop where
  skew : Xᴴ = -X
  traceless : trace X = 0

namespace Balanced

lemma zero : Balanced (0:Matrix (Fin d) (Fin d) ℂ) := ⟨by simp,by simp⟩

lemma sub (hx : Balanced X) (hy : Balanced Y) : Balanced (X-Y) := by
  constructor
  · rw [conjTranspose_sub,hx.skew,hy.skew]
    abel
  rw [trace_sub,hx.traceless,hy.traceless,sub_self]

lemma add (hx : Balanced X) (hy : Balanced Y) : Balanced (X+Y) := by
  constructor
  · rw [conjTranspose_add,hx.skew,hy.skew]; abel
  rw [trace_add,hx.traceless,hy.traceless,zero_add]

lemma smul (hx : Balanced X) (r : ℝ) : Balanced (r • X) := by
  constructor
  · rw [conjTranspose_smul,star_trivial,hx.skew,smul_neg]
  rw [trace_smul,hx.traceless,smul_zero]

lemma sum {ι : Type} [Fintype ι] {f : ι → Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ i, Balanced (f i)) : Balanced (∑ i, f i) := by
  constructor
  · simp only [conjTranspose_sum,fun i => (h i).skew,Finset.sum_neg_distrib]
  simp only [trace_sum,fun i => (h i).traceless,Finset.sum_const_zero]

end Balanced

lemma spin_balanced {a : ℕ} (ha : a ≤ d) (P : Plane (Fin d)) (hP : P.val.rank = a)
    (l : RowLabel) : Balanced (spin (orbitLaw (firstBlock d a)) l P) := by
  rw [spin,mean_plane_rank ha]
  apply Balanced.smul
  constructor
  · have hh : P.valᴴ = P.val := P.property.isSelfAdjoint
    rw [conjTranspose_smul,conjTranspose_sub,hh,conjTranspose_smul,conjTranspose_one]
    simp
  rw [trace_smul,trace_sub,trace_smul,trace_eq_plane_rank,hP,trace_one,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _) : (d:ℂ) ≠ 0),
    sub_self,mul_zero]

lemma spin_colour (ht : trace q = 0) {a : ℕ} (ha : a ≤ d) (P : Plane (Fin d))
    (l : RowLabel) :
    colour q (spin (orbitLaw (firstBlock d a)) l P) = l.r * (trace (q*P.val)).re := by
  rw [spin,mean_plane_rank ha,map_smul,smul_eq_mul]
  congr 1
  change (trace (q * (Complex.I • _))).im = _
  rw [Matrix.mul_smul,trace_smul,Matrix.mul_sub,trace_sub,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,ht,smul_zero,sub_zero,smul_eq_mul]
  simp

end Kpz.Profile.Gauge
