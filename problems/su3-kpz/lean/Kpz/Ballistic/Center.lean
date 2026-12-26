import Kpz.Ballistic.Rank
import Kpz.Ballistic.Rational

/-!
# The upper bound on the ballistic rank

For a rational bond the zero-frequency current weight vanishes on
all brackets with elements that commute with the field. Symmetry of
the quadratic form then puts its range inside the center of the
centralizer.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian

open Kpz.ThermalOrder MeasureTheory
namespace Drude

variable {η : Bond d} {β : ℝ} {ψ q : One d}
variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {k : Two d} {σ : ℝ} {y p v : Fin N → ℝ}

def center (𝔤 : LieAlg N) (p : Fin N → ℝ) : Submodule ℝ (Fin N → ℝ) :=
  ⨅ a : centralizer 𝔤 p, centralizer 𝔤 a.val

lemma mem_center : v ∈ center 𝔤 p ↔ ∀ a ∈ centralizer 𝔤 p, lieBracket 𝔤 a v = 0 := by
  rw [center,Submodule.mem_iInf]
  exact ⟨fun h a ha => h ⟨a,ha⟩,fun h a => h _ a.2⟩

lemma field_mem (𝔤 : LieAlg N) (p : Fin N → ℝ) : p ∈ center 𝔤 p := by
  refine mem_center.mpr fun a ha => ?_
  rw [lieBracket_anti,mem_centralizer.mp ha,neg_zero]

lemma center_le (𝔤 : LieAlg N) (p : Fin N → ℝ) :
    center 𝔤 p ≤ centralizer 𝔤 p := fun _ h =>
  mem_center.mp h p (self_eq_neg.mp (lieBracket_anti p p))

def spin (hψ : Admissible η ψ) (β : ℝ) (V : Rep 𝔤 (Fin d)) :
    QuadraticForm ℝ (Fin N → ℝ) := (weight (hψ.limit β)).comp (spinHom V)

lemma spin_nonnegative (hψ : Admissible η ψ) (β : ℝ) (V : Rep 𝔤 (Fin d)) :
    ∀ v, 0 ≤ spin hψ β V v := fun _ => nonnegative _ _

lemma spin_positive_iff (hψ : Admissible η ψ) (β : ℝ) (hc : η.Conserves (V.act v))
    (hv : V.act v ≠ 0) :
    0 < spin hψ β V v ↔
      0 < ((polarCharge η β hψ.conserved hψ.herm (V.act v) hc
        (V.trace_act v) hv).spectrum.symm.I 0).real {0} :=
  positive_iff (hψ.limit β) hc ((hψ.limit β).susceptibility_positive _ (V.trace_act v) hv)

lemma unbroken_zero (he : η.h = toCfg k) (hi : Invariant V k) (hy : y ≠ 0)
    (ht : Test V k σ (V.act y)) (β : ℝ) (hv : v ∈ unbroken 𝔤 p) :
    spin (act_admissible he hi p) β V v = 0 := by
  obtain ⟨_,_,hu⟩ := unbroken_upper he hi
    (fun a => ⟨1,0,_,_,_,rational_ends he hi hy ht a⟩) p β
  by_cases hn : V.act v = 0
  · change weight _ (V.act v) = 0
    rw [hn,map_zero]
  exact zero_of_subballistic (hu v hv hn).1 _

theorem range_le (he : η.h = toCfg k) (hi : Invariant V k) (hy : y ≠ 0)
    (ht : Test V k σ (V.act y)) (p : Fin N → ℝ) (β : ℝ) :
    LinearMap.range (operator (spin (act_admissible he hi p) β V)) ≤ center 𝔤 p := by
  let Q := spin (act_admissible he hi p) β V
  rintro _ ⟨x,rfl⟩
  refine mem_center.mpr fun a ha => dotProduct_eq_zero _ fun w => ?_
  have hz : operator Q (lieBracket 𝔤 a w) = 0 :=
    (kernel _ (spin_nonnegative _ _ _) _).mpr
      (unbroken_zero he hi hy ht β (bracket_unbroken ha w))
  have hh : lieBracket 𝔤 a w ⬝ᵥ operator Q x = 0 := by
    rw [symmetry,hz,dotProduct_zero]
  rw [lieBracket_skew,neg_eq_zero] at hh
  rw [dotProduct_comm]
  exact hh

theorem rank_upper (he : η.h = toCfg k) (hi : Invariant V k) (hy : y ≠ 0)
    (ht : Test V k σ (V.act y)) (p : Fin N → ℝ) (β : ℝ) :
    rank (spin (act_admissible he hi p) β V) ≤ Module.finrank ℝ (center 𝔤 p) :=
  Submodule.finrank_mono (range_le he hi hy ht p β)

end Drude

end Kpz.Ballistic
