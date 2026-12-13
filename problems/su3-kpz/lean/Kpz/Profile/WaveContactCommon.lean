import Kpz.Profile.WaveContactChords

/-!
# Simultaneous dimension bounds on the momentum fibres

A common exceptional set suffices for every real rapidity and every
long rectangular row. Both statements are about the analytic version
of the physical multiplier.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]



omit [IsMarkovKernel κ] in
private lemma simultaneous_chord {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [TopologicalSpace.SeparableSpace E]
    (i j : RowIndex d) (u v : E → ℝ) (b : ℝ → E → ℝ)
    (hu : Continuous u) (hv : Continuous v) (hb : ∀ k, Continuous (b k))
    (he : ∀ y, ∀ᵐ k ∂brillouin,
      Integrable (fun z => ‖A.F (k,z) i (u y) - A.F (k,z) j (v y)‖^2) (κ k) ∧
      (∫ z, ‖A.F (k,z) i (u y) - A.F (k,z) j (v y)‖^2 ∂κ k) ≤ b k y) :
    ∀ᵐ k ∂brillouin, ∀ y,
      Integrable (fun z => ‖A.F (k,z) i (u y) - A.F (k,z) j (v y)‖^2) (κ k) ∧
      (∫ z, ‖A.F (k,z) i (u y) - A.F (k,z) j (v y)‖^2 ∂κ k) ≤ b k y := by
  let f := fun (k : ℝ) (y : E) (z : Ω) => ‖A.F (k,z) i (u y) - A.F (k,z) j (v y)‖^2
  have hm (k : ℝ) (y : E) : Measurable (f k y) := by
    have ht (j : RowIndex d) (x : ℝ) : Measurable (fun z => A.F (k,z) j x) :=
      (A.measurable_fibre k j).comp measurable_prodMk_right
    exact ((ht i (u y)).sub (ht j (v y))).norm.pow_const 2
  have hc (k : ℝ) (z : Ω) : Continuous (fun y => f k y z) := by
    have ht (j : RowIndex d) : Continuous (fun x : ℝ => A.F (k,z) j x) :=
      (A.phase j (k,z)).analytic.continuousOn.comp_continuous
        Complex.continuous_ofReal strip_real
    exact (((ht i).comp hu).sub ((ht j).comp hv)).norm.pow _
  exact (simultaneous_bound (μ := brillouin) (fun k => κ k) f b (fun _ => univ) hm
    (fun _ _ _ => sq_nonneg _) hc hb (fun _ => isOpen_univ)
    (fun y => (he y).mono fun _ hk _ => hk)).mono fun _ h y => h y (mem_univ _)

def WidthControl (k : ℝ) : Prop :=
  ∀ (i : RowIndex d) (m : ℕ), d ≤ i.2+1 → i.2 ≤ m → m ≤ i.2+1 → ∀ u v : ℝ,
    Integrable (fun z => ‖A.F (k,z) i u - A.F (k,z) (i.1,m) v‖^2) (κ k) ∧
    (∫ z, ‖A.F (k,z) i u - A.F (k,z) (i.1,m) v‖^2 ∂κ k) ≤
      800000*d*Dk k^2*((i.2:ℝ)+1+max |u| |v|)^2*log (2*((i.2:ℝ)+1))*
        ((m:ℝ)-i.2+|u-v|)^2

def HeightControl (k : ℝ) : Prop :=
  ∀ (i : RowIndex d) (j : Fin (d-1)), d ≤ i.2+1 → i.1.val+1 = j.val → ∀ u : ℝ,
    Integrable (fun z => ‖A.F (k,z) i u - A.F (k,z) (j,i.2) u‖^2) (κ k) ∧
    (∫ z, ‖A.F (k,z) i u - A.F (k,z) (j,i.2) u‖^2 ∂κ k) ≤
      80000/d*Dk k^2*((i.2:ℝ)+1)^2*((i.2:ℝ)+1+|u|)^2

theorem width_control : ∀ᵐ k ∂brillouin, A.WidthControl k := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro m
  by_cases hs : d ≤ i.2+1 ∧ i.2 ≤ m ∧ m ≤ i.2+1
  · let b := fun (k : ℝ) (y : ℝ × ℝ) =>
      800000*d*Dk k^2*((i.2:ℝ)+1+max |y.1| |y.2|)^2*log (2*((i.2:ℝ)+1))*
        ((m:ℝ)-i.2+|y.1-y.2|)^2
    have h := A.simultaneous_chord i (i.1,m) Prod.fst Prod.snd b continuous_fst continuous_snd
      (by intro k; unfold b; fun_prop) (fun y => A.width_chord i m hs.1 hs.2.1 hs.2.2 y.1 y.2)
    exact h.mono fun _ hk _ _ _ u v => hk (u,v)
  exact .of_forall fun _ hd hm hm' => (hs ⟨hd,hm,hm'⟩).elim

theorem height_control : ∀ᵐ k ∂brillouin, A.HeightControl k := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hs : d ≤ i.2+1 ∧ i.1.val+1 = j.val
  · let b := fun (k u : ℝ) => 80000/d*Dk k^2*((i.2:ℝ)+1)^2*((i.2:ℝ)+1+|u|)^2
    have h := A.simultaneous_chord i (j,i.2) id id b continuous_id continuous_id
      (by intro k; unfold b; fun_prop) (A.height_chord i j hs.1 hs.2)
    exact h.mono fun _ hk _ _ => hk
  exact .of_forall fun _ hd hj => (hs ⟨hd,hj⟩).elim

end Continuation
end JointRows
end Kpz.Profile.Cut
