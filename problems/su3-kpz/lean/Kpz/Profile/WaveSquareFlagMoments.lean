import Kpz.Profile.WaveSquareSeedEstimate
import Kpz.Profile.WaveSquareFlagScale
import Kpz.Profile.WaveSquarePhysicalWard

/-!
# From the two single-edge estimates to the full moment law
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Rotation Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {t : ℝ}

variable {m : ℕ} {w : ℝ} {z y : ℂ} {o : Bool}

lemma flag_moments {T : Bool → ℝ} (ht : ∀ b, 0 ≤ T b) (P : Lattice n m w)
    (h : ∀ b, EdgeBounds n m w (T b))
    (hz : 16*w*T (!o)*z.im^2 ≤ n) (hy : 16*w*T (!(!o))*y.im^2 ≤ n) {F : Table n → Operator n}
    (hf : ∀ A, A.Factorization → Joins A o z y (F A)) (hm : Measurable (fun A => ‖F A‖)) :
    Flags (seeded n T) w |T (!(!o))*y.im^2 - T (!o)*z.im^2| (F ∘ Prod.fst) (intervals P T o z y) := by
  apply P.flags (U := fun p => (flags o z y p).1) (V := fun p => (flags o z y p).2)
    (U' := fun p => (flags (!o) y z p).1) (V' := fun p => (flags (!o) y z p).2)
    (M := fun p => P.arrive (T (!(!o))) y (p.1.read (!(!o)) (!o) y) p.2.1)
    (N := fun p => P.leave (T (!o)) z (p.1.read (!o) o z) p.2.1)
    (factor := fun _ => P.gain (T (!(!o))) (T (!o)) y z)
    (flags_law ht o z y) (flags_law ht (!o) y z) (hm.comp measurable_fst).aestronglyMeasurable
    (valid_intervals P ht hf)
  · exact fun i _ s => (seeded_estimates ht P _ _ (h _) hy i s).1
  · exact fun i _ s => (seeded_estimates ht P _ _ (h _) hz i s).2

lemma endpoint_moments (ht : 0 ≤ t)
    (he : 1 < n → ∀ (m : ℕ) (w : ℝ), EdgeBounds n m w t) :
    TransportLaw (seeded n (fun _ => t)) (fun a => Table.loop 1 a ∘ Prod.fst) t := by
  constructor
  intro a _ ha hm
  have P := physical_grid ht hm
  have hd := Rotation.dimensions (scale_at ht hm) P
  have h : EdgeBounds n (ranks t a) (n/(ranks t a:ℝ)) t := he hd _ _
  have hc := Rotation.Coefficients.continuous (Table.loop_continuous (n:=n) 1 a)
  obtain ⟨hy,hz,heq⟩ := clock_bounds ht P
  constructor
  · have hf := flag_moments (T:=fun _ => t) (fun _ => ht) P (fun _ => h) hz hy (o:=false) (F:=Table.loop 1 a)
      (fun _ hh => loop_joins hh ha) hc.norm
    rw [heq] at hf
    exact .inr ⟨_,.inl hf⟩
  · have hf := flag_moments (T:=fun _ => t) (fun _ => ht) P (fun _ => h) hy hz (o:=true) (F:=fun A => (Table.loop 1 a A)⁻¹)
      (fun _ hh => (loop_joins hh ha).flip (hh.unit 1 a)) hc.inv.norm
    rw [abs_sub_comm,heq] at hf
    exact .inr ⟨_,.inl hf⟩

theorem moment_of_edges (ht : 0 ≤ t)
    (he : 1 < n → ∀ (m : ℕ) (w : ℝ), EdgeBounds n m w t) :
    Square.Law (distributionAt n t) (Table.loop 1) t := by
  constructor
  intro a _ ha hm
  have hf := (endpoint_moments ht he).law.estimate ht ha hm
  have hc := Rotation.Coefficients.continuous (Table.loop_continuous (n:=n) 1 a)
  have hx : Measurable (extreme ∘ Table.loop (n:=n) 1 a) := hc.norm.sup hc.inv.norm
  exact Control.descend (p := Prod.fst) hf measurePreserving_fst hx

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
