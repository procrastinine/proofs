import Kpz.ThermalCorrected.PhysicalEnds
import Kpz.ThermalCorrected.IsotropicWave

/-!
# The spin commutator on finite windows

Single-site shifts are normalized here to the end spin times its
coupling constant. Their coefficients are free in the local test.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted
open Kpz.Yangian.Corrected.Cartesian

variable {ω : Type} {l j m w s p L e : ℕ} {K D x b : ℝ} {S : Cartesian (One d)}
  {F : Family ω (Obs d (n+1))} {A : Finset ω}

open Kpz.Yangian.Corrected.Symmetric
variable {ν : ℕ → ω} {κ : ℝ}


structure OpenCharge (η : Bond d) (S : Cartesian (One d))
    (F : Family ω (Obs d (n+1))) (A : Finset ω) (ν : ℕ → ω) (κ : ℝ) (m : ℕ) :
    Prop extends RealSpins S F A where
  isotropic : Isotropic η S
  member : ∀ a ≤ n, ν a ∈ A
  start : ∀ a ≤ n, F.lo (ν a) = a
  stop : ∀ a ≤ n, F.hi (ν a) = a+1
  shift : ∀ a ≤ n, ∀ z, F.z (ν a) z = (κ:ℂ) • F.S a z
  ends : ∀ l j, l + m ≤ j → j ≤ n+1 → l < j → ∀ z,
    spinDeriv (windowH η n l j) (F.corrected A l j z) =
      (κ:ℂ) • (F.S l z - F.S (j-1) z)

lemma OpenCharge.tagged (h : OpenCharge η S F A ν κ m) {y : ℕ}
    (hl : l ≤ y) (hy : y < j) (hj : j ≤ n+1) : ν y ∈ F.active A l j := by
  have he : y ≤ n := by omega
  exact mem_filter.mpr ⟨h.member y he,by rw [h.start y he,h.stop y he];omega⟩

lemma OpenCharge.placed (h : OpenCharge η S F A ν κ m)
    (hl : l + m ≤ j) (hj : j ≤ n+1) (h' : l < j) :
    F.Placed A l j (windowH η n l j) (ν l) (ν (j-1)) where
  enter := h.tagged le_rfl h' hj
  leave := h.tagged (by omega) (by omega) hj
  total a := h.toRealSpins.window_spin _ _ a (h.isotropic.conserves _) h'.le hj
  boundary a := by
    rw [h.shift _ (by omega),h.shift _ (by omega),← smul_sub]
    exact h.ends l j hl hj h' a
  selfadjoint := window_star ..
  left := h.start _ (by omega)
  left_width := h.stop _ (by omega)
  right := by rw [h.start _ (by omega)];omega
  right_width := by rw [h.stop _ (by omega)];omega

lemma OpenCharge.global (h : OpenCharge η S F A ν κ m) (hm : m ≤ n+1) (a : Fin 3) :
    spinDeriv (η.HZ 0 (n+1)) (F.corrected A 0 (n+1) a) =
      (κ:ℂ) • (loc 0 (S a) - loc (Fin.last n) (S a)) := by
  have H : windowH η n 0 (n+1) = η.HZ 0 (n+1) := by
    apply (siteHom Unit _).injective
    change siteHom Unit _ (windowH η n 0 (n+1)) = siteHom Unit _ (η.HZ 0 (n+1))
    rw [← window_energy,interval_energy]
    rfl
  have he := h.ends 0 (n+1) (by omega) le_rfl (by omega) a
  rw [H,h.site,h.site,Nat.add_sub_cancel,dite_eq_left (Nat.zero_lt_succ _),
    dite_eq_left (Nat.lt_succ_self _)] at he
  exact he

variable [DecidableEq ω]

def windowPrice (η : Bond d) (L p : ℕ) (K : ℝ) :=
  Family.trainPrice L p K (L * ‖η.h‖)

lemma windowPrice_nonneg (η : Bond d) (L p : ℕ) (K : ℝ) : 0 ≤ windowPrice η L p K :=
  (Family.cost_nonneg ..).trans (Family.price_le _ _ _ (by positivity))

theorem OpenCharge.train (h : OpenCharge η S F A ν κ m) (ht : F.Tested A r)
    (hw : F.Windows A L K) (U : F.Intervals A L K p s)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hx : |x| ≤ b/2)
    (ht' : 2*p*r+1 ≤ w) (hw' : m ≤ w) (hl : l+w ≤ j) (hj : j ≤ n+1) (hL : j-l ≤ L) :
    let T := energy (incrementAt η (SymIdx 2 s) n) l j
    let V := U.value l j x
    let X := F.entrance A p s w l x (ν l)
    let Y := F.exitTerm A p s w j x (ν (j-1))
    ‖V * (T + X) - (T + Y) * V‖ ≤ windowPrice η L p K / (s:ℝ)^p := by
  rw [window_energy]
  exact (h.placed (by omega) hj (by omega : l < j)).train U ht hw hR hs hx ht' hl hL
    ((window_cost η n l j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (norm_nonneg _)))

end Kpz.ThermalTransport.FiniteRow

