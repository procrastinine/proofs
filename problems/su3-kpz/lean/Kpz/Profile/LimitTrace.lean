import Kpz.Profile.LimitRowCost
import Kpz.Profile.CoherentCost

/-!
# Polarization at the common cut

The signs of the sampled marks split a unitary product into two lists.
Polarizing its singular cost gives exactly the three normalized scalar
products used in the auxiliary-space trace formula.
-/
noncomputable section
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ProbabilityTheory ComplexConjugate
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Rows.Gate Kpz.Transport Kpz.ZeroMomentum

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {κ : Kernel ℝ Ω} {F : ℝ × Ω → X → ℂ} {N C : ℝ}

open Classical in
def maskRows (S : Set X) (F : ℝ × Ω → X → ℂ) (p : ℝ × Ω) (x : X) : ℂ :=
  if x ∈ S then F p x else 1

lemma RowBound.mask (h : RowBound N C κ F) (hC : 0 ≤ C)
    {S : Set X} (hs : MeasurableSet S) : RowBound N C κ (maskRows S F) := by
  refine ⟨Measurable.ite (measurable_snd hs) h.measurable measurable_const, ?_, ?_, ?_⟩
  · intro p x
    by_cases hx : x ∈ S <;> simp [maskRows,hx,h.unit]
  · intro u
    by_cases hu : u ∈ S
    · have he : markCost (maskRows S F) u = markCost F u := by ext; simp [markCost,maskRows,hu]
      rw [he]
      exact h.integrable u
    · have he : markCost (maskRows S F) u = 0 := by ext; simp [markCost,maskRows,hu]
      rw [he]
      exact integrable_zero _ _ _
  · intro u
    by_cases hu : u ∈ S
    · simpa [markCost,maskRows,hu] using h.size u
    · simpa [markCost,maskRows,hu] using mul_nonneg hC (sq_nonneg N)

def leftProduct (S : Set X) (F : ℝ × Ω → X → ℂ) (s : Sample X) (p : ℝ × Ω) : ℂ :=
  sampleProduct (maskRows S F p) s

def rightProduct (S : Set X) (F : ℝ × Ω → X → ℂ) (s : Sample X) (p : ℝ × Ω) : ℂ :=
  conj (sampleProduct (maskRows Sᶜ F p) s)

omit [MeasurableSpace X] [MeasurableSpace Ω] in
lemma sampleProduct_split (S : Set X) (F : ℝ × Ω → X → ℂ) (s : Sample X) (p : ℝ × Ω) :
    sampleProduct (F p) s = leftProduct S F s p * conj (rightProduct S F s p) := by
  rw [leftProduct,rightProduct, starRingEnd_self_apply, sampleProduct,sampleProduct,
    sampleProduct,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : s.2 i ∈ S <;> simp [maskRows,hi]

/-- Real part of the single-cut inner product with the common N² scaling. -/
def cutOverlap (N : ℝ) (κ : Kernel ℝ Ω) (L R : ℝ × Ω → ℂ) : ℝ :=
  (∫ p, (conj (1-L p)*(1-R p)).re / Dk p.1^2 ∂brillouin ⊗ₘ κ) / N^2

private lemma polarized_scalar {a b : ℂ} (hb : ‖b‖ = 1) :
    (conj (1-a)*(1-b)).re =
      ‖1-a‖^2/2 + ‖1-b‖^2/2 - ‖1-a*conj b‖^2/2 := by
  have hv : ‖1-a*conj b‖ = ‖(1-a)-(1-b)‖ := by
    have h := Complex.mul_conj b
    rw [Complex.normSq_eq_norm_sq,hb,one_pow,Complex.ofReal_one] at h
    rw [← mul_one ‖1-a*conj b‖, ← hb, ← norm_mul, sub_mul, one_mul,mul_assoc,
      mul_comm (conj b) b,h,mul_one, sub_sub_sub_cancel_left]
  rw [hv,Complex.sq_norm ((1-a)-(1-b)),Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_re,Complex.conj_im,Complex.conj_im]
  ring

private lemma cutOverlap_self (κ : Kernel ℝ Ω) (N : ℝ) (L : ℝ × Ω → ℂ) :
    cutOverlap N κ L L = 2*((∫ p, ‖1-L p‖^2/2/Dk p.1^2 ∂brillouin ⊗ₘ κ) / N^2) := by
  unfold cutOverlap
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  ring

theorem RowBound.polarization (h : RowBound N C κ F) (hC : 0 ≤ C)
    {S : Set X} (hs : MeasurableSet S) (s : Sample X) :
    let L := leftProduct S F s
    let R := rightProduct S F s
    quantumCost N κ F s = (cutOverlap N κ L L + cutOverlap N κ R R -
      2*cutOverlap N κ L R)/2 := by
  let L := leftProduct S F s
  let R := rightProduct S F s
  have hL := (h.mask hC hs).product_integrable s
  have hR := (h.mask hC hs.compl).product_integrable s
  have hR' (p : ℝ × Ω) : ‖R p‖ = 1 := by
    unfold R rightProduct
    rw [Complex.norm_conj]
    exact norm_sampleProduct ((h.mask hC hs.compl).unit p) s
  have hr (p : ℝ × Ω) : ‖1-R p‖^2/2/Dk p.1^2 = productCost (maskRows Sᶜ F) s p := by
    unfold R rightProduct productCost
    rw [← map_one (conj : ℂ →+* ℂ), ← map_sub,Complex.norm_conj, map_one]
  have hu : cutOverlap N κ L R =
      quantumCost N κ (maskRows S F) s + quantumCost N κ (maskRows Sᶜ F) s - quantumCost N κ F s := by
    unfold cutOverlap quantumCost
    rw [← add_div, ← sub_div, ← integral_add hL hR, ← integral_sub
      (f := fun p => productCost (maskRows S F) s p + productCost (maskRows Sᶜ F) s p)
      (hL.add hR) (h.product_integrable s)]
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    rw [polarized_scalar (hR' p),sub_div,add_div,hr,← sampleProduct_split S]
    rfl
  have hl : cutOverlap N κ L L = 2*quantumCost N κ (maskRows S F) s := cutOverlap_self _ _ _
  have hr' : cutOverlap N κ R R = 2*quantumCost N κ (maskRows Sᶜ F) s := by
    rw [cutOverlap_self]
    simp_rw [hr]
    rfl
  change _ = (cutOverlap N κ L L + cutOverlap N κ R R - 2*cutOverlap N κ L R)/2
  rw [hl,hr',hu]
  ring

/-- The normalized cut identities suffice to pass from the spectral
product cost to the finite trace comparison. A and H are already divided
by the scale N. -/
theorem RowBound.trace_cost {ι : Type} [Fintype ι] (h : RowBound N C κ F) (hC : 0 ≤ C)
    {S : Set X} (hs : MeasurableSet S) (s : Sample X) (U A H : Matrix ι ι ℂ)
    (hA : cutOverlap N κ (leftProduct S F s) (leftProduct S F s) = (tauA (A*A)).re)
    (hH : cutOverlap N κ (rightProduct S F s) (rightProduct S F s) = (tauA (H*H)).re)
    (hAH : cutOverlap N κ (leftProduct S F s) (rightProduct S F s) =
      (tauA (Uᴴ*A*U*H)).re) :
    quantumCost N κ F s = Scatter.traceCost U A H := by
  simpa only [hA,hH,hAH,Scatter.traceCost] using h.polarization hC hs s

end Kpz.Profile
