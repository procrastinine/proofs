import Kpz.ThermalPressure.KernelRate
import Kpz.ThermalPressure.JointWord
import Kpz.ThermalPressure.RowPair

/-!
# The fusion limit in spectral coordinates

In the spectral coordinates of the charge, every row of the table acts by
its phase. The vector that replaces a pair at the fusion point therefore
has as coordinate the mixture of the products of phases over the vertical
and over the horizontal neighbours.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Neighbours
open Kpz.Profile
variable {d : ℕ}

lemma prod_vertical (f : RowIndex d → ℂ) (i : RowIndex d) :
    ∏ j ∈ Fusion.V i, f j = (if h : 1 ≤ i.1.val then f (⟨i.1.val-1,by omega⟩,i.2) else 1) *
      (if h : i.1.val + 2 < d then f (⟨i.1.val+1,by omega⟩,i.2) else 1) := by
  have hi := i.1.isLt
  by_cases h₁ : 1 ≤ i.1.val <;> by_cases h₂ : i.1.val + 2 < d
  · have he : Fusion.V i = {(⟨i.1.val-1,by omega⟩,i.2),(⟨i.1.val+1,by omega⟩,i.2)} := by
      ext ⟨b,s⟩
      simp only [RowSum.vertical_iff,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
        Fin.ext_iff]
      omega
    rw [he,Finset.prod_pair (by simp [Prod.ext_iff,Fin.ext_iff]),dite_eq_left h₁,dite_eq_left h₂]
  · have he : Fusion.V i = {(⟨i.1.val-1,by omega⟩,i.2)} := by
      ext ⟨b,s⟩
      simp only [RowSum.vertical_iff,Finset.mem_singleton,Prod.ext_iff,Fin.ext_iff]
      omega
    rw [he,Finset.prod_singleton,dite_eq_left h₁,dite_eq_right h₂,mul_one]
  · have he : Fusion.V i = {(⟨i.1.val+1,by omega⟩,i.2)} := by
      ext ⟨b,s⟩
      simp only [RowSum.vertical_iff,Finset.mem_singleton,Prod.ext_iff,Fin.ext_iff]
      omega
    rw [he,Finset.prod_singleton,dite_eq_right h₁,dite_eq_left h₂,one_mul]
  · have he : Fusion.V i = ∅ := by
      ext ⟨b,s⟩
      simp only [RowSum.vertical_iff,Finset.notMem_empty,iff_false]
      omega
    rw [he,Finset.prod_empty,dite_eq_right h₁,dite_eq_right h₂,mul_one]

lemma prod_horizontal (f : RowIndex d → ℂ) (i : RowIndex d) :
    ∏ j ∈ Fusion.H i, f j = f (i.1,i.2+1) * (if 1 ≤ i.2 then f (i.1,i.2-1) else 1) := by
  by_cases h : 1 ≤ i.2
  · have h₀ : i.2 ≠ 0 := by omega
    rw [Fusion.H,ite_eq_right h₀,Finset.prod_pair (by simp [Prod.ext_iff]; omega),ite_eq_left h]
  · have h₀ : i.2 = 0 := by omega
    rw [Fusion.H,ite_eq_left h₀,Finset.prod_singleton,ite_eq_right h,mul_one,h₀]

end Neighbours

section Spectral
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

namespace Rows
variable (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
  (A : Model g.equilibrium (X.family hv).operators ρ) (Dt : Transform ρ (cellCharge hS D hc g v))

/-- The phase of a row of the table, one on its boundary. -/
def tablePhase (a s : ℕ) (u : ℝ) (w : Ω) : ℂ :=
  if h : 1 ≤ a ∧ a < d ∧ 1 ≤ s then (RowFamily.extend A Dt (⟨a-1,by omega⟩,s-1)).F w u else 1

lemma coeff_table (a s : ℕ) (u : ℝ) (y : g.form.H) :
    ∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v),
      coeff Dt (X.table a s u y) w = tablePhase X hv A Dt a s u w * coeff Dt y w := by
  unfold table tablePhase
  split
  · exact (RowFamily.extend A Dt _).coeff_apply y u
  · exact Eventually.of_forall fun w => by simp

lemma coeff_charge :
    ∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v), coeff Dt (cellCharge hS D hc g v) w = 1 := by
  have h := coeff_eval Dt (1 : C(Ω,ℂ))
  rw [map_one] at h
  exact h

lemma vertical_table (i : RowIndex d) (u : ℝ) (w : Ω) :
    tablePhase X hv A Dt i.1.val (i.2+1) u w * tablePhase X hv A Dt (i.1.val+2) (i.2+1) u w =
      ∏ j ∈ Fusion.V i, (RowFamily.extend A Dt j).F w u := by
  rw [prod_vertical]
  have hi := i.1.isLt
  congr 1
  · unfold tablePhase
    by_cases h : 1 ≤ i.1.val
    · rw [dite_eq_left (show 1 ≤ i.1.val ∧ i.1.val < d ∧ 1 ≤ i.2+1 by omega),dite_eq_left h]
      rfl
    · rw [dite_eq_right (show ¬(1 ≤ i.1.val ∧ i.1.val < d ∧ 1 ≤ i.2+1) by omega),dite_eq_right h]
  · unfold tablePhase
    by_cases h : i.1.val + 2 < d
    · rw [dite_eq_left (show 1 ≤ i.1.val+2 ∧ i.1.val+2 < d ∧ 1 ≤ i.2+1 by omega),dite_eq_left h]
      rfl
    · rw [dite_eq_right (show ¬(1 ≤ i.1.val+2 ∧ i.1.val+2 < d ∧ 1 ≤ i.2+1) by omega),
        dite_eq_right h]

lemma horizontal_table (i : RowIndex d) (u : ℝ) (w : Ω) :
    tablePhase X hv A Dt (i.1.val+1) i.2 u w * tablePhase X hv A Dt (i.1.val+1) (i.2+2) u w =
      ∏ j ∈ Fusion.H i, (RowFamily.extend A Dt j).F w u := by
  rw [prod_horizontal,mul_comm]
  have hi := i.1.isLt
  congr 1
  · unfold tablePhase
    rw [dite_eq_left (show 1 ≤ i.1.val+1 ∧ i.1.val+1 < d ∧ 1 ≤ i.2+2 by omega)]
    rfl
  · unfold tablePhase
    by_cases h : 1 ≤ i.2
    · rw [dite_eq_left (show 1 ≤ i.1.val+1 ∧ i.1.val+1 < d ∧ 1 ≤ i.2 by omega),ite_eq_left h]
      rfl
    · rw [dite_eq_right (show ¬(1 ≤ i.1.val+1 ∧ i.1.val+1 < d ∧ 1 ≤ i.2) by omega),
        ite_eq_right h]

/-- The coordinate of the fused vector is the mixture of the two products of phases. -/
lemma coeff_fused (i : RowIndex d) (u : ℝ) :
    ∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v), coeff Dt (X.fused i u) w =
      fusionWeight F hc i u * ∏ j ∈ Fusion.V i, (RowFamily.extend A Dt j).F w u +
      (1 - fusionWeight F hc i u) * ∏ j ∈ Fusion.H i, (RowFamily.extend A Dt j).F w u := by
  have e := cellCharge hS D hc g v
  have h₁ := X.coeff_table hv A Dt (i.1.val+2) (i.2+1) u (cellCharge hS D hc g v)
  have h₂ := X.coeff_table hv A Dt i.1.val (i.2+1) u
    (X.table (i.1.val+2) (i.2+1) u (cellCharge hS D hc g v))
  have h₃ := X.coeff_table hv A Dt (i.1.val+1) (i.2+2) u (cellCharge hS D hc g v)
  have h₄ := X.coeff_table hv A Dt (i.1.val+1) i.2 u
    (X.table (i.1.val+1) (i.2+2) u (cellCharge hS D hc g v))
  have h₅ := Lp.coeFn_add (fusionWeight F hc i u • coeff Dt (X.table i.1.val (i.2+1) u
    (X.table (i.1.val+2) (i.2+1) u (cellCharge hS D hc g v))))
    ((1-fusionWeight F hc i u) • coeff Dt (X.table (i.1.val+1) i.2 u
      (X.table (i.1.val+1) (i.2+2) u (cellCharge hS D hc g v))))
  have h₆ := Lp.coeFn_smul (fusionWeight F hc i u) (coeff Dt (X.table i.1.val (i.2+1) u
    (X.table (i.1.val+2) (i.2+1) u (cellCharge hS D hc g v))))
  have h₇ := Lp.coeFn_smul (1-fusionWeight F hc i u) (coeff Dt (X.table (i.1.val+1) i.2 u
    (X.table (i.1.val+1) (i.2+2) u (cellCharge hS D hc g v))))
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,h₇,coeff_charge Dt] with w e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  rw [fused,map_add,map_smul,map_smul,e₅,Pi.add_apply,e₆,e₇,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,e₂,e₁,e₄,e₃,e₈,← vertical_table,← horizontal_table]
  ring


include A in
lemma table_mem (a s : ℕ) (u : ℝ) {y : g.form.H}
    (hy : y ∈ cyclicSpace ρ (cellCharge hS D hc g v)) :
    X.table a s u y ∈ cyclicSpace ρ (cellCharge hS D hc g v) := by
  unfold table
  split
  · rename_i h
    have he : (X.cut (⟨a-1,by omega⟩,s-1) u).T = ρ (A.row ((⟨a-1,by omega⟩,s-1),u)) :=
      (A.action ((⟨a-1,by omega⟩,s-1),u)).symm
    rw [he]
    exact cyclicSpace_invariant _ _ _ _ hy
  · exact hy

lemma phase_unit (i : RowIndex d) (x : ℝ) (w : Ω) : ‖(RowFamily.extend A Dt i).F w x‖ = 1 :=
  PhaseEnergy.real_unit ((RowFamily.extend A Dt i).phase w) x

lemma prod_unit (S : Finset (RowIndex d)) (x : ℝ) (w : Ω) :
    ‖∏ j ∈ S, (RowFamily.extend A Dt j).F w x‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => phase_unit X hv A Dt j x w

lemma square_measurable (i : RowIndex d) (x : ℝ) :
    Measurable fun w => conj ((RowFamily.extend A Dt i).F w x) ^ 2 :=
  (Complex.continuous_conj.measurable.comp
    ((RowFamily.extend A Dt i).measurable_value x)).pow_const 2

lemma square_unit (i : RowIndex d) (x : ℝ) (w : Ω) :
    ‖conj ((RowFamily.extend A Dt i).F w x) ^ 2‖ ≤ 1 := by
  rw [norm_pow,Complex.norm_conj,phase_unit X hv A Dt i x w,one_pow]

/-- The pair at aperture `t`, tested against an event, is the imaginary part of an overlap. -/
lemma paired_inner (he : ‖cellCharge hS D hc g v‖ = 1) (Y : DoubleRows hS D (registers F) hc g v)
    {ψ : Ω → NNReal} (hψ : Measurable ψ) (hψ₁ : ∀ w, ψ w ≤ 1) (Z : Profile.Cut.Jet.Test Ω) (i : RowIndex d) (x : ℝ)
    {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) {a : g.form.H}
    (ha : coeff Dt a =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
      fun w => ((ψ w : ℝ) : ℂ) * ((Z.z w : ℂ) * (RowFamily.extend A Dt i).F w x ^ 2)) :
    PhaseEnergy.paired ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => ψ w)) Z
        (RowFamily.extend A Dt i).F t x =
      (⟪a,double Y i (Profile.Cut.Jet.Strip.edge x (t/2))⟫_ℂ).im := by
  set P := RowFamily.extend A Dt i
  have hz := edge_strip x h₀ h₁
  obtain ⟨hm,hy⟩ := (X.paired hv Y).identify A Dt he i hz
  have ha' : coeff Dt a =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
      fun w => ((ψ w : ℝ) : ℂ) * ((Z.z w : ℂ) * conj (conj (P.F w x) ^ 2)) := by
    refine ha.trans (Eventually.of_forall fun w => ?_)
    simp only [map_pow,Complex.conj_conj]
  have key := entry_inner he Dt hψ hψ₁ Z (square_measurable X hv A Dt i x) (square_unit X hv A Dt i x)
    (P.pair_measurable _) (fun w => (P.pair_unit hz w).le) hm ha' hy
  rw [← key]
  unfold PhaseEnergy.paired RowSum.entry
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hc : conj (Profile.Cut.Jet.Strip.edge x (t/2)) = Profile.Cut.Jet.Strip.edge x (-t/2) := by
    simp only [Profile.Cut.Jet.Strip.edge,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast; ring
  change Z.z w * (PhaseEnergy.conjugatePair (P.F w) t x).im =
    Z.z w * (conj (P.F w x) ^ 2 * P.pair (Profile.Cut.Jet.Strip.edge x (t/2)) w).im
  rw [PhaseEnergy.conjugatePair,Joint.Continuation.pair,hc,mul_comm (P.F w _)]

/-- A product of real rows, tested against an event, is the imaginary part of an overlap. -/
lemma coupled_inner (he : ‖cellCharge hS D hc g v‖ = 1) {ψ : Ω → NNReal} (hψ : Measurable ψ) (hψ₁ : ∀ w, ψ w ≤ 1)
    (Z : Profile.Cut.Jet.Test Ω) (i : RowIndex d) (x : ℝ) {a c : g.form.H}
    (ha : coeff Dt a =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
      fun w => ((ψ w : ℝ) : ℂ) * ((Z.z w : ℂ) * (RowFamily.extend A Dt i).F w x ^ 2))
    (S : Finset (RowIndex d)) (hcm : c ∈ cyclicSpace ρ (cellCharge hS D hc g v))
    (hcφ : coeff Dt c =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
      fun w => ∏ j ∈ S, (RowFamily.extend A Dt j).F w x) :
    RowSum.coupled ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => ψ w)) Z
        (RowSum.atReal (fun j => (RowFamily.extend A Dt j).F) x i)
        (RowSum.atReal (fun j => (RowFamily.extend A Dt j).F) x) S = (⟪a,c⟫_ℂ).im := by
  have ha' : coeff Dt a =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
      fun w => ((ψ w : ℝ) : ℂ) * ((Z.z w : ℂ) * conj (conj ((RowFamily.extend A Dt i).F w x) ^ 2)) := by
    refine ha.trans (Eventually.of_forall fun w => ?_)
    simp only [map_pow,Complex.conj_conj]
  have hφ : Measurable fun w => ∏ j ∈ S, (RowFamily.extend A Dt j).F w x :=
    Finset.measurable_prod _ fun j _ => (RowFamily.extend A Dt j).measurable_value x
  exact entry_inner he Dt hψ hψ₁ Z (square_measurable X hv A Dt i x) (square_unit X hv A Dt i x) hφ
    (fun w => (prod_unit X hv A Dt S x w).le) hcm ha' hcφ


lemma coeff_vertical (i : RowIndex d) (x : ℝ) :
    ∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v), coeff Dt (X.table i.1.val (i.2+1) x
      (X.table (i.1.val+2) (i.2+1) x (cellCharge hS D hc g v))) w =
      ∏ j ∈ Fusion.V i, (RowFamily.extend A Dt j).F w x := by
  filter_upwards [X.coeff_table hv A Dt (i.1.val+2) (i.2+1) x (cellCharge hS D hc g v),
    X.coeff_table hv A Dt i.1.val (i.2+1) x
      (X.table (i.1.val+2) (i.2+1) x (cellCharge hS D hc g v)),coeff_charge Dt] with w h₁ h₂ h₃
  rw [h₂,h₁,h₃,mul_one,vertical_table]

lemma coeff_horizontal (i : RowIndex d) (x : ℝ) :
    ∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v), coeff Dt (X.table (i.1.val+1) i.2 x
      (X.table (i.1.val+1) (i.2+2) x (cellCharge hS D hc g v))) w =
      ∏ j ∈ Fusion.H i, (RowFamily.extend A Dt j).F w x := by
  filter_upwards [X.coeff_table hv A Dt (i.1.val+1) (i.2+2) x (cellCharge hS D hc g v),
    X.coeff_table hv A Dt (i.1.val+1) i.2 x
      (X.table (i.1.val+1) (i.2+2) x (cellCharge hS D hc g v)),coeff_charge Dt] with w h₁ h₂ h₃
  rw [h₂,h₁,h₃,mul_one,horizontal_table]

/-- When the weight of the vertical channel is the fusion weight, the discrepancy at one row and
rapidity is the distance of the pair from the fused vector, tested against the event. -/
theorem discrepancy_eq (he : ‖cellCharge hS D hc g v‖ = 1)
    (Y : DoubleRows hS D (registers F) hc g v) {ψ : Ω → NNReal} (hψ : Measurable ψ) (hψ₁ : ∀ w, ψ w ≤ 1)
    (Z : Profile.Cut.Jet.Test Ω) {P W : Fusion.Family d} {r : ℕ} (i : RowIndex d) (x : ℝ) {t : ℝ}
    (h₀ : 0 < t) (h₁ : t < 1) {a : g.form.H}
    (ha : coeff Dt a =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
      fun w => ((ψ w : ℝ) : ℂ) * ((Z.z w : ℂ) * (RowFamily.extend A Dt i).F w x ^ 2))
    (hP : (RowSum.v P W r i x : ℂ) = fusionWeight F hc i x * RowSum.g W r i x) :
    RowSum.discrepancy ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => ψ w)) Z
        (fun j => (RowFamily.extend A Dt j).F) P W r t i x =
      RowSum.g W r i x * (⟪a,double Y i (Profile.Cut.Jet.Strip.edge x (t/2))⟫_ℂ -
        ⟪a,X.fused i x⟫_ℂ).im := by
  have he0 : cellCharge hS D hc g v ∈ cyclicSpace ρ (cellCharge hS D hc g v) :=
    cyclicSpace_generator ρ _
  have hV := X.coupled_inner hv A Dt he hψ hψ₁ Z i x ha (Fusion.V i)
    (X.table_mem hv A i.1.val (i.2+1) x (X.table_mem hv A (i.1.val+2) (i.2+1) x he0))
    (X.coeff_vertical hv A Dt i x)
  have hH := X.coupled_inner hv A Dt he hψ hψ₁ Z i x ha (Fusion.H i)
    (X.table_mem hv A (i.1.val+1) i.2 x (X.table_mem hv A (i.1.val+1) (i.2+2) x he0))
    (X.coeff_horizontal hv A Dt i x)
  have hp := X.paired_inner hv A Dt he Y hψ hψ₁ Z i x h₀ h₁ ha
  obtain ⟨q,-,-,hq⟩ := fusionWeight_real (F:=F) (hc:=hc) i x
  have hf : ⟪a,X.fused i x⟫_ℂ = (q:ℂ) * ⟪a,X.table i.1.val (i.2+1) x
      (X.table (i.1.val+2) (i.2+1) x (cellCharge hS D hc g v))⟫_ℂ +
      (1 - (q:ℂ)) * ⟪a,X.table (i.1.val+1) i.2 x
        (X.table (i.1.val+1) (i.2+2) x (cellCharge hS D hc g v))⟫_ℂ := by
    rw [fused,inner_add_right,inner_smul_right,inner_smul_right,hq]
  have hvq : RowSum.v P W r i x = q * RowSum.g W r i x := by
    rw [hq] at hP; exact_mod_cast hP
  have hhv := RowSum.weights_add P W r i x
  unfold RowSum.discrepancy RowSum.combined
  rw [hp,hV,hH,Complex.sub_im,hf,Complex.add_im,Complex.im_ofReal_mul,
    show (1 - (q:ℂ)) = ((1-q:ℝ):ℂ) by push_cast; ring,Complex.im_ofReal_mul]
  have hh : RowSum.h P W r i x = (1-q) * RowSum.g W r i x := by linarith
  rw [hh,hvq]
  ring

end Rows

end Spectral

end Kpz.ThermalPressure.Kernel
