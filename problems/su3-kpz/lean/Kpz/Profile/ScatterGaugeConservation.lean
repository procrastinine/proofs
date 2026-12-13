import Kpz.Profile.ScatterGaugeHomogeneous
import Kpz.Profile.ScatterBlock
import Kpz.Profile.ScatterCharge

/-!
# Conservation of charge in each reordered list

The term linear in the spectral parameter of a homogeneous product
is the sum of its individual generators. Consequently any reordering
of a suffix leaves its total charge unchanged.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] {a : ι → RowLabel}
  {L M A B X Y S Z : List ι} {q : Matrix d d ℂ}
  {ν : ι → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {T V : (ι → Plane d) → ι → Plane d}

def generatorSum (a : ι → RowLabel) (L : List ι) (p : ι → Plane d) :=
  (L.map fun i => (a i).factor (p i).val 0).sum

lemma linear_term (a : ι → RowLabel) (L : List ι) (p : ι → Plane d) :
    HasDerivAt (batch a L p 1) (generatorSum a L p) 0 := by
  induction L with
  | nil => exact hasDerivAt_const 0 1
  | cons i L ih =>
    have hf : HasDerivAt (pencil (a i) (p i) 1) ((a i).factor (p i).val 0) 0 := by
      have h := ((hasDerivAt_id' (0:ℂ)).smul_const ((a i).factor (p i).val 0)).const_add
        ((1:ℂ) • (1:Matrix d d ℂ))
      rw [one_smul (ℂ) ((a i).factor (p i).val 0)] at h
      exact h
    have hm := hf.mul ih
    rw [batch_zero,one_pow,one_smul,pencil,one_smul,zero_smul,add_zero,
      Matrix.mul_one,Matrix.one_mul] at hm
    exact hm

lemma charge_generator (ht : trace q = 0) (a : ι → RowLabel) (L : List ι)
    (p : ι → Plane d) :
    charge a q L p = (trace (q * generatorSum a L p)).im := by
  induction L with
  | nil => simp [charge,generatorSum]
  | cons i L ih =>
    change (a i).r * (trace (q * (p i).val)).re + charge a q L p =
      (trace (q * ((a i).factor (p i).val 0 + generatorSum a L p))).im
    rw [ih,Matrix.mul_add,trace_add,Complex.add_im]
    simp only [RowLabel.factor,RowLabel.root_gap,Matrix.mul_add,Matrix.mul_smul,
      Matrix.mul_one,trace_add,trace_smul,ht,smul_eq_mul]
    simp [Complex.mul_im]

theorem conserve_charge (h : Reorders a L M T) (ht : trace q = 0) (p : ι → Plane d) :
    charge a q M (T p) = charge a q L p := by
  have he : batch a M (T p) 1 = batch a L p 1 := funext (batch_reorder h p 1)
  have hd := linear_term a M (T p)
  rw [he] at hd
  rw [charge_generator ht,charge_generator ht,hd.unique (linear_term _ _ _)]

lemma charge_append (a : ι → RowLabel) (q : Matrix d d ℂ) (L M : List ι)
    (p : ι → Plane d) :
    charge a q (L ++ M) p = charge a q L p + charge a q M p := by
  simp [charge]

lemma charge_congr {p r : ι → Plane d} (h : ∀ i ∈ L, p i = r i) :
    charge a q L p = charge a q L r := by
  unfold charge
  congr 1
  exact List.map_congr_left fun i hi => by rw [Scatter.coord,Scatter.coord,h i hi]

lemma suffix_fixed (h : Reorders a L M T) (hs : Separated a (L ++ S)) (p : ι → Plane d)
    (i : ι) (hi : i ∈ S) : T p i = p i :=
  h.fixed p i (fun hik => (List.pairwise_append.mp hs).2.2 i hik i hi rfl)

lemma with_suffix (h : Reorders a L M T) (hs : Separated a (L ++ S)) :
    Reorders a (L ++ S) (M ++ S) T := by
  refine ⟨h.perm.append_right _,fun p i hi => h.fixed p i
    (fun hl => hi (List.mem_append_left _ hl)),?_⟩
  intro p z
  rw [product_append,product_append,h.factors,product_congr _ (suffix_fixed h hs p)]

end Kpz.Profile.Gauge
