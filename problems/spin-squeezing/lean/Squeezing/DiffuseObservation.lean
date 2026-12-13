module

public import Squeezing.DiffuseResponse
public import Squeezing.VelocityPointerState
public import Squeezing.WardPreparedMean

@[expose] public section

/-!
# Observables in the evolved product state
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}

variable {ι : Type*} [Fintype ι]

def signal (H : Op N) (p t : ℝ) (A : Op N) := mean (state N p 0) (translate H A t)
def amplitude (H : Op N) (p t : ℝ) (A : Op N) := prepared (state N p 0) (translate H A t)

theorem amp_pos (H : Op N) (p t : ℝ) (A : Op N) : 0 ≤ amplitude H p t A :=
  prepared_nonneg

theorem translate_sum (H : Op N) (f : ι → Op N) (t : ℝ) :
    translate H (∑ i, f i) t = ∑ i, translate H (f i) t := by
  simp only [translate,Finset.mul_sum,Finset.sum_mul]

theorem translate_add (H A B : Op N) (t : ℝ) :
    translate H (A+B) t = translate H A t + translate H B t := by
  simp only [translate,mul_add,add_mul]

theorem signal_scale (H : Op N) (p t : ℝ) (A : Op N) (z : ℝ) :
    signal H p t ((z:ℂ) • A) = z * signal H p t A := by
  rw [signal,translate_smul,mean_scale,signal]

theorem signal_sum (H : Op N) (p t : ℝ) (f : ι → Op N) :
    signal H p t (∑ i, f i) = ∑ i, signal H p t (f i) := by
  simp only [signal,translate_sum,Pointer.mean_sum]

theorem signal_add (H : Op N) (p t : ℝ) (A B : Op N) :
    signal H p t (A+B) = signal H p t A + signal H p t B := by
  simp only [signal,translate_add,mean_add]

theorem signal_sub (H : Op N) (p t : ℝ) (A B : Op N) :
    signal H p t (A-B) = signal H p t A - signal H p t B := by
  simp only [signal,translate_sub,mean_sub]

theorem signal_one (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    signal H p t 1 = 1 := by
  rw [signal,translate_one h,mean_one (product_density _ hp hu).trace]

theorem amp_sum (hp : 0 ≤ p) (hu : p ≤ 1) (H : Op N) (t : ℝ) (f : ι → Op N) :
    amplitude H p t (∑ i, f i) ≤ ∑ i, amplitude H p t (f i) := by
  classical
  have he := (product_density N hp hu).positive
  suffices hk : ∀ s : Finset ι, prepared (state N p 0) (∑ i ∈ s, translate H (f i) t) ≤
      ∑ i ∈ s, prepared (state N p 0) (translate H (f i) t) by
    rw [amplitude,translate_sum]
    exact hk _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨V,_,hc⟩ := prepared_factor he
    rw [Finset.sum_empty,Finset.sum_empty,hc,zero_mul,hs_columns
      (EuclideanSpace.basisFun (Config N) ℂ)]
    exact le_of_eq (norm_zero (E:=PiLp 2 (fun _ : Config N => Space N)))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (prepared_add he).trans (add_le_add le_rfl ih)

theorem amp_add (hp : 0 ≤ p) (hu : p ≤ 1) (H : Op N) (t : ℝ) (A B : Op N) :
    amplitude H p t (A+B) ≤ amplitude H p t A + amplitude H p t B := by
  rw [amplitude,translate_add]
  exact prepared_add (product_density N hp hu).positive

theorem amp_scale (hp : 0 ≤ p) (hu : p ≤ 1) (H : Op N) (t : ℝ) (A : Op N) (z : ℂ) :
    amplitude H p t (z • A) = ‖z‖ * amplitude H p t A := by
  rw [amplitude,translate_smul,prepared_smul (product_density N hp hu).positive,amplitude]

theorem amp_bound (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1)
    (t : ℝ) (A : Op N) : amplitude H p t A ≤ ‖A‖ :=
  (prepared_le_norm (product_density N hp hu).positive
    (product_density N hp hu).trace).trans (translate_norm h)

theorem amp_mul (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1)
    (t : ℝ) (A B : Op N) : amplitude H p t (A*B) ≤ ‖A‖*amplitude H p t B := by
  rw [amplitude,translate_mul h,←isometry h A t]
  exact prepared_mul (product_density N hp hu).positive

theorem amp_poincare (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : A.toLinearMap.IsSymmetric) (hz : signal H p t A = 0) :
    amplitude H p t A ≤ len (fun i => amplitude H p t (ad (back H (probe i) t) A)) := by
  have ht := poincare hp hu (translate_symmetric (H:=H) (t:=t) ha)
  change _ - signal H p t A^2 ≤ _ at ht
  rw [hz,zero_pow (by norm_num : 2 ≠ 0),sub_zero] at ht
  rw [←sq_le_sq₀ (amp_pos _ _ _ _) (len_pos _),len_sq,Fintype.sum_prod_type]
  simp only [amplitude,translated h,back,inverse h,Fintype.sum_bool,probe,direction,ite_true,
    Bool.false_eq_true,ite_false]
  exact ht

end Squeezing.DiffuseSpin
