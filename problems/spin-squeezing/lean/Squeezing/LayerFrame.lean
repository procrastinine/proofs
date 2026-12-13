module

public import Squeezing.LayerPair
public import Squeezing.SpectrumMatrix

@[expose] public section

/-!
# The actual equilibrium transitions of the two layers

The measured raising operator preserves the hidden computational
configuration and the measured Casimir. Its squared matrix elements
have explicit row and column sums. This constructs the spectral
data directly from the full Hamiltonian.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open ChainOperators Exchange HybridCasimir QuarticThermal.Spectator RotationSpectrum
open scoped InnerProductSpace

variable {n : ℕ} {κ α J m r : ℝ}

def raise (n : ℕ) := jx (2*n) + Complex.I • transverse (2*n) 1 0

def amplitude (n : ℕ) (m : ℝ) :=
  ((1/(m*volume n):ℝ):ℂ) • Layer.measured (2*n) (raise n)

def entries (n : ℕ) : Axial.Entries (ι:=Index n) radial axial intensity :=
  (Axial.spin_ladder (2*n)).entries (levels n).B (levels n).E (levels n).m (levels n).r
    (Rotational.total_spin _).symmetric
    ((Rotational.total_spin _).x.add_right
      (HybridQuench.commute_scalar (Rotational.total_spin _).y.symm _).symm)
    (levels n).hE (levels n).hm (levels n).hr

theorem raises (n : ℕ) (m : ℝ) :
    Q (2*n) (2*n)*amplitude n m - amplitude n m*Q (2*n) (2*n) = amplitude n m := by
  apply ContinuousLinearMap.ext
  intro v
  apply slice_ext
  intro x
  simp only [amplitude,sub_apply,mul_apply_eq_comp,map_sub,smul_apply,map_smul,slice_Q,slice_measured]
  rw [←smul_sub]
  exact congrArg (_ • ·) (DFunLike.congr_fun (Axial.spin_ladder (2*n)).raise (slice _ x v))

theorem charge_eigen (i : Joint n) :
    Q (2*n) (2*n) (basis n i) = (axial i.1:ℂ) • basis n i := by
  rw [basis,jointBasis_apply,Q_eigen _ ((levels n).hm _)]
  rfl

namespace Form

variable (F : Form)

theorem conserved (n : ℕ) (J κ : ℝ) : Commute (F.H n J κ) (Q (2*n) (2*n)) := by
  unfold Commute SemiconjBy
  apply ContinuousLinearMap.ext
  intro v
  apply slice_ext
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,H,slice_Q,
    slice_block,slice_block,slice_Q]
  unfold sector
  exact DFunLike.congr_fun ((magnet_rotational n J).z.add_left
    (Rotational.commute_profile (Commute.refl _) _).symm).eq _

def system (n : ℕ) (J κ m : ℝ) : Magnet (2*n+2*n) where
  H := F.H n J κ
  Q := Q (2*n) (2*n)
  A := amplitude n m
  hH := F.symmetric _ _ _
  hQ := block_symmetric fun _ => (Axial.spin_ladder _).symmetric
  conserved := F.conserved _ _ _
  raises := raises _ _

abbrev frame (n : ℕ) (J κ m : ℝ) : (F.system n J κ m).Frame where
  ι := Joint n
  finite := inferInstance
  B := basis n
  E := F.level n J κ
  charge i := axial i.1
  hE := F.eigen n J κ
  hq := charge_eigen

abbrev data (hn : 0 < n) (J κ m : ℝ) (hα : 0 < α) (hr : 0 < r) : Gibbs r (step n) :=
  (F.frame n J κ m).data hα hr (step_pos hn)

theorem strength (J κ m : ℝ) (i j : Joint n) :
    (F.frame n J κ m).strength i j =
    if i.2 = j.2 then (entries n).a i.1 j.1/(m*volume n)^2 else 0 := by
  change ‖⟪basis n j,amplitude n m (basis n i)⟫_ℂ‖^2 = _
  rw [amplitude,smul_apply,inner_smul_right,basis,jointBasis_apply,jointBasis_apply,
    Layer.measured,block_tensor,tensor_inner,EuclideanSpace.inner_single_left]
  by_cases h : i.2 = j.2
  · rw [ite_eq_left h,h]
    rw [show (starRingEnd ℂ) 1 * EuclideanSpace.single j.2 (1:ℂ) j.2 = 1 by simp,
      mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    change (1/(m*volume n))^2 * (entries n).a i.1 j.1 = _
    rw [div_pow,one_pow,one_div,inv_mul_eq_div]
  · simp [h,Ne.symm h]

theorem support {i j : Joint n} (h : (F.frame n J κ m).strength i j ≠ 0) :
    i.2 = j.2 ∧ radial j.1 = radial i.1 ∧ axial j.1 = axial i.1 + 1 := by
  rw [strength] at h
  split_ifs at h with he
  · obtain ⟨hr,hq,_⟩ := (entries n).jump i.1 j.1 (fun hz => h (by rw [hz,zero_div]))
    exact ⟨he,hr,hq⟩
  exact False.elim (h rfl)

theorem row (hn : 0 < n) (J κ m : ℝ) (hα : 0 < α) (hr : 0 < r) (i : Joint n) :
    (F.data hn J κ m hα hr).row i = intensity i.1/(m*volume n)^2 := by
  change (∑ j : Joint n, (F.frame n J κ m).strength i j) = _
  rw [Fintype.sum_prod_type]
  simp only [strength,Finset.sum_ite_eq,Finset.mem_univ,ite_true,←Finset.sum_div,
    (entries n).row]

theorem col (hn : 0 < n) (J κ m : ℝ) (hα : 0 < α) (hr : 0 < r) (j : Joint n) :
    (F.data hn J κ m hα hr).col j = (intensity j.1+2*axial j.1)/(m*volume n)^2 := by
  change (∑ i : Joint n, (F.frame n J κ m).strength i j) = _
  rw [Fintype.sum_prod_type]
  simp only [strength,Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.sum_div,
    (entries n).col]

theorem probability_data (hn : 0 < n) (J κ m : ℝ) (hα : 0 < α) (hr : 0 < r)
    (i : Joint n) : (F.data hn J κ m hα hr).p i = F.probability n J κ α i := rfl

def forward (α r : ℝ) (i : Joint n) :=
  α/r*(F.dq (q i.1) (Dimer.ell i.2)+F.a*step n/2)

def reverse (α r : ℝ) (i : Joint n) :=
  α/r*(F.dq (q i.1) (Dimer.ell i.2)-F.a*step n/2)

theorem gap (hn : 0 < n) (hα : 0 < α) (hr : 0 < r)
    (i j : Joint n) (h : (F.frame n J κ m).strength i j ≠ 0) :
    (F.data hn J κ m hα hr).z i j = F.forward α r i ∧
    (F.data hn J κ m hα hr).z i j = F.reverse α r j := by
  obtain ⟨he,hR,hq⟩ := F.support h
  have ht : q j.1 = q i.1 + step n := by rw [q,q,hq]; ring
  have hs := step_pos hn
  change α/(r*step n)*(F.level n J κ j - F.level n J κ i) = _ ∧
    α/(r*step n)*(F.level n J κ j - F.level n J κ i) = _
  rw [level,level,hR,forward,reverse,ht,←he,value,value,dq,dq]
  constructor <;> field_simp <;> ring

end Form
end Squeezing.Layer.Thermal
