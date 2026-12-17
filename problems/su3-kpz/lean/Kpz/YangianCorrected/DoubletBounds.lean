import Kpz.YangianCorrected.Doublet
import Kpz.YangianCorrected.PhysicalSeries

/-!
# Singlet identity of the physical doublet

Returning from doubled parameters to the usual rapidity scales the
coefficient of degree n by 2⁻ⁿ. The adjugate determinant then gives
the singlet recursion with one unit of spectral shift.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
namespace Fundamental
open Axis
attribute [local instance 100] LieRing.ofAssociativeRing
variable {α : Type} [Fintype α] [DecidableEq α]

def flatten : Block (Mat α) →ₐ[ℂ] PairM α (Fin 2) where
  toFun X := Matrix.of fun i j => X i.2 j.2 i.1 j.1
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  map_mul' X Y := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.of_apply,Fintype.sum_prod_type]
    rw [sum_comm]
  commutes' z := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply,h]

theorem flatten_entry (i k : Fin 2) (X : Block (Mat α)) : entry i k (flatten X) = X i k := rfl

theorem flatten_adjoint (X : Block (Mat α)) : flatten (Xᴴ) = (flatten X)ᴴ := rfl

theorem flatten_scalar (X : Mat α) : flatten (scalar X) = auxHom α _ X := by
  ext ⟨a,i⟩ ⟨b,k⟩
  change scalar X i k a b = _
  fin_cases i <;> fin_cases k <;> simp [auxHom_apply,scalar]

def physical (M : ℕ → Block (Mat α)) : ℕ → PairM α (Fin 2) := flatten ∘ dilate (2:ℂ)⁻¹ M

def singlet (X : Block (Mat α)) : Block (Mat α) →ₗ[ℂ] Mat α where
  toFun Y := (2:ℂ)⁻¹ • tr (X * sharp Y)
  map_add' Y Z := by rw [sharp_add,mul_add,tr_add,smul_add]
  map_smul' z Y := by
    have he (M : Block (Mat α)) : tr (z • M) = z • tr M := by simp [tr,smul_add]
    rw [sharp_smul,mul_smul_comm,he,smul_comm]
    rfl

theorem singlet_flatten (X Y : Block (Mat α)) :
    Doublet.singlet (flatten X) (flatten Y) = singlet X Y := by
  simp only [Doublet.singlet,flatten_entry,singlet,LinearMap.coe_mk,AddHom.coe_mk,
    tr,sharp_apply,Matrix.mul_apply,Fin.sum_univ_two]
  congr 1
  simp
  abel

theorem shift_finite (M : ℕ → Block (Mat α)) (z : ℂ) {r n : ℕ} (hr : r < n) :
    shift z M (n-r) = ∑ k ∈ range (n+1),
      ((Doublet.kernel n r k:ℂ) * z^(n-r-k)) • M k := by
  have ha : n-r = n-r-1+1 := by omega
  let p := n-r-1
  rw [ha,shift]
  symm
  have hs : range (p+1+1) ⊆ range (n+1) := range_mono (by unfold p; omega)
  rw [← sum_subset hs (fun k _ hk => by
    have h : ¬ (1 ≤ k ∧ r+k ≤ n) := by simp only [mem_range] at hk; unfold p at hk; omega
    simp [Doublet.kernel,h]),sum_range_succ']
  have hk0 : Doublet.kernel n r 0 = 0 := by simp [Doublet.kernel]
  rw [hk0,Nat.cast_zero,zero_mul,zero_smul,add_zero]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  unfold p at *
  rw [Doublet.kernel,ite_eq_left (by omega : 1 ≤ k+1 ∧ r+(k+1) ≤ n),Nat.add_sub_cancel,
    Nat.succ_sub_succ_eq_sub]

variable {M : ℕ → Block (Mat α)} {q j : Triple (Mat α)}

theorem physical_zero (h : M 0 = 1) : physical M 0 = 1 := by
  simp [physical,dilate,h]

theorem Solution.scaled_det (hm : Solution q j M) :
    let L := dilate (2:ℂ)⁻¹ M
    convolution L (fun n => sharp (shift (-1) L n)) = delta _ := by
  have he : dilate (2:ℂ)⁻¹ (dual M) =
      fun n => sharp (shift (-1) (dilate (2:ℂ)⁻¹ M) n) := by
    funext i
    change (2:ℂ)⁻¹^i • sharp (shift (-2) M i) = _
    rw [← sharp_smul]
    change sharp (dilate (2:ℂ)⁻¹ (shift (-2) M) i) = _
    rw [dilate_shift,show (2:ℂ)⁻¹ * -2 = -1 by norm_num]
  funext n
  rw [← he,← dilate_product,show convolution M (dual M) = delta _ from funext hm.normalized,
    dilate_delta]

theorem Solution.physical_det (hm : Solution q j M) :
    Doublet.Determinant (-1) (physical M) := by
  intro n hn
  let L := dilate (2:ℂ)⁻¹ M
  have hdet : convolution L (fun n => sharp (shift (-1) L n)) n = 0 := by
    rw [show convolution L (fun n => sharp (shift (-1) L n)) = delta _ from hm.scaled_det]
    cases n with
    | zero => omega
    | succ n => rfl
  have ht : ∑ r ∈ range (n+1), singlet (L r) (shift (-1) L (n-r)) = 0 := by
    have he := congrArg (fun X : Block (Mat α) => (2:ℂ)⁻¹ • tr X) hdet
    simpa only [convolution,tr,Matrix.sum_apply,← sum_add_distrib,smul_sum,Matrix.zero_apply,
      add_zero,smul_zero,singlet,LinearMap.coe_mk,AddHom.coe_mk] using he
  rw [sum_range_succ,Nat.sub_self,shift,add_comm] at ht
  refine Eq.trans ?_ ht
  simp only [Doublet.term,physical,Function.comp_apply,singlet_flatten,L]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [shift_finite _ _ (mem_range.mp hr),map_sum]
  simp only [map_smul]

def direction (i k : Fin 2) := if i=k then h else if i=0 then e else f

def weight (i k : Fin 2) : ℂ := if i=k then (if i=0 then (2:ℂ)⁻¹ else -(2:ℂ)⁻¹) else 1

def coefficientAction (X : Triple (Block (Mat α))) (i k : Fin 2) :=
  ((weight i k) * (2:ℂ)⁻¹) • flatten (X (direction i k))

theorem unit_spin (i k : Fin 2) :
    siteHom α (Fin 2) (eu i k) =
      weight i k • flatten (T (direction i k)) +
        (if i=k then (2:ℂ)⁻¹ else 0) • (1 : PairM α (Fin 2)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have hf (X : Block (Mat α)) : flatten X (a,b) (c,d) = X b d a c := rfl
  rw [siteHom_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,hf]
  fin_cases i <;> fin_cases k <;> fin_cases b <;> fin_cases d <;> by_cases ht : a=c <;>
    norm_num [direction,weight,T,Matrix.one_apply,eu_apply,ht]

theorem Intertwiner.scaled_error (hm : Intertwiner q j M) (n : ℕ) (a : Axis) :
    flatten (T a) * physical M (n+1) - physical M (n+1) * flatten (T a) =
      (2:ℂ)⁻¹ • (physical M n * flatten (minus q j a) -
        flatten (plus q j a) * physical M n) := by
  have he := congrFun (hm.intertwines (n+1)) a
  have hh : T a * M (n+1) - M (n+1) * T a = M n * minus q j a - plus q j a * M n := by
    simp only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,lag] at he
    linear_combination (norm := abel) he
  simp only [physical,Function.comp_apply,dilate,map_smul,mul_smul_comm,smul_mul_assoc,
    ← smul_sub,← map_mul,← map_sub,hh,smul_smul,pow_succ]
  rw [mul_comm ((2:ℂ)⁻¹ ^ n)]

theorem Intertwiner.physical_eq (hm : Intertwiner q j M) :
    Doublet.Intertwines (physical M) (coefficientAction (minus q j)) (coefficientAction (plus q j)) := by
  intro n hn i k
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one,unit_spin,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,mul_one,one_mul,add_sub_add_right_eq_sub,← smul_sub,
    hm.scaled_error]
  simp only [coefficientAction,smul_smul,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem Solution.bound [Nonempty α] (hm : Solution q j M) {K R D : ℝ} (hR : 1 ≤ R)
    (hD : 1 ≤ D) (hK : 4*K ≤ D)
    (ha : ∀ i k, ‖coefficientAction (minus q j) i k - coefficientAction (plus q j) i k‖ ≤ K)
    (hb : ∀ i k, ‖coefficientAction (minus q j) i k‖ +
      ‖coefficientAction (plus q j) i k‖ ≤ K*R) :
    ∀ n, ‖physical M n‖ ≤ Doublet.majorant D R n :=
  Doublet.coefficient_bound (by simp : ‖(-1:ℂ)‖ ≤ 1)
    (physical_zero hm.base) hm.toIntertwiner.physical_eq hm.physical_det hR hD hK ha hb

end Fundamental
end Kpz.Yangian.Corrected
