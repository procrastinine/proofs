import Kpz.ThermalCorrected.ShortTransfer
import Kpz.YangianCorrected.VectorScalar
import Kpz.ThermalVertex.Cost

/-!
# Scalar transfer through a complete spin-invariant block

Conservation lets us take the physical expectation first. The result
is a vector on an irreducible spin and hence a scalar times this spin.
This conclusion holds on the entire complex disc.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m l n s p L : ℕ}
open Cartesian Conjugation

open Kpz.Yangian.Corrected.Symmetric.Rotation
open Metric Ring
variable [Nonempty α] {K b : ℝ} {z : ℂ}


open Kpz.CurrentBound Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder

variable {P : Mat α}

theorem register_floor (s : ℕ) : (s:ℝ)/4 ≤ ‖spin s 2‖ := by
  have he := (Kpz.ThermalVertex.norm_trace (spin s 2*spin s 2)).trans
    (norm_mul_le _ _)
  change ‖variance (ntrL (SymIdx 2 s)) (spin s)‖ ≤ _ at he
  have hv : (s:ℂ)*(s+2)/12 = ((s:ℝ)*(s+2)/12:ℝ) := by push_cast;rfl
  rw [register_variance,hv,Complex.norm_of_nonneg (by positivity)] at he
  nlinarith [norm_nonneg (spin s 2),Nat.cast_nonneg (α:=ℝ) s]

omit [Nonempty α] in
/-- An invariant density turns a vector of the total spin into a multiple
of the register spin. -/
theorem contract_vector {Y : Cartesian (Mat α)} {X : Cartesian (PairM (SymIdx 2 s) α)}
    (hs : 0 < s) (hv : Cartesian.Vector (jointAux α s + jointQ s Y) X)
    (hQ : ∀ i, Commute P (Y i)) :
    ∃ e : ℂ, ∀ i, contract P (X i) = e • spin s i := by
  have en (i) (Z : PairM (SymIdx 2 s) α) :
      contract P ⁅(jointAux α s + jointQ s Y) i,Z⁆ = ⁅spin s i,contract P Z⁆ :=
    contract_ad P Z (spin s i) (hQ i)
  obtain ⟨e,he⟩ := spin_vector_scalar hs (map_vector (contract P) en hv)
  exact ⟨e, fun i => congrFun he i⟩

omit [Nonempty α] in
theorem scalar_block {Y : Cartesian (Mat α)} {V : (PairM (SymIdx 2 s) α)ˣ}
    (hs : 0 < s) (hc : Conserves V (jointAux α s) (jointQ s Y))
    (hQ : ∀ i, Commute P (Y i)) :
    ∃ e : ℂ, ∀ i, contract P (act V (jointAux α s) i) = e • spin s i := by
  let Z := jointAux α s + jointQ s Y
  have he (i) (X : Mat (SymIdx 2 s)) :
      auxHom _ α ⁅spin s i,X⁆ = ⁅Z i,auxHom _ α X⁆ := by
    rw [Ring.lie_def,map_sub,map_mul,map_mul]
    simp only [Z,jointAux,jointQ,Pi.add_apply,Function.comp_apply,Ring.lie_def,
      Matrix.add_mul,Matrix.mul_add,aux_site_comm]
    abel
  have va : Cartesian.Vector Z (jointAux α s) :=
    map_vector (auxHom _ α).toLinearMap he (Symmetric.vector s)
  have em (i) (X : PairM (SymIdx 2 s) α) : pull V ⁅Z i,X⁆ = ⁅Z i,pull V X⁆ := by
    have hi : pull V (Z i) = Z i := congrFun hc i
    rw [pull_bracket,hi]
  exact contract_vector hs (map_vector (pull V) em va) hQ

theorem scalar_sweep (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (h : F.Tested t r) (hs : 0 < s) (o : ℕ → ℕ) (hl : l ≤ n)
    (hQ : ∀ i, Commute P (Q F.S l n i)) (hz : ‖z‖ < b) :
    ∃ e : ℂ, contract P (sweepResponse U o l n z) = e • spin s 2 := by
  have hc := U.sweep_spin hb hz h o hl
  rw [F.field_eq] at hc
  obtain ⟨e,he⟩ := scalar_block hs hc hQ
  rw [sweep_value U hb hz o hl]
  exact ⟨e,he 2⟩

omit [Nonempty α] in
lemma density_bound (hp : 0 ≤ P) (hn : ntr P = 1) (X : Mat α) :
    ‖state P X‖ ≤ ‖X‖ := by
  have he := (contract_norm hp hn (siteHom Unit α X)).trans (norm_siteHom _ _)
  rwa [siteHom_apply,contract_tensor,norm_smul,norm_one,mul_one] at he

def symTest (P J : Mat α) : Mat α →ₗ[ℂ] ℂ :=
  (2:ℂ)⁻¹ • (state P).comp (LinearMap.mul ℂ _ J + LinearMap.mulRight ℂ J)

omit [Nonempty α] in
lemma symTest_bound (hp : 0 ≤ P) (hn : ntr P = 1) (J X : Mat α) :
    ‖symTest P J X‖ ≤ ‖J‖ * ‖X‖ := by
  change ‖(2:ℂ)⁻¹ • state P (J*X + X*J)‖ ≤ _
  rw [norm_smul,norm_inv,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((density_bound hp hn _).trans
    ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))))
    (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq (by ring)

theorem short_measurement (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (h : F.Tested t r) (hw : F.Windows t L K) (hs : 0 < s) (hp : 2 ≤ p)
    (o : ℕ → ℕ) (ho : ∀ j, o j+1 ≤ L) (hl : l ≤ n)
    (hP : 0 ≤ P) (hn : ntr P = 1) (hQ : ∀ i, Commute P (Q F.S l n i))
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b/2) (hz : ‖z‖ < a) :
    let M := traceBudget L K a (n-l)
    let Y := Q F.S l n
    let Z := F.corrected (F.retained t o) l n
    let B := sweepResponse U o l n z
    ∃ e : ℂ, contract P B = e • spin s 2 ∧
      ‖e - 1 + 4*variance (state P) Y * z^2/(s:ℂ)^2‖ ≤
        8*M/(s:ℝ)^2*(‖z‖/a)^3 ∧
      ∀ J : Mat α, ‖symTest P J (trL B) - prefactor s z * symTest P J (Y 2) -
          z^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*symTest P J (Z 2)‖ ≤
        ‖J‖ * (2*(M/s)*(‖z‖/a)^4) := by
  obtain ⟨e,he⟩ := scalar_sweep U hb h hs o hl hQ (by linarith)
  obtain ⟨h₁,h₂⟩ := short_transfer U hb h hw hs hp o ho hl hP hn hQ ha hab hz
  refine ⟨e,he,?_,fun J => ?_⟩
  · let v := variance (state P) (Q F.S l n)
    have eq : physicalLoss P U o l n z - z^2 • transferCoeff P (Q F.S l n) s =
        (e-1+4*v*z^2/(s:ℂ)^2) • spin s 2 := by
      rw [physicalLoss,he,transferCoeff,smul_smul,sub_eq_add_neg]
      rw [show e • spin s 2 - spin s 2 = (e-1) • spin s 2 by rw [sub_smul,one_smul],← neg_smul,← add_smul]
      unfold v
      congr 1
      ring
    rw [eq,norm_smul] at h₁
    have h₃ := (mul_le_mul_of_nonneg_left (register_floor s) (norm_nonneg _)).trans h₁
    exact ((le_div_iff₀ (by positivity : (0:ℝ) < s/4)).mpr h₃).trans_eq (by ring)
  · have he' := (symTest_bound hP hn J _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    rw [tracedLoss,currentCoeff,map_sub,map_sub,map_smul,smul_eq_mul,smul_smul,
      map_smul,smul_eq_mul] at he'
    exact he'

end Kpz.ThermalTransport.FiniteRow.SpinMoment

