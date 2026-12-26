import Kpz.ThermalCorrected.RowField
import Kpz.ThermalCorrected.ChainPattern
import Kpz.ThermalCorrected.IsotropicWave

/-!
# The current of the spin as a scalar block

The three components of a vector operator, written with the Pauli matrices, form a two by two block that commutes with the total spin of the doublet and the window.
The bond currents of the components of a conserved spin are such a vector. A single operator that commutes with the spin gives a second
example.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
open Fundamental Pencil Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

section Block
variable {ω : Type} [Fintype ω] [DecidableEq ω]

theorem pair_entry (S : Triple (Mat ω)) (X : Block (Mat ω)) (a : Axis) (i l : Fin 2) (x y : ω) :
    (Spin.pairSpin Fundamental.T S a*couple X) (i,x) (l,y) = ∑ k, (Fundamental.T a : Block ℂ) i k*X k l x y+(S a*X i l) x y ∧
    (couple X*Spin.pairSpin Fundamental.T S a) (i,x) (l,y) = ∑ k, X i k x y*(Fundamental.T a : Block ℂ) k l+(X i l*S a) x y := by
  constructor
  · rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Spin.pairSpin,Matrix.add_apply,kronecker_apply,add_mul,sum_add_distrib,Matrix.one_apply,couple,Matrix.of_apply]
    congr 1
    · exact sum_congr rfl fun k _ => by simp
    · rw [Matrix.mul_apply,sum_comm]
      exact sum_congr rfl fun z _ => by simp
  · rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Spin.pairSpin,Matrix.add_apply,kronecker_apply,mul_add,sum_add_distrib,Matrix.one_apply,couple,Matrix.of_apply]
    congr 1
    · exact sum_congr rfl fun k _ => by simp
    · rw [Matrix.mul_apply,sum_comm]
      exact sum_congr rfl fun z _ => by simp

/-- The condition for a scalar block in terms of its four operators. -/
theorem scalar_iff (S : Triple (Mat ω)) (X : Block (Mat ω)) : Scalar S X ↔
    ∀ a i l, ⁅S a,X i l⁆ = ∑ k, ((Fundamental.T a : Block ℂ) k l•X i k-(Fundamental.T a : Block ℂ) i k•X k l) := by
  have h (a : Axis) : Commute (Spin.pairSpin Fundamental.T S a) (couple X) ↔
      ∀ i l, ⁅S a,X i l⁆ = ∑ k, ((Fundamental.T a : Block ℂ) k l•X i k-(Fundamental.T a : Block ℂ) i k•X k l) := by
    constructor
    · intro h i l
      ext x y
      have h₁ := congrFun (congrFun h.eq (i,x)) (l,y)
      rw [(pair_entry S X a i l x y).1,(pair_entry S X a i l x y).2] at h₁
      rw [Ring.lie_def,Matrix.sub_apply,Matrix.sum_apply]
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sum_sub_distrib]
      simp only [mul_comm (X _ _ _ _)] at h₁
      linear_combination h₁
    · intro h
      ext ⟨i,x⟩ ⟨l,y⟩
      have h₁ := congrFun (congrFun (h i l) x) y
      rw [(pair_entry S X a i l x y).1,(pair_entry S X a i l x y).2]
      rw [Ring.lie_def,Matrix.sub_apply,Matrix.sum_apply] at h₁
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sum_sub_distrib] at h₁
      simp only [mul_comm (X _ _ _ _)]
      linear_combination h₁
  exact forall_congr' h

/-- An operator that commutes with the spin. -/
theorem scalar_single {S : Triple (Mat ω)} {X : Mat ω} (h : ∀ a, Commute (S a) X) : Scalar S (Fundamental.scalar X) := by
  rw [scalar_iff]
  intro a i l
  have h₁ := (h a).lie_eq
  cases a <;> fin_cases i <;> fin_cases l <;> simp [Fundamental.scalar,Fundamental.T,h₁,Fin.sum_univ_two]

/-- The components of a vector with the Pauli matrices. -/
theorem scalar_vector {q j : Cartesian (Mat ω)} (h : Cartesian.Vector q j) : Scalar (Cartesian.basis q) (Rotor.pauli j) := by
  rw [scalar_iff]
  intro a i l
  have hI (X : Mat ω) : Complex.I•Complex.I•X = -X := by rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  cases a <;> fin_cases i <;> fin_cases l <;>
    simp [Rotor.pauli,Cartesian.basis,Fundamental.T,Fin.sum_univ_two,add_lie,sub_lie,lie_add,lie_sub,smul_lie,lie_smul,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz,hI] <;> module

end Block
/-- The commutator of a vector with an operator that commutes with the spin is a vector. -/
theorem vector_bracket {A : Type*} [Ring A] [Algebra ℂ A] {q z : Cartesian A} (h : Cartesian.Vector q z) {H : A} (hH : ∀ a, ⁅q a,H⁆ = 0) (c : ℂ) :
    Cartesian.Vector q fun a => c•⁅H,z a⁆ := by
  have k (a b : Fin 3) : ⁅q a,c•⁅H,z b⁆⁆ = c•⁅H,⁅q a,z b⁆⁆ := by
    rw [lie_smul,leibniz_lie,hH,zero_lie,zero_add]
  constructor <;> simp only [k,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz,lie_zero,smul_zero,lie_neg,lie_smul,smul_neg,smul_comm c]

variable {d : ℕ} [NeZero d] (η : Bond d) (S : Cartesian (One d))

/-- The currents of the components of the spin between two neighbouring sites. -/
def flow (n x : ℕ) : Cartesian (Obs d n) := fun a => padL d 0 n x 2 (η.jcur2 (S a))

variable {η S}

theorem flow_bracket {n x : ℕ} (hx : x+2 ≤ n) (a : Fin 3) : flow η S n x a = Complex.I•⁅padL d 0 n x 2 η.h,SpinMoment.spinOn S n (x+1) (x+2) a⁆ := by
  have h₁ : SpinMoment.spinOn S n (x+1) (x+2) a = padL d 0 n x 2 (loc 1 (S a)) := by
    rw [show x+2 = x+1+1 by rfl,Pattern.spin_one,Pattern.spinAt,dite_eq_left (by omega : x+1 < n)]
    exact (padL_loc hx 0 (1 : Fin 2) ⟨x+1,by omega⟩ rfl (S a)).symm
  rw [h₁,flow,Bond.jcur2,map_smul,map_sub,padL_mul hx,padL_mul hx,Ring.lie_def]

/-- A bond of a chain commutes with the total spin. -/
theorem bond_commute (hη : Isotropic η S) {n x : ℕ} (hx : x+2 ≤ n) (a : Fin 3) : Commute (SpinMoment.spinOn S n 0 n a) (padL d 0 n x 2 η.h) := by
  rw [SpinMoment.spinOn_split (Nat.zero_le x) (show x ≤ n by omega),SpinMoment.spinOn_split (Nat.le_add_right x 2) hx]
  have h₁ : SpinMoment.spinOn S n x (x+2) a = padL d 0 n x 2 (loc 0 (S a)+loc 1 (S a)) := by
    rw [SpinMoment.spinOn_pad hx,Kpz.ThermalState.Block.sumSpin,Fin.sum_univ_two]
  have h₂ : Avoid (fun y : Fin n => y.val < x ∨ x+2 ≤ y.val) (padL d 0 n x 2 η.h) := by
    exact fun y hy => pad_site_outside y (by omega) _
  refine Commute.add_left ?_ (Commute.add_left ?_ ?_)
  · exact commute_separate (p:=x) ((SpinMoment.spinOn_avoid 0 x a).mono fun _ h => .inr h) (h₂.mono fun _ h => .inl h)
  · rw [h₁,commute_iff_eq,← padL_mul hx,← padL_mul hx,hη.conserves a]
  · exact (commute_separate (p:=x+2) (h₂.mono fun _ h => .inr h) ((SpinMoment.spinOn_avoid (x+2) n a).mono fun _ h => .inl h)).symm

/-- The currents form a vector. -/
theorem flow_vector (hη : Isotropic η S) {n x : ℕ} (hx : x+2 ≤ n) : Cartesian.Vector (SpinMoment.spinOn S n 0 n) (flow η S n x) := by
  have h₁ := vector_bracket (SpinMoment.spinOn_inner (S:=S) (n:=n) hη.vector (Nat.zero_le (x+1)) (Nat.le_succ _) hx) (H:=padL d 0 n x 2 η.h)
    (fun a => (bond_commute hη hx a).lie_eq) Complex.I
  have h₂ : flow η S n x = fun a => Complex.I•⁅padL d 0 n x 2 η.h,SpinMoment.spinOn S n (x+1) (x+2) a⁆ := funext fun a => flow_bracket hx a
  rw [h₂]
  exact h₁

theorem pauli_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₗ[ℂ] B) (j : Cartesian A) (i k : Fin 2) :
    f (Rotor.pauli j i k) = Rotor.pauli (fun a => f (j a)) i k := by
  fin_cases i <;> fin_cases k <;> simp [Rotor.pauli]

theorem basis_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₗ[ℂ] B) (j : Cartesian A) (a : Axis) :
    f (Cartesian.basis j a) = Cartesian.basis (fun a => f (j a)) a := by
  cases a <;> simp [Cartesian.basis]

section Window
variable {m : ℕ} {S₁ J₁ : Triple (Mat (Cfg d m))} {S₂ J₂ : Triple (Mat (Cfg d 1))} {J₀ : Triple (Mat (Cfg d m × Cfg d 1))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ)

/-- An operator of a window as an operator on the product of its two parts. -/
def unfold (d m : ℕ) : Obs d (m+1) →ₐ[ℂ] Mat (Cfg d m × Cfg d 1) := (Matrix.reindexAlgEquiv ℂ ℂ (cfgSplit d (rfl : m+1 = m+1))).toAlgHom

theorem unfold_back (X : Obs d (m+1)) : (unfold d m X).submatrix (cfgSplit d (rfl : m+1 = m+1)) (cfgSplit d (rfl : m+1 = m+1)) = X := by
  change (Matrix.reindex _ _ X).submatrix _ _ = X
  rw [Matrix.reindex_apply,Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id]

theorem place_unfold {n o : ℕ} {α : Type} [Fintype α] [DecidableEq α] (ho : o+(m+1) ≤ n) (X : Obs d (m+1)) :
    place α ho (siteHom α _ (unfold d m X)) = siteHom α (Cfg d n) (padL d 0 n o (m+1) X) := by
  refine (place_site ho _).trans ?_
  exact congrArg (fun Y => siteHom α (Cfg d n) (padL d 0 n o (m+1) Y)) (unfold_back X)

/-- The spin of the window is the sum of the spins of its sites. -/
def Spins (S : Cartesian (One d)) (S₁ : Triple (Mat (Cfg d m))) (S₂ : Triple (Mat (Cfg d 1))) : Prop :=
  ∀ a, Spin.pairSpin S₁ S₂ a = unfold d m (Cartesian.basis (SpinMoment.spinOn S (m+1) 0 (m+1)) a)

variable {ξ : Bond d} (hη : Isotropic η S) (hξ : Isotropic ξ S) (hS : Spins S S₁ S₂)
include hη hξ hS

/-- A long row rotates the currents of the spin and leaves the bonds of the energy unchanged, up to the rate of the rotor. -/
theorem flow_turn (hC : 0 ≤ C) (hK : 0 ≤ K) {w : ℕ} (hw : 2*w+1 ≤ m) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d n)}, RowField W₁ W₂ W K h C G T w →
      ∀ {a b c : ℕ}, m ≤ a → a ≤ c → c+(m+1) ≤ b → b ≤ n →
        (∀ i l, ‖turnBy (passage T a b) (siteHom α _ (Rotor.pauli (flow ξ S n c) i l))-
            ∑ i', ∑ k, auxHom α (Cfg d n) (G.wheel i l i' k)*siteHom α _ (Rotor.pauli (flow ξ S n c) i' k)‖ ≤ (b-a : ℕ)*(A*δ) ∧
          ‖turnBy (passage T a b)ᴴ (siteHom α _ (Rotor.pauli (flow ξ S n c) i l))-
            ∑ i', ∑ k, siteHom α _ (Rotor.pauli (flow ξ S n c) i' k)*auxHom α (Cfg d n) (G.wheel' i l i' k)‖ ≤ (b-a : ℕ)*(A*δ)) ∧
        ‖turnBy (passage T a b) (siteHom α _ (padL d 0 n c 2 η.h))-siteHom α _ (padL d 0 n c 2 η.h)‖ ≤ (b-a : ℕ)*(A*δ) ∧
        ‖turnBy (passage T a b)ᴴ (siteHom α _ (padL d 0 n c 2 η.h))-siteHom α _ (padL d 0 n c 2 η.h)‖ ≤ (b-a : ℕ)*(A*δ) := by
  have hwm : w+2 ≤ m+1 := by omega
  let f := unfold d m
  have hS' : Spin.pairSpin S₁ S₂ = Cartesian.basis fun a => f (SpinMoment.spinOn S (m+1) 0 (m+1) a) :=
    funext fun a => (hS a).trans (basis_map f.toLinearMap _ a)
  have hX : Scalar (Spin.pairSpin S₁ S₂) (Rotor.pauli fun a => f (flow ξ S (m+1) w a)) := by
    rw [hS']
    exact scalar_vector (vector_image f (flow_vector hξ hwm))
  have hB : Scalar (Spin.pairSpin S₁ S₂) (Fundamental.scalar (f (padL d 0 (m+1) w 2 η.h))) := by
    refine scalar_single fun a => ?_
    rw [hS a]
    refine Commute.map ?_ f
    have k₁ (a) := bond_commute hη hwm a
    cases a
    · exact (k₁ 0).add_left ((k₁ 1).smul_left _)
    · exact (k₁ 0).sub_left ((k₁ 1).smul_left _)
    · exact (k₁ 2).add_left (k₁ 2)
  obtain ⟨A₁,hA₁,H₁⟩ := block_turn W₁ W₂ W K h C hC hK hX
  obtain ⟨A₂,hA₂,H₂⟩ := block_turn W₁ W₂ W K h C hC hK hB
  refine ⟨A₁+A₂,by positivity,fun {n α} _ _ _ {δ G T} R {a b c} ha hac hb hbn => ?_⟩
  have ho : c-w+(m+1) ≤ n := by omega
  have hδ := R.pos
  have hN : (0:ℝ) ≤ (b-a : ℕ) := Nat.cast_nonneg _
  have e₁ : A₁*δ ≤ (A₁+A₂)*δ := by nlinarith
  have e₂ : A₂*δ ≤ (A₁+A₂)*δ := by nlinarith
  have hc : c-w+w = c := by omega
  have hout (X : Obs d 2) (j : Fin n) (hj : ¬(c ≤ j.val ∧ j.val < c+2)) : (siteMU j).Comm (padL d 0 n c 2 X) := pad_site_outside j (by omega) X
  constructor
  · intro i l
    have hZ (i k : Fin 2) : siteHom α (Cfg d n) (Rotor.pauli (flow ξ S n c) i k) = place α ho (siteHom α _ (Rotor.pauli (fun a => f (flow ξ S (m+1) w a)) i k)) := by
      have k₁ : Rotor.pauli (fun a => f (flow ξ S (m+1) w a)) i k = f (Rotor.pauli (flow ξ S (m+1) w) i k) := (pauli_map f.toLinearMap _ i k).symm
      rw [k₁,place_unfold ho]
      refine congrArg (siteHom α (Cfg d n)) ?_
      rw [pauli_map (padL d 0 n (c-w) (m+1))]
      refine congrFun (congrFun (congrArg Rotor.pauli (funext fun a => ?_)) i) k
      rw [flow,flow,pad_nested ho hwm,hc]
    have hs (i k : Fin 2) (j : Fin n) (hj : ¬(c ≤ j.val ∧ j.val < c+2)) : (siteMU j).Comm (Rotor.pauli (flow ξ S n c) i k) := by
      have k₁ : Rotor.pauli (flow ξ S n c) i k = padL d 0 n c 2 (Rotor.pauli (fun a => ξ.jcur2 (S a)) i k) := (pauli_map (padL d 0 n c 2) _ i k).symm
      rw [k₁]
      exact hout _ j hj
    have h₁ := H₁ R (by omega) ho ha (by omega) (by omega) hbn (by omega) (by omega) hZ hs i l
    exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_left e₁ hN),h₁.2.trans (mul_le_mul_of_nonneg_left e₁ hN)⟩
  · let Z := padL d 0 n c 2 η.h
    have hZ (i k : Fin 2) : siteHom α (Cfg d n) ((Fundamental.scalar Z : Block _) i k) = place α ho (siteHom α _ ((Fundamental.scalar (f (padL d 0 (m+1) w 2 η.h)) : Block _) i k)) := by
      have k₁ : siteHom α (Cfg d n) Z = place α ho (siteHom α _ (f (padL d 0 (m+1) w 2 η.h))) := by
        rw [place_unfold ho,pad_nested ho hwm,hc]
      fin_cases i <;> fin_cases k <;> simp [Fundamental.scalar,k₁]
    have hs (i k : Fin 2) (j : Fin n) (hj : ¬(c ≤ j.val ∧ j.val < c+2)) : (siteMU j).Comm ((Fundamental.scalar Z : Block _) i k) := by
      have k₁ := hout η.h j hj
      have k₂ : (siteMU j).Comm (0 : Obs d n) := fun u v => by rw [Matrix.zero_mul,Matrix.mul_zero]
      fin_cases i <;> fin_cases k <;> simp only [Fundamental.scalar] <;> first | exact k₁ | exact k₂
    have h₁ := H₂ R (by omega) ho ha (by omega) (by omega) hbn (by omega) (by omega) hZ hs 0 0
    have k₁ : ∑ i', ∑ k, auxHom α (Cfg d n) (G.wheel 0 0 i' k)*siteHom α (Cfg d n) ((Fundamental.scalar Z : Block _) i' k) = siteHom α (Cfg d n) Z := by
      have k₂ := congrArg (fun Y => auxHom α (Cfg d n) Y*siteHom α (Cfg d n) Z) (G.entries_left 0 0)
      simp only [ite_true,map_one,Matrix.one_mul,Fin.sum_univ_two,map_add,Matrix.add_mul] at k₂
      simpa [Fin.sum_univ_two,Fundamental.scalar,Rotor.wheel] using k₂
    have k₃ : ∑ i', ∑ k, siteHom α (Cfg d n) ((Fundamental.scalar Z : Block _) i' k)*auxHom α (Cfg d n) (G.wheel' 0 0 i' k) = siteHom α (Cfg d n) Z := by
      have k₂ := congrArg (fun Y => siteHom α (Cfg d n) Z*auxHom α (Cfg d n) Y) (G.entries_right 0 0)
      simp only [ite_true,map_one,Matrix.mul_one,Fin.sum_univ_two,map_add,Matrix.mul_add] at k₂
      simpa [Fin.sum_univ_two,Fundamental.scalar,Rotor.wheel'] using k₂
    rw [k₁,k₃] at h₁
    exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_left e₂ hN),h₁.2.trans (mul_le_mul_of_nonneg_left e₂ hN)⟩

end Window
end Kpz.ThermalCorrected
