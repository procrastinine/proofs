import Kpz.ThermalCorrected.RegisterList
import Kpz.YangianCorrected.SpinRows
import Kpz.ThermalCurrent.VertexLaurentRawBound

/-!
# Averages over the registers of a list

The spin registers of a list are the registers of a network, whose
exchange matrices are those of the rows with a doublet. An average over
the cuts of a block is therefore an average of matrices of size two
with entries in the algebra of the registers. In each term the
rotation of the last registers of the block acts first, and a unitary
matrix of the registers then restores the order.
-/

noncomputable section
open Matrix hiding scalar
open Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
open Fundamental Symmetric

variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω]

/-- The entries of an operator on the registers and one doublet. -/
def cell : PairM Ω (Cfg 2 1) →ₐ[ℂ] Block (Mat Ω) where
  toFun Z := Matrix.of fun i k => Matrix.of fun a b => Z (a,fun _ => i) (b,fun _ => k)
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := by
    ext i k a b
    by_cases h : i = k
    · subst h
      by_cases ha : a = b <;> simp [Matrix.one_apply,ha]
    · have hf : (fun _ : Fin 1 => i) ≠ fun _ => k := fun e => h (congrFun e 0)
      simp [Matrix.one_apply,h,hf]
  map_mul' X Y := by
    ext i k a b
    simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.of_apply,Fintype.sum_prod_type]
    rw [sum_comm]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun x => by
      have hx : x = fun _ => x 0 := funext fun j => by rw [Subsingleton.elim j 0]
      conv_lhs => rw [hx]
      rfl
  commutes' z := by
    ext i k a b
    by_cases h : i = k
    · subst h
      by_cases ha : a = b <;> simp [Matrix.algebraMap_matrix_apply,Matrix.one_apply,ha]
    · have hf : (fun _ : Fin 1 => i) ≠ fun _ => k := fun e => h (congrFun e 0)
      simp [Matrix.algebraMap_matrix_apply,Matrix.one_apply,h,hf]

theorem cell_apply (Z : PairM Ω (Cfg 2 1)) (i k : Fin 2) : cell Z i k = entry (fun _ => i) (fun _ => k) Z := rfl

theorem cell_star (Z : PairM Ω (Cfg 2 1)) : cell Zᴴ = (cell Z)ᴴ := rfl

theorem cell_aux (X : Mat Ω) : cell (auxHom Ω _ X) = scalar X := by
  ext i k a b
  rw [cell_apply,entry_apply,auxHom_apply,kronecker_apply,Matrix.one_apply]
  fin_cases i <;> fin_cases k <;> simp [scalar,funext_iff]

theorem cell_gate (X : Block (Mat Ω)) : cell (thA (r:=1) 0 (flatten X)) = X := by
  ext i k a b
  change thF (r:=1) 0 (flatten X) (a,fun _ => i) (b,fun _ => k) = _
  rw [thF,if_pos (by ext j; rw [Subsingleton.elim j 0,Function.update_self])]
  rfl

namespace Registers
variable (R : Registers Ω ι) (W : Network HalfSpin.rows)

/-- A register as a slot of the network of all spin registers. -/
def slot (i : ι) : Slot HalfSpin.rows Ω := ⟨R.size i,R.put i⟩

theorem slot_apart {i j : ι} (h : i ≠ j) : (R.slot i).Apart (R.slot j) := R.apart i j h

theorem slot_away {i : ι} {L : List ι} (h : i ∉ L) : (R.slot i).Away (L.map R.slot) := fun j hj => by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  exact R.slot_apart fun e => h (e ▸ hk)

theorem slot_separated {L : List ι} (h : L.Nodup) : Separated (L.map R.slot) :=
  List.pairwise_map.mpr (h.imp fun hij => R.slot_apart hij)

/-- The matrix that moves a register through a list. -/
def move (i : ι) (A : List ι) : Mat Ω := W.outgoing (R.slot i) (A.map R.slot)

/-- The matrix that moves the registers of one list through another. -/
def sort (A B : List ι) : Mat Ω := (B.map fun i => R.move W i A).prod

theorem move_unit {i : ι} {A : List ι} (h : i ∉ A) : (R.move W i A)ᴴ*R.move W i A = 1 := W.outgoing_unit (R.slot_away h)

theorem sort_unit {A B : List ι} (h : ∀ i ∈ B, i ∉ A) : (R.sort W A B)ᴴ*R.sort W A B = 1 :=
  IsUnitary.prod B _ fun i hi => R.move_unit W (h i hi)

/-- The phase between the quadratic and the linear form of a gate. -/
def gatePhase (x : ℝ) : ℂ := ((Real.sqrt (x^2+1):ℂ))⁻¹*((x:ℂ)+Complex.I)

theorem gatePhase_unit (x : ℝ) : star (gatePhase x)*gatePhase x = 1 := by
  have h₀ : 0 < Real.sqrt (x^2+1) := Real.sqrt_pos.mpr (by positivity)
  have h₁ : (Real.sqrt (x^2+1):ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have h₂ : (Real.sqrt (x^2+1):ℂ)*Real.sqrt (x^2+1) = (x:ℂ)^2+1 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  simp only [gatePhase,star_mul',star_inv₀,Complex.star_def,map_add,Complex.conj_ofReal,Complex.conj_I]
  field_simp
  rw [sq (Real.sqrt (x^2+1):ℂ),h₂]
  linear_combination -Complex.I_mul_I

variable {W} {z : ℝ} (hz : W.u = z⁻¹)
include hz

theorem cell_sweep (i : ι) : cell (W.sweep 1 (R.slot i)) =
    gatePhase (R.size i/z) • ((Rotor.single (R.size i/z) (R.size i)).lift (R.put i)).at' 0 := by
  have hx : W.u*(R.size i:ℝ) = R.size i/z := by rw [hz,div_eq_inv_mul]
  have hg : (HalfSpin.row (R.size i)).gate (W.u*R.size i) = (HalfSpin.row (R.size i)).gate (R.size i/z) := by rw [hx]
  change cell (extendStar (Cfg 2 1) (R.put i) (((HalfSpin.row (R.size i)).gate (W.u*R.size i)).Ug (r:=1))) = _
  rw [hg,Gate.Ug_one]
  have hs (X : Block (Mat (SymIdx 2 (R.size i)))) : cell (extendStar (Cfg 2 1) (R.put i) (thA (r:=1) 0 (flatten X))) = X.map (R.put i) := by
    have h := cell_gate X
    ext i₁ k₁ : 1
    change R.put i (cell (thA (r:=1) 0 (flatten X)) i₁ k₁) = _
    rw [h]
    rfl
  have he : ((HalfSpin.row (R.size i)).gate (R.size i/z)).R =
      flatten (gatePhase (R.size i/z) • ((Rotor.length (R.size i/z) (R.size i):ℂ)⁻¹ • Rotor.gate (R.size i) ((R.size i/z:ℝ):ℂ))) := by
    change ((HalfSpin.radius (R.size i) (R.size i/z):ℂ)⁻¹) • HalfSpin.polynomial (R.size i) (R.size i/z) = _
    rw [map_smul,map_smul,HalfSpin.polynomial,smul_smul,smul_smul,HalfSpin.radius,gatePhase]
    congr 1
    push_cast
    rw [mul_inv]
    ring
  change cell (extendStar (Cfg 2 1) (R.put i) (thA (r:=1) 0 ((HalfSpin.row (R.size i)).gate (R.size i/z)).R)) = _
  rw [he,hs,Rotor.lift_at]
  have h₀ : (Rotor.single (R.size i/z) (R.size i)).at' 0 = (Rotor.length (R.size i/z) (R.size i):ℂ)⁻¹ • Rotor.gate (R.size i) ((R.size i/z:ℝ):ℂ) := by
    have h := Rotor.layer_value (R.size i/z) (R.size i) 0
    rw [add_zero] at h
    exact h
  rw [h₀]
  ext i₁ k₁ : 1
  simp only [Matrix.map_apply,Matrix.smul_apply,map_smul]

/-- The product of the phases of a list. -/
def listPhase (z : ℝ) (B : List ι) : ℂ := (B.map fun i => gatePhase (R.size i/z)).prod

omit hz in
theorem listPhase_unit (z : ℝ) (B : List ι) : star (R.listPhase z B)*R.listPhase z B = 1 := by
  induction B with
  | nil => simp [listPhase]
  | cons i B ih =>
    rw [listPhase,List.map_cons,List.prod_cons,star_mul',mul_mul_mul_comm,gatePhase_unit,one_mul]
    exact ih

variable [Nonempty Ω]

omit hz in
theorem rotor_nil : (R.rotor z [] List.nodup_nil).at' 0 = 1 := by
  rw [Rotor.at_zero]
  rfl

omit hz in
theorem rotor_cons {i : ι} {L : List ι} (h : (i :: L).Nodup) : (R.rotor z (i :: L) h).at' 0 =
    ((Rotor.single (R.size i/z) (R.size i)).lift (R.put i)).at' 0*(R.rotor z L (List.nodup_cons.mp h).2).at' 0 :=
  Rotor.value_multiply _ _ _ _ 0

omit hz in
theorem rotor_scalar {L : List ι} (h : L.Nodup) {F : Mat Ω} (hF : F ∈ R.commutant L) : Commute (scalar F) ((R.rotor z L h).at' 0) := by
  rw [Rotor.at_zero]
  have hc (i j : Fin 2) := (R.rotor_commute z h hF 0 i j).eq
  change scalar F*_ = _*scalar F
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [scalar,hc]

omit hz [Nonempty Ω] in
theorem move_commutant {i j : ι} {A : List ι} (hij : j ≠ i) (hj : j ∉ A) (X : Mat (SymIdx 2 (R.size j))) :
    Commute (R.put j X) (R.move W i A) := W.outgoing_commute (R.slot_away hj) (R.slot_apart hij) X

/-- The product of the rows and the matrices that restore the order, for the last registers of a block. -/
theorem cell_factor {A B : List ι} (hB : B.Nodup) (hA : ∀ i ∈ B, i ∉ A) : cell (W.descFactor 1 (A.map R.slot) (B.map R.slot)) =
    R.listPhase z B • ((R.rotor z B hB).at' 0*scalar (R.sort W A B)) := by
  induction B with
  | nil =>
    have hs : scalar (1 : Mat Ω) = 1 := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;> rfl
    change cell 1 = _
    rw [map_one,rotor_nil,listPhase,sort,List.map_nil,List.map_nil,List.prod_nil,List.prod_nil,hs,one_smul,mul_one]
  | cons i B ih =>
    obtain ⟨hi,hB'⟩ := List.nodup_cons.mp hB
    have h := ih hB' fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hm : R.move W i A ∈ R.commutant B := fun j hj X =>
      R.move_commutant (i:=i) (j:=j) (fun e => hi (by rw [← e]; exact hj)) (hA j (List.mem_cons_of_mem i hj)) X
    have hc := (R.rotor_scalar (z:=z) hB' hm).eq
    have hs (X Y : Mat Ω) : scalar (X*Y) = scalar X*scalar Y := by
      ext i j : 1
      rw [Matrix.mul_apply,Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [scalar]
    rw [List.map_cons,Network.descFactor,List.map_cons,List.prod_cons,map_mul]
    change cell (W.sweep 1 (R.slot i)*auxHom Ω _ (R.move W i A))*cell (W.descFactor 1 (A.map R.slot) (B.map R.slot)) = _
    have e₁ : R.sort W A (i :: B) = R.move W i A*R.sort W A B := by rw [sort,List.map_cons,List.prod_cons]; rfl
    have e₂ : R.listPhase z (i :: B) = gatePhase (R.size i/z)*R.listPhase z B := by rw [listPhase,List.map_cons,List.prod_cons]; rfl
    rw [h,map_mul,R.cell_sweep hz,cell_aux,R.rotor_cons,e₁,e₂,hs,smul_mul_assoc,smul_mul_smul_comm]
    have key {A : Type} [Ring A] {g m r s : A} (h : m*r = r*m) : g*m*(r*s) = g*r*(m*s) := by
      rw [mul_assoc g,← mul_assoc m,h,mul_assoc r,← mul_assoc g]
    exact congrArg (fun X => (gatePhase (R.size i/z)*R.listPhase z B) • X) (key hc)

/-- One term of the average over a block. -/
theorem cell_term {A B : List ι} (hA : ∀ i ∈ B, i ∉ A) (Z : PairM Ω (Cfg 2 1)) (n : ℕ) :
    ∀ hn : (B.drop (B.length-n)).Nodup, cell (W.descTerm (A.map R.slot) (B.map R.slot) Z n) =
      (scalar (R.sort W A (B.drop (B.length-n))))ᴴ*(((R.rotor z (B.drop (B.length-n)) hn).at' 0)ᴴ*cell Z*(R.rotor z (B.drop (B.length-n)) hn).at' 0)*
        scalar (R.sort W A (B.drop (B.length-n))) := by
  intro hn
  have h := R.cell_factor hz (A:=A) hn fun i hi => hA i (List.mem_of_mem_drop hi)
  rw [Network.descTerm,List.length_map,← List.map_drop,turnBy,conjTranspose_conjTranspose,map_mul,map_mul,cell_star,h,
    conjTranspose_smul,smul_mul_assoc,smul_mul_smul_comm,listPhase_unit,one_smul,conjTranspose_mul]
  simp only [mul_assoc]

end Registers
end Kpz.ThermalCorrected
