import Kpz.ThermalCorrected.RegisterNetwork
import Kpz.ThermalCorrected.Carried
import Kpz.YangianCorrected.RotorCommute

/-!
# Commutators of the averaged operators with the rotation

The rotation of a longer list is a product. The matrices that restore
the order exchange the rotations of a block and of the earlier
registers. Therefore an averaged operator almost commutes with the
rotation of all its registers if this is true before the average, up to
the rate of the new registers times the size of the operator.
-/

noncomputable section
open Matrix hiding scalar
open Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_mul_left hs_mul_right)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
open Fundamental Symmetric
attribute [local instance 100] LieRing.ofAssociativeRing

section Blocks
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem scalar_mul {A : Type*} [Ring A] (X Y : A) : scalar (X*Y) = scalar X*scalar Y := by
  ext i j : 1
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [scalar]

theorem scalar_star (X : Mat Ω) : (scalar X)ᴴ = scalar Xᴴ := by
  ext i j : 1
  rw [conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [scalar,star_eq_conjTranspose]

theorem scalar_one' {A : Type*} [Ring A] : scalar (1:A) = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> rfl

theorem scalar_sum {A κ : Type*} [Ring A] (s : Finset κ) (f : κ → A) : scalar (∑ x ∈ s, f x) = ∑ x ∈ s, scalar (f x) := by
  ext i j : 1
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;> simp [scalar]

theorem flatten_star (X : Block (Mat Ω)) : flatten Xᴴ = (flatten X)ᴴ := flatten_adjoint X

theorem scalar_left {A : Type*} [Ring A] (F : A) (X : Block A) (i j : Fin 2) : (scalar F*X) i j = F*X i j := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> simp [scalar]

theorem scalar_right {A : Type*} [Ring A] (F : A) (X : Block A) (i j : Fin 2) : (X*scalar F) i j = X i j*F := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases j <;> simp [scalar]

private theorem turn_lie {A : Type*} [Ring A] {s s' f x : A} (h : s'*s = 1) : x*(s'*f*s)-s'*f*s*x = s'*(s*x*s'*f-f*(s*x*s'))*s := by
  have e : s'*(s*x*s'*f-f*(s*x*s'))*s = s'*s*x*(s'*f*s)-s'*f*s*x*(s'*s) := by noncomm_ring
  rw [e,h,one_mul,mul_one]

theorem drift_turn (F : Mat Ω) {S : Mat Ω} (hS : S*Sᴴ = 1) (X : Block (Mat Ω)) :
    Rotor.drift (Sᴴ*F*S) X = Rotor.drift F (scalar S*X*scalar Sᴴ) := by
  have hs : scalar Sᴴ*scalar S = 1 := by rw [← scalar_mul,mul_eq_one_comm.mp hS,scalar_one']
  have h : ⁅X,scalar (Sᴴ*F*S)⁆ = scalar Sᴴ*⁅scalar S*X*scalar Sᴴ,scalar F⁆*scalar S := by
    rw [scalar_mul,scalar_mul]
    exact turn_lie hs
  have hu : flatten (scalar S)*(flatten (scalar S))ᴴ = 1 := by
    rw [← flatten_star,← map_mul,scalar_star,← scalar_mul,hS,scalar_one',map_one]
  rw [Rotor.drift,h,map_mul,map_mul,← scalar_star,flatten_star]
  exact normalizedHS_conj hu _

theorem drift_zero {F : Mat Ω} {X : Block (Mat Ω)} (h : ∀ i j, Commute F (X i j)) : Rotor.drift F X = 0 := by
  have e : ⁅X,scalar F⁆ = 0 := by
    ext i j : 1
    rw [Ring.lie_def,Matrix.sub_apply,scalar_left,scalar_right,(h i j).eq,sub_self]
    rfl
  rw [Rotor.drift,e,map_zero]
  simp [normalizedHS,hn]

/-- The operators obtained by turning four operators with a matrix. -/
def turned (g : Block (Mat Ω)) (Z : Block (Mat Ω)) : Block (Mat Ω) := gᴴ*Z*g

theorem turned_apply (g Z : Block (Mat Ω)) (j k : Fin 2) : turned g Z j k = ∑ i, ∑ l, (g l j)ᴴ*Z l i*g i k := by
  rw [turned,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  rfl

theorem block_le [Nonempty Ω] (X : Block (Mat Ω)) (i j : Fin 2) : ‖X i j‖ ≤ ‖flatten X‖ := Rotor.block_norm _ i j

/-- A matrix that commutes with the turning matrix sees only the commutators with the four operators. -/
theorem drift_outer [Nonempty Ω] {g Z X : Block (Mat Ω)} (hg : ∀ i j, ‖g i j‖ ≤ 1) (hX : ∀ i j k l, Commute (X i j) (g k l) ∧ Commute (X i j) (g k l)ᴴ)
    {a : ℝ} (ha : ∀ l i, Rotor.drift (Z l i) X ≤ a) (j k : Fin 2) : Rotor.drift (turned g Z j k) X ≤ 4*a := by
  have h (i l : Fin 2) : ⁅X,scalar ((g l j)ᴴ*Z l i*g i k)⁆ = scalar (g l j)ᴴ*⁅X,scalar (Z l i)⁆*scalar (g i k) := by
    ext a b : 1
    rw [scalar_right,scalar_left,Ring.lie_def,Ring.lie_def,Matrix.sub_apply,Matrix.sub_apply,scalar_left,scalar_right,scalar_left,scalar_right,
      mul_sub,sub_mul]
    have h₁ := (hX a b l j).2.eq
    have h₂ := (hX a b i k).1.eq
    congr 1
    · rw [← mul_assoc,← mul_assoc,h₁]
      simp only [mul_assoc]
    · rw [mul_assoc _ (g i k),← h₂]
      simp only [mul_assoc]
  have hs (F : Mat Ω) (hF : ‖F‖ ≤ 1) : ‖flatten (scalar F)‖ ≤ 1 := by
    rw [flatten_scalar]
    exact (NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar Ω (Fin 2)) F).trans hF
  rw [turned_apply,Rotor.drift]
  simp only [scalar_sum,lie_sum,h,map_sum]
  refine (hs_sum _ fun i => hs_sum _ fun l => ?_).trans_eq (by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring : ∑ _ : Fin 2, ∑ _ : Fin 2, a = 4*a)
  rw [map_mul,map_mul]
  refine (hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _) (hs _ (hg i k))).trans ((hs_mul_left _ _).trans ?_))
  refine (mul_le_of_le_one_left (normalizedHS_nonneg _) (hs _ ?_)).trans (ha l i)
  rw [l2_opNorm_conjTranspose]
  exact hg l j

variable [Nonempty Ω]

/-- The entries of a rotation almost commute with the entries of the inverse rotation. -/
theorem rotor_adjoint {K δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hK : 0 ≤ K) (G : Rotor Ω K δ) (i j : Fin 2) :
    ‖flatten ⁅G.at' 0,scalar (G.at' 0 i j)⁆‖ ≤ 4*(K*δ) ∧ ‖flatten ⁅G.at' 0,scalar (G.at' 0 i j)ᴴ⁆‖ ≤ 16*(K*δ) := by
  have hKδ : 0 ≤ K*δ := mul_nonneg hK hδ
  have hn (k l i j : Fin 2) : ‖⁅G.at' 0 k l,G.at' 0 i j⁆‖ ≤ K*δ := by
    have h := G.entry_near hδ hδ₁ 0 k l i j
    rwa [norm_zero,zero_mul,mul_zero,add_zero] at h
  have hl (F : Mat Ω) (k l : Fin 2) : ⁅G.at' 0,scalar F⁆ k l = ⁅G.at' 0 k l,F⁆ := by
    rw [Ring.lie_def,Matrix.sub_apply,scalar_left,scalar_right,Ring.lie_def]
  refine ⟨Probe.flatten_bound _ fun k l => by rw [hl]; exact hn k l i j,?_⟩
  refine (Probe.flatten_bound (r:=4*(K*δ)) _ fun k l => ?_).trans_eq (by ring)
  rw [hl]
  let F := G.at' 0 k l
  let X := G.at' 0
  have h₁ : X*Xᴴ = 1 := flatten_injective (by rw [map_mul,flatten_adjoint,G.unit_right,map_one])
  have h₂ : Xᴴ*X = 1 := mul_eq_one_comm.mp h₁
  have h₃ : ⁅scalar F,Xᴴ⁆ = -(Xᴴ*⁅scalar F,X⁆*Xᴴ) := by
    rw [Ring.lie_def,Ring.lie_def]
    calc scalar F*Xᴴ-Xᴴ*scalar F = (Xᴴ*X)*scalar F*Xᴴ-Xᴴ*scalar F*(X*Xᴴ) := by rw [h₁,h₂,one_mul,mul_one]
      _ = _ := by noncomm_ring
  have h₄ : ⁅F,(G.at' 0 i j)ᴴ⁆ = ⁅scalar F,Xᴴ⁆ j i := by
    rw [Ring.lie_def,Ring.lie_def,Matrix.sub_apply,scalar_left,scalar_right]
    rfl
  have hX : ‖flatten X‖ ≤ 1 := norm_isometry (U:=flatten X) (by rw [← flatten_star,← map_mul,h₂,map_one])
  have hX' : ‖flatten Xᴴ‖ ≤ 1 := by rw [flatten_star,l2_opNorm_conjTranspose]; exact hX
  have h₅ : ‖flatten ⁅scalar F,X⁆‖ ≤ 4*(K*δ) := Probe.flatten_bound _ fun a b => by
    rw [Ring.lie_def,Matrix.sub_apply,scalar_left,scalar_right]
    exact hn k l a b
  rw [h₄,h₃]
  refine (block_le _ j i).trans ?_
  rw [map_neg,norm_neg,map_mul,map_mul]
  calc _ ≤ ‖flatten Xᴴ‖*‖flatten ⁅scalar F,X⁆‖*‖flatten Xᴴ‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1*(4*(K*δ))*1 := by gcongr
    _ = _ := by ring

/-- A turned operator almost commutes with the turning rotation. -/
theorem drift_inner {K δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hK : 0 ≤ K) (G : Rotor Ω K δ) {Z : Block (Mat Ω)} (hZ : ∀ l i a b, Commute (Z l i) (G.at' 0 a b) ∧ Commute (Z l i) (G.at' 0 a b)ᴴ)
    {μ : ℝ} (hμ : ∀ l i, normalizedHS (Z l i) ≤ μ) (j k : Fin 2) : Rotor.drift (turned (G.at' 0) Z j k) (G.at' 0) ≤ 80*(K*δ)*μ := by
  let X := G.at' 0
  have hKδ : 0 ≤ K*δ := mul_nonneg hK hδ
  have hμ₀ : 0 ≤ μ := (normalizedHS_nonneg _).trans (hμ 0 0)
  have hF (l i : Fin 2) (Y : Block (Mat Ω)) : ⁅X,scalar (Z l i)*Y⁆ = scalar (Z l i)*⁅X,Y⁆ := by
    have e : X*scalar (Z l i) = scalar (Z l i)*X := by
      ext a b : 1
      rw [scalar_left,scalar_right,(hZ l i a b).1.eq]
    rw [Ring.lie_def,Ring.lie_def,mul_sub,← mul_assoc,e]
    simp only [mul_assoc]
  have hs (F : Mat Ω) (hF : ‖F‖ ≤ 1) : ‖flatten (scalar F)‖ ≤ 1 := by
    rw [flatten_scalar]
    exact (NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar Ω (Fin 2)) F).trans hF
  have hc (i l : Fin 2) : ‖flatten ⁅X,scalar ((X l j)ᴴ)*scalar (X i k)⁆‖ ≤ 20*(K*δ) := by
    obtain ⟨a₁,-⟩ := rotor_adjoint hδ hδ₁ hK G i k
    obtain ⟨-,a₂⟩ := rotor_adjoint hδ hδ₁ hK G l j
    have e : ⁅X,scalar ((X l j)ᴴ)*scalar (X i k)⁆ = ⁅X,scalar ((X l j)ᴴ)⁆*scalar (X i k)+scalar ((X l j)ᴴ)*⁅X,scalar (X i k)⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    rw [e,map_add,map_mul,map_mul]
    refine (norm_add_le _ _).trans ?_
    have b₁ : ‖flatten (scalar (X i k))‖ ≤ 1 := hs _ (G.entry_norm i k)
    have b₂ : ‖flatten (scalar ((X l j)ᴴ))‖ ≤ 1 := hs _ (by rw [l2_opNorm_conjTranspose]; exact G.entry_norm l j)
    calc _ ≤ ‖flatten ⁅X,scalar ((X l j)ᴴ)⁆‖*‖flatten (scalar (X i k))‖+‖flatten (scalar ((X l j)ᴴ))‖*‖flatten ⁅X,scalar (X i k)⁆‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 16*(K*δ)*1+1*(4*(K*δ)) := by gcongr
      _ = _ := by ring
  have hr (i l : Fin 2) : scalar ((X l j)ᴴ*Z l i*X i k) = scalar (Z l i)*(scalar ((X l j)ᴴ)*scalar (X i k)) := by
    rw [← scalar_mul,← scalar_mul,← (hZ l i l j).2.eq,mul_assoc]
  rw [turned_apply,Rotor.drift]
  change normalizedHS (flatten ⁅X,scalar (∑ i, ∑ l, (X l j)ᴴ*Z l i*X i k)⁆) ≤ _
  simp only [scalar_sum,lie_sum,hr,hF,map_sum]
  refine (hs_sum _ fun i => hs_sum _ fun l => ?_).trans_eq
    (by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring : ∑ _ : Fin 2, ∑ _ : Fin 2, μ*(20*(K*δ)) = 80*(K*δ)*μ)
  rw [map_mul,flatten_scalar]
  refine (hs_mul_right _ _).trans (mul_le_mul ?_ (hc i l) (norm_nonneg _) hμ₀)
  exact (normalizedHS_hom (Laurent.auxStar Ω (Fin 2)) (Z l i)).trans_le (hμ l i)

end Blocks

namespace Registers
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) {W : Network HalfSpin.rows} {z : ℝ}

theorem commutant_star {L : List ι} {F : Mat Ω} (h : F ∈ R.commutant L) : Fᴴ ∈ R.commutant L := fun i hi X => by
  have e := congrArg conjTranspose (h i hi Xᴴ).eq
  rw [conjTranspose_mul,conjTranspose_mul,← Laurent.star_adj,conjTranspose_conjTranspose] at e
  exact e.symm

variable [Nonempty Ω]

theorem rotor_both {L : List ι} (h : L.Nodup) {F : Mat Ω} (hF : F ∈ R.commutant L) (i j : Fin 2) :
    Commute F ((R.rotor z L h).at' 0 i j) ∧ Commute F ((R.rotor z L h).at' 0 i j)ᴴ := by
  have hc {F : Mat Ω} (hF : F ∈ R.commutant L) : Commute F ((R.rotor z L h).at' 0 i j) := by
    rw [Rotor.at_zero]
    exact (R.rotor_commute z h hF 0 i j).symm
  refine ⟨hc hF,?_⟩
  have e := congrArg conjTranspose (hc (R.commutant_star hF)).eq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at e
  exact e.symm

theorem rotor_append {A B : List ι} (h : (A++B).Nodup) : (R.rotor z (A++B) h).at' 0 =
    (R.rotor z A (List.nodup_append.mp h).1).at' 0*(R.rotor z B (List.nodup_append.mp h).2.1).at' 0 := by
  induction A with
  | nil =>
    have e : (R.rotor z [] (List.nodup_append.mp h).1).at' 0 = 1 := R.rotor_nil
    rw [e,one_mul]
    rfl
  | cons i A ih =>
    have h' : (i :: (A++B)).Nodup := h
    have e₁ : (R.rotor z (i :: A++B) h).at' 0 = _ := R.rotor_cons (z:=z) h'
    have e₂ := R.rotor_cons (z:=z) (List.nodup_append.mp h).1
    rw [e₁,ih (List.nodup_cons.mp h').2,e₂,mul_assoc]

variable (hz : W.u = z⁻¹)
include hz

theorem cell_rows {A : List ι} (hA : A.Nodup) : cell (W.rows 1 (A.map R.slot)) = R.listPhase z A • (R.rotor z A hA).at' 0 := by
  induction A with
  | nil =>
    change cell 1 = _
    rw [map_one,R.rotor_nil,listPhase,List.map_nil,List.prod_nil,one_smul]
  | cons i A ih =>
    have e₂ : R.listPhase z (i :: A) = gatePhase (R.size i/z)*R.listPhase z A := by rw [listPhase,List.map_cons,List.prod_cons]; rfl
    rw [List.map_cons,Network.rows,List.map_cons,List.prod_cons,map_mul,R.cell_sweep hz,R.rotor_cons,e₂]
    change _*cell (W.rows 1 (A.map R.slot)) = _
    rw [ih (List.nodup_cons.mp hA).2,smul_mul_smul_comm]

omit hz in
theorem phase_ne (x : ℝ) : gatePhase x ≠ 0 := fun h => by
  have := gatePhase_unit x
  rw [h,mul_zero] at this
  exact zero_ne_one this

omit hz in
theorem listPhase_ne (A : List ι) : R.listPhase z A ≠ 0 := fun h => by
  have := R.listPhase_unit z A
  rw [h,mul_zero] at this
  exact zero_ne_one this

/-- The rotation of one register passes the rotation of a list. -/
theorem move_pass {i : ι} {A : List ι} (hA : A.Nodup) (hi : i ∉ A) :
    (R.rotor z A hA).at' 0*((Rotor.single (R.size i/z) (R.size i)).lift (R.put i)).at' 0*scalar (R.move W i A) =
      scalar (R.move W i A)*((Rotor.single (R.size i/z) (R.size i)).lift (R.put i)).at' 0*(R.rotor z A hA).at' 0 := by
  have h := congrArg cell (W.outgoing_pass 1 (R.slot_separated hA) (R.slot_away hi))
  rw [map_mul,map_mul,map_mul,map_mul,R.cell_rows hz hA,R.cell_sweep hz,cell_aux] at h
  have hp : R.listPhase z A*gatePhase (R.size i/z) ≠ 0 := mul_ne_zero (R.listPhase_ne A) (phase_ne _)
  refine smul_right_injective _ hp ?_
  dsimp only
  simp only [smul_mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul] at h ⊢
  rw [mul_comm (gatePhase _)] at h
  exact h

/-- The matrix that restores the order exchanges the rotations of two lists. -/
theorem sort_pass {A B : List ι} (hA : A.Nodup) (hB : B.Nodup) (hAB : ∀ i ∈ B, i ∉ A) :
    (R.rotor z A hA).at' 0*(R.rotor z B hB).at' 0*scalar (R.sort W A B) =
      scalar (R.sort W A B)*(R.rotor z B hB).at' 0*(R.rotor z A hA).at' 0 := by
  induction B with
  | nil =>
    have e : (R.rotor z [] hB).at' 0 = 1 := R.rotor_nil
    rw [e,sort,List.map_nil,List.prod_nil,scalar_one',mul_one,mul_one,one_mul,one_mul]
  | cons i B ih =>
    obtain ⟨hi,hB'⟩ := List.nodup_cons.mp hB
    have h := ih hB' fun j hj => hAB j (List.mem_cons_of_mem i hj)
    have hm : R.move W i A ∈ R.commutant B := fun j hj X =>
      R.move_commutant (i:=i) (j:=j) (fun e => hi (by rw [← e]; exact hj)) (hAB j (List.mem_cons_of_mem i hj)) X
    have hc := (R.rotor_scalar (z:=z) hB' hm).eq
    have hp := R.move_pass hz hA (hAB i List.mem_cons_self)
    have hs : Commute (scalar (R.sort W A B)) (((Rotor.single (R.size i/z) (R.size i)).lift (R.put i)).at' 0) := by
      have hf (X : Mat (SymIdx 2 (R.size i))) : Commute (R.sort W A B) (R.put i X) := by
        refine Commute.list_prod_left _ _ fun y hy => ?_
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact (R.move_commutant (i:=j) (j:=i) (fun e => hi (by rw [e]; exact hj)) (hAB i List.mem_cons_self) X).symm
      rw [Rotor.lift_at]
      change _*_ = _*_
      ext a b : 1
      rw [scalar_left,scalar_right]
      exact hf _
    have e₁ : R.sort W A (i :: B) = R.move W i A*R.sort W A B := by rw [sort,List.map_cons,List.prod_cons]; rfl
    rw [R.rotor_cons,e₁,scalar_mul]
    generalize (R.rotor z A hA).at' 0 = a at *
    generalize (R.rotor z B hB').at' 0 = b at *
    generalize ((Rotor.single (R.size i/z) (R.size i)).lift (R.put i)).at' 0 = g at *
    generalize scalar (R.move W i A) = m at *
    generalize scalar (R.sort W A B) = s at *
    calc a*(g*b)*(m*s) = a*g*(b*m)*s := by simp only [mul_assoc]
      _ = a*g*m*(b*s) := by rw [← hc]; simp only [mul_assoc]
      _ = m*g*(a*b*s) := by rw [hp]; simp only [mul_assoc]
      _ = m*(g*s)*b*a := by rw [h]; simp only [mul_assoc]
      _ = _ := by rw [← hs.eq]; simp only [mul_assoc]

omit [Nonempty Ω] hz in
theorem commutant_append {A B : List ι} {F : Mat Ω} : F ∈ R.commutant (A++B) ↔ F ∈ R.commutant A ∧ F ∈ R.commutant B :=
  ⟨fun h => ⟨fun i hi => h i (List.mem_append_left _ hi),fun i hi => h i (List.mem_append_right _ hi)⟩,
    fun h i hi => (List.mem_append.mp hi).elim (h.1 i) (h.2 i)⟩

omit [Nonempty Ω] hz in
/-- Restoring the order of some registers does not involve the others. -/
theorem sort_commutant {A B D : List ι} (hA : ∀ i ∈ D, i ∉ A) (hB : ∀ i ∈ D, i ∉ B) : R.sort W A B ∈ R.commutant D := fun i hi X => by
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  exact R.move_commutant (i:=j) (j:=i) (fun e => hB i hi (by rw [e]; exact hj)) (hA i hi) X

omit hz in
theorem rotor_commutant {L D : List ι} (h : L.Nodup) (hD : ∀ i ∈ D, i ∉ L) (a b : Fin 2) : (R.rotor z L h).at' 0 a b ∈ R.commutant D := fun i hi X =>
  (R.rotor_both h (R.put_commutant (hD i hi) X) a b).1

omit [Nonempty Ω] hz in
theorem commutant_mul {L : List ι} {F F' : Mat Ω} (h : F ∈ R.commutant L) (h' : F' ∈ R.commutant L) : F*F' ∈ R.commutant L :=
  fun i hi X => (h i hi X).mul_right (h' i hi X)

omit hz in
theorem rotor_unit {L : List ι} (h : L.Nodup) : ‖flatten ((R.rotor z L h).at' 0)‖ ≤ 1 :=
  norm_isometry (U:=flatten ((R.rotor z L h).at' 0)) (by rw [Rotor.at_zero]; exact (R.rotor z L h).unit)

omit hz in
/-- After the insertion of new registers, a turned operator almost commutes with the rotation of the longer list. -/
theorem drift_insert {A T : List ι} (h : (A++T).Nodup) (hw : R.weight z T ≤ 1) {Z : Block (Mat Ω)} (hZ : ∀ l i, Z l i ∈ R.commutant T)
    {a μ : ℝ} (ha : ∀ l i, Rotor.drift (Z l i) ((R.rotor z A (List.nodup_append.mp h).1).at' 0) ≤ a) (hμ : ∀ l i, normalizedHS (Z l i) ≤ μ) (j k : Fin 2) :
    Rotor.drift (turned ((R.rotor z T (List.nodup_append.mp h).2.1).at' 0) Z j k) ((R.rotor z (A++T) h).at' 0) ≤ 4*a+80*(64*R.weight z T)*μ := by
  obtain ⟨hA,hT,hAT⟩ := List.nodup_append.mp h
  let gT := (R.rotor z T hT).at' 0
  let gA := (R.rotor z A hA).at' 0
  let F := turned gT Z j k
  have e : (R.rotor z (A++T) h).at' 0 = gA*gT := R.rotor_append h
  have b₂ : Rotor.drift F gA ≤ 4*a := by
    refine drift_outer (fun i j => (R.rotor z T hT).entry_norm i j) (fun x y k l => ?_) ha j k
    have k₁ : gT k l ∈ R.commutant A := R.rotor_commutant hT (fun i hi hh => hAT i hi i hh rfl) k l
    exact ⟨(R.rotor_both hA k₁ x y).1.symm,(R.rotor_both hA (R.commutant_star k₁) x y).1.symm⟩
  have b₃ : Rotor.drift F gT ≤ 80*(64*R.weight z T)*μ :=
    drift_inner (R.weight_nonneg z T) hw (by norm_num) (R.rotor z T hT) (fun l i x y => R.rotor_both hT (hZ l i) x y) hμ j k
  have n₂ : ‖flatten gA‖ ≤ 1 := R.rotor_unit hA
  have n₃ : ‖flatten gT‖ ≤ 1 := R.rotor_unit hT
  have d₁ := Rotor.drift_nonneg F gT
  have d₂ := Rotor.drift_nonneg F gA
  rw [e]
  calc _ ≤ 1*Rotor.drift F gT+Rotor.drift F gA*1 := (Rotor.drift_mul F gA gT).trans (by gcongr)
    _ ≤ 1*(80*(64*R.weight z T)*μ)+4*a*1 := by gcongr
    _ = _ := by ring

/-- Restoring the order of the registers, and adding registers that are not used, does not increase the commutators. -/
theorem drift_reorder {A H T : List ι} (h : (H++(T++A)).Nodup) {F : Mat Ω} (hF : F ∈ R.commutant H) :
    Rotor.drift ((R.sort W A T)ᴴ*F*R.sort W A T) ((R.rotor z (H++(T++A)) h).at' 0) ≤
      Rotor.drift F ((R.rotor z (A++T) (List.perm_append_comm.nodup_iff.mp (List.nodup_append.mp h).2.1)).at' 0) := by
  obtain ⟨hH,hTA',hHTA⟩ := List.nodup_append.mp h
  obtain ⟨hT,hA,hTA₀⟩ := List.nodup_append.mp hTA'
  have hTA (i : ι) (hi : i ∈ T) : i ∉ A := fun hh => hTA₀ i hi i hh rfl
  have hHA (i : ι) (hi : i ∈ H) : i ∉ A := fun hh => hHTA i hi i (List.mem_append_right _ hh) rfl
  have hHT (i : ι) (hi : i ∈ H) : i ∉ T := fun hh => hHTA i hi i (List.mem_append_left _ hh) rfl
  let gH := (R.rotor z H hH).at' 0
  let gT := (R.rotor z T hT).at' 0
  let gA := (R.rotor z A hA).at' 0
  let S := R.sort W A T
  have hS : Sᴴ*S = 1 := R.sort_unit W hTA
  have hS' : S*Sᴴ = 1 := mul_eq_one_comm.mp hS
  have e₁ : (R.rotor z (A++T) (List.perm_append_comm.nodup_iff.mp hTA')).at' 0 = gA*gT := R.rotor_append _
  have e₂ : (R.rotor z (H++(T++A)) h).at' 0 = gH*(gT*gA) := by
    have k₁ : (R.rotor z (H++(T++A)) h).at' 0 = gH*(R.rotor z (T++A) hTA').at' 0 := R.rotor_append h
    have k₂ : (R.rotor z (T++A) hTA').at' 0 = gT*gA := R.rotor_append hTA'
    rw [k₁,k₂]
  have hSH : Commute (scalar S) gH := R.rotor_scalar hH (R.sort_commutant hHA hHT)
  have hp := R.sort_pass hz hA hT hTA
  have e₃ : scalar S*(gH*(gT*gA))*scalar Sᴴ = gH*(gA*gT) := by
    have hs : scalar S*scalar Sᴴ = 1 := by rw [← scalar_mul,hS',scalar_one']
    calc _ = gH*(scalar S*gT*gA)*scalar Sᴴ := by rw [← mul_assoc,hSH.eq]; simp only [mul_assoc]
      _ = gH*(gA*gT*scalar S)*scalar Sᴴ := by rw [← hp]
      _ = gH*(gA*gT)*(scalar S*scalar Sᴴ) := by simp only [mul_assoc]
      _ = _ := by rw [hs,mul_one]
  have b₁ : Rotor.drift F gH = 0 := drift_zero fun i j => (R.rotor_both hH hF i j).1
  have n₁ : ‖flatten gH‖ ≤ 1 := R.rotor_unit hH
  rw [e₁,e₂,drift_turn F hS',e₃]
  refine (Rotor.drift_mul F gH (gA*gT)).trans ?_
  rw [b₁,zero_mul,add_zero]
  exact mul_le_of_le_one_left (Rotor.drift_nonneg _ _) n₁

end Registers
end Kpz.ThermalCorrected
