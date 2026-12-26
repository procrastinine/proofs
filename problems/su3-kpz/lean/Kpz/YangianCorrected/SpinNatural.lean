import Kpz.YangianCorrected.SpinPower
import Kpz.YangianCorrected.JointSolution

/-!
# Equivariant maps between products of doublets

A map between two products of doublets that commutes with the total spin
also commutes with the tensor powers of a two by two matrix of determinant
one over any commutative algebra. If the numbers of doublets differ by an
even number, singlet pairs are added to the smaller product. If they differ
by an odd number the map vanishes.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix Finset
namespace Kpz.Yangian.Corrected.Spin
open Fundamental

variable {C : Type*} [CommRing C] [Algebra ℂ C]
variable {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- Commutation with the total spin, for all generators of trace zero. -/
def Respects (Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ) : Prop :=
  ∀ x : Block ℂ, tr x = 0 → whole ν x*Y = Y*whole κ x

abbrev extend (C : Type*) [CommRing C] [Algebra ℂ C] {m n : Type*} (Y : Matrix m n ℂ) : Matrix m n C :=
  Y.map (algebraMap ℂ C)

theorem extend_mul {l m n : Type*} [Fintype m] (X : Matrix l m ℂ) (Y : Matrix m n ℂ) :
    extend C (X*Y) = extend C X*extend C Y := Matrix.map_mul

theorem extend_one {n : Type*} [DecidableEq n] : extend C (1 : Matrix n n ℂ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem extend_site (i : κ) (x : Block ℂ) : extend C (site i x) = site i (extend C x) := by
  ext y z
  simp only [Matrix.map_apply,site_apply,map_mul,map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Matrix.one_apply,Matrix.one_apply]
  split_ifs <;> simp

theorem extend_whole (x : Block ℂ) : extend C (whole κ x) = whole κ (extend C x) := by
  rw [whole,whole]
  ext y z
  simp only [Matrix.map_apply,Matrix.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← extend_site]
    rfl

theorem whole_add (a b : Block C) : whole κ (a+b) = whole κ a+whole κ b := by
  simp only [whole,site_add,Finset.sum_add_distrib]

theorem whole_smul (c : C) (a : Block C) : whole κ (c•a) = c•whole κ a := by
  simp only [whole,site_smul,Finset.smul_sum]

theorem whole_one : whole κ (1 : Block C) = (Fintype.card κ:C)•1 := by
  simp only [whole,site_one,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul C]

/-- Equal numbers of doublets. -/
theorem Respects.square {Y : Matrix (κ → Fin 2) (κ → Fin 2) ℂ} (h : Respects Y) (a : Block C) :
    tensor (fun _ => a)*extend C Y = extend C Y*tensor fun _ => a := by
  have ht (x : Block ℂ) : Commute (extend C Y) (whole κ (extend C x)) := by
    let c := (2:ℂ)⁻¹*tr x
    have hx : x = (x-c•1)+c•1 := by rw [sub_add_cancel]
    have hz : tr (x-c•1) = 0 := by
      simp only [tr,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,c]
      ring
    have h₁ : Commute Y (whole κ x) := by
      rw [hx,whole_add,whole_smul,whole_one]
      exact Commute.add_right (h _ hz).symm (((Commute.one_right Y).smul_right _).smul_right _)
    have h₂ := congrArg (extend C) h₁.eq
    rwa [extend_mul,extend_mul,extend_whole] at h₂
  refine (commute_power a fun n => ?_).eq.symm
  have he : a^n = ∑ i, ∑ j, (a^n) i j • extend C (Matrix.single i j (1:ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two,Matrix.single_apply]
  have hs (s : Finset (Fin 2)) (f : Fin 2 → Block C) : whole κ (∑ i ∈ s, f i) = ∑ i ∈ s, whole κ (f i) := by
    let g : Block C →+ Matrix (κ → Fin 2) (κ → Fin 2) C :=
      AddMonoidHom.mk' (whole κ) whole_add
    exact map_sum g f s
  rw [he,hs]
  simp only [hs,whole_smul]
  exact Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (ht _).smul_right _

/-- Renaming the positions. -/
def rename (e : κ ≃ ν) : (κ → Fin 2) ≃ (ν → Fin 2) := e.arrowCongr (Equiv.refl _)

theorem tensor_rename (e : κ ≃ ν) (f : ν → Block C) :
    (tensor f).submatrix (rename e) (rename e) = tensor (f ∘ e) := by
  ext x y
  simp only [Matrix.submatrix_apply,tensor,Matrix.of_apply,Function.comp_apply]
  rw [← Equiv.prod_comp e]
  simp [rename]

theorem whole_rename (e : κ ≃ ν) (a : Block C) :
    (whole ν a).submatrix (rename e) (rename e) = whole κ a := by
  have h (i : κ) : (site (e i) a).submatrix (rename e) (rename e) = site i a := by
    rw [site,tensor_rename,site]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.comp_apply,Pi.mulSingle_eq_of_ne hj,
        Pi.mulSingle_eq_of_ne (fun hh => hj (e.injective hh))]
  rw [whole,whole,← Equiv.sum_comp e,← Finset.sum_congr rfl fun i _ => h i]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.sum_apply]

theorem Respects.equal {Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ} (h : Respects Y)
    (e : κ ≃ ν) (a : Block C) :
    tensor (fun _ => a)*extend C Y = extend C Y*tensor fun _ => a := by
  have hs : Respects (Y.submatrix (rename e) id : Matrix (κ → Fin 2) (κ → Fin 2) ℂ) := by
    intro x hx
    have hh := congrArg (fun Z => Matrix.submatrix Z (rename e) id) (h x hx)
    rw [← Matrix.submatrix_mul_equiv _ _ _ (rename e),whole_rename,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id] at hh
    exact hh
  have hh := hs.square a
  have e₁ : extend C (Y.submatrix (rename e) id) = (extend C Y).submatrix (rename e) id := rfl
  have e₂ : (tensor fun _ : κ => a) =
      (tensor fun _ : ν => a).submatrix (rename e) (rename e) := (tensor_rename e fun _ => a).symm
  rw [e₁] at hh
  nth_rw 1 [e₂] at hh
  rw [Matrix.submatrix_mul_equiv] at hh
  have e₃ : (extend C Y).submatrix (rename e) id*tensor (fun _ => a) =
      (extend C Y*tensor fun _ => a).submatrix (rename e) id := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
  rw [e₃] at hh
  ext x y
  have := congrFun (congrFun hh ((rename e).symm x)) y
  simpa using this

/-- The invariant vector of two doublets. -/
def singlet (u : Fin 2 → Fin 2) : C := (!![0,1;-1,0] : Block C) (u 0) (u 1)

theorem sum_two (f : (Fin 2 → Fin 2) → C) :
    ∑ u, f u = f ![0,0]+f ![0,1]+(f ![1,0]+f ![1,1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rfl

theorem tensor_singlet (a : Block C) : (tensor fun _ : Fin 2 => a) *ᵥ singlet =
    (a 0 0*a 1 1-a 0 1*a 1 0) • singlet := by
  funext u
  simp only [Matrix.mulVec,dotProduct,sum_two,tensor,Matrix.of_apply,Fin.prod_univ_two,singlet,
    Pi.smul_apply,smul_eq_mul]
  generalize u 0 = i
  generalize u 1 = j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem whole_singlet (x : Block C) : whole (Fin 2) x *ᵥ singlet = tr x • singlet := by
  funext u
  simp only [Matrix.mulVec,dotProduct,sum_two,whole,Fin.sum_univ_two,Matrix.add_apply,site,tensor,
    Matrix.of_apply,Fin.prod_univ_two,singlet,Pi.smul_apply,smul_eq_mul,tr]
  generalize u 0 = i
  generalize u 1 = j
  fin_cases i <;> fin_cases j <;> simp [Pi.mulSingle_eq_of_ne] <;> ring

/-- A map with an additional invariant pair in its target. -/
def pad (Y : Matrix (ν → Fin 2) (κ → Fin 2) C) : Matrix (ν ⊕ Fin 2 → Fin 2) (κ → Fin 2) C :=
  Matrix.of fun z x => Y (z ∘ Sum.inl) x * singlet (z ∘ Sum.inr)

variable {μ : Type} [Fintype μ] [DecidableEq μ]

def both (A : Matrix (ν → Fin 2) (ν → Fin 2) C) (D : Matrix (μ → Fin 2) (μ → Fin 2) C) :
    Matrix (ν ⊕ μ → Fin 2) (ν ⊕ μ → Fin 2) C :=
  Matrix.of fun z w => A (z ∘ Sum.inl) (w ∘ Sum.inl) * D (z ∘ Sum.inr) (w ∘ Sum.inr)

theorem tensor_both (f : ν ⊕ μ → Block C) :
    tensor f = both (tensor (f ∘ Sum.inl)) (tensor (f ∘ Sum.inr)) := by
  ext z w
  simp only [tensor,both,Matrix.of_apply,Fintype.prod_sum_type,Function.comp_apply]

theorem whole_both (x : Block C) : whole (ν ⊕ μ) x = both (whole ν x) 1+both 1 (whole μ x) := by
  have h₁ (i : ν) : site (Sum.inl i : ν ⊕ μ) x = both (site i x) 1 := by
    have e₁ : (Pi.mulSingle (Sum.inl i : ν ⊕ μ) x : ν ⊕ μ → Block C) ∘ Sum.inl =
        Pi.mulSingle i x := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.comp_apply,Pi.mulSingle_eq_of_ne hj,
          Pi.mulSingle_eq_of_ne (fun h => hj (Sum.inl_injective h))]
    have e₂ : (Pi.mulSingle (Sum.inl i : ν ⊕ μ) x : ν ⊕ μ → Block C) ∘ Sum.inr = 1 := by
      funext j
      rw [Function.comp_apply,Pi.mulSingle_eq_of_ne (by simp)]
      rfl
    rw [site,tensor_both,e₁,e₂,tensor_one]
    rfl
  have h₂ (i : μ) : site (Sum.inr i : ν ⊕ μ) x = both 1 (site i x) := by
    have e₁ : (Pi.mulSingle (Sum.inr i : ν ⊕ μ) x : ν ⊕ μ → Block C) ∘ Sum.inr =
        Pi.mulSingle i x := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.comp_apply,Pi.mulSingle_eq_of_ne hj,
          Pi.mulSingle_eq_of_ne (fun h => hj (Sum.inr_injective h))]
    have e₂ : (Pi.mulSingle (Sum.inr i : ν ⊕ μ) x : ν ⊕ μ → Block C) ∘ Sum.inl = 1 := by
      funext j
      rw [Function.comp_apply,Pi.mulSingle_eq_of_ne (by simp)]
      rfl
    rw [site,tensor_both,e₁,e₂,tensor_one]
    rfl
  rw [whole,Fintype.sum_sum_type]
  simp only [h₁,h₂]
  ext z w
  simp only [whole,Matrix.add_apply,Matrix.sum_apply,both,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]

theorem both_pad (A : Matrix (ν → Fin 2) (ν → Fin 2) C) (D : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) C)
    (Y : Matrix (ν → Fin 2) (κ → Fin 2) C) (z : ν ⊕ Fin 2 → Fin 2) (x : κ → Fin 2) :
    (both A D*pad Y) z x = (A*Y) (z ∘ Sum.inl) x * (D *ᵥ singlet) (z ∘ Sum.inr) := by
  rw [Matrix.mul_apply,← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow ν (Fin 2) (Fin 2)).symm,
    Fintype.sum_prod_type,Matrix.mul_apply,Matrix.mulVec,dotProduct,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
  change A _ y*D _ u*(Y y x*singlet u) = _
  ring

theorem extend_pad (Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ) : extend C (pad Y) = pad (extend C Y) := by
  ext z x
  simp only [Matrix.map_apply,pad,Matrix.of_apply,map_mul,singlet]
  congr 1
  generalize (z ∘ Sum.inr) 0 = i
  generalize (z ∘ Sum.inr) 1 = j
  fin_cases i <;> fin_cases j <;> simp

theorem pad_mul (Y : Matrix (ν → Fin 2) (κ → Fin 2) C) (Z : Matrix (κ → Fin 2) (κ → Fin 2) C) :
    pad Y*Z = pad (Y*Z) := by
  ext z x
  simp only [Matrix.mul_apply,pad,Matrix.of_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Respects.pad {Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ} (h : Respects Y) :
    Respects (Spin.pad Y) := by
  intro x hx
  rw [whole_both,Matrix.add_mul,pad_mul,← h x hx]
  ext z y
  rw [Matrix.add_apply,both_pad,both_pad,whole_singlet,hx,one_mulVec]
  simp [Spin.pad]

/-- The number of doublets in the source exceeds that in the target by an even number. -/
theorem Respects.even {a : Block C} (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1) (k : ℕ) :
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] {Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ}, Respects Y →
      Fintype.card κ = Fintype.card ν+2*k →
      tensor (fun _ => a)*extend C Y = extend C Y*tensor fun _ => a := by
  induction k with
  | zero => exact fun h hc => h.equal (Fintype.equivOfCardEq (by simpa using hc)) a
  | succ k ih =>
    intro ν _ _ Y h hc
    have hh := ih h.pad (by rw [Fintype.card_sum,Fintype.card_fin]; omega)
    rw [extend_pad,pad_mul,tensor_both] at hh
    ext y x
    have := congrFun (congrFun hh (Sum.elim y ![0,1])) x
    rw [both_pad] at this
    have ht : (tensor ((fun _ : ν ⊕ Fin 2 => a) ∘ Sum.inr)) *ᵥ singlet = singlet := by
      have := tensor_singlet a
      rw [ha,one_smul] at this
      exact this
    rw [ht] at this
    have e₁ : (fun _ : ν ⊕ Fin 2 => a) ∘ Sum.inl = fun _ => a := rfl
    rw [e₁] at this
    simpa [Spin.pad,singlet] using this

theorem site_transpose (i : κ) (a : Block C) : (site i a)ᵀ = site i aᵀ := by
  ext x y
  rw [Matrix.transpose_apply,site_apply,site_apply,Matrix.transpose_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Matrix.one_apply,Matrix.one_apply]
  simp only [eq_comm]

theorem whole_transpose (a : Block C) : (whole κ a)ᵀ = whole κ aᵀ := by
  simp only [whole,Matrix.transpose_sum,site_transpose]

theorem Respects.transpose {Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ} (h : Respects Y) :
    Respects Yᵀ := by
  intro x hx
  have hh := congrArg Matrix.transpose (h xᵀ (by simpa [tr] using hx))
  rw [Matrix.transpose_mul,Matrix.transpose_mul,whole_transpose,whole_transpose,
    Matrix.transpose_transpose] at hh
  exact hh.symm

theorem whole_diagonal (d : Fin 2 → C) :
    whole κ (Matrix.diagonal d) = Matrix.diagonal fun y => ∑ i, d (y i) := by
  ext x y
  rw [whole,Matrix.sum_apply,Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [site_apply]
    simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [site_apply]
    by_cases hi : x i = y i
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      have hji : j ≠ i := fun hh => hj (by rw [hh,hi])
      have hz : ∏ j ∈ univ.erase i, (1 : Block C) (x j) (y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji,mem_univ j⟩) (Matrix.one_apply_ne hj)
      rw [hz,mul_zero]
    · rw [Matrix.diagonal_apply_ne _ hi,zero_mul]

/-- The weights of two products of doublets of different parity are different. -/
theorem Respects.parity {Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ} (h : Respects Y)
    (hp : Fintype.card κ % 2 ≠ Fintype.card ν % 2) : Y = 0 := by
  let d (u : Fin 2) : ℂ := 1-2*((u:ℕ):ℂ)
  have hh := h (Matrix.diagonal d) (by simp [tr,d]; norm_num)
  rw [whole_diagonal,whole_diagonal] at hh
  ext x y
  have he := congrFun (congrFun hh x) y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  by_contra hY
  rw [mul_comm] at he
  have h₁ := mul_left_cancel₀ hY he
  simp only [d,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,← Nat.cast_sum] at h₁
  have h₂ : (Fintype.card ν:ℤ)-2*((∑ i, (x i:ℕ):ℕ):ℤ) =
      (Fintype.card κ:ℤ)-2*((∑ i, (y i:ℕ):ℕ):ℤ) := by exact_mod_cast h₁
  omega

/-- Equivariant maps commute with the tensor powers of a matrix of determinant one. -/
theorem Respects.natural {Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ} (h : Respects Y) {a : Block C}
    (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1) :
    tensor (fun _ => a)*extend C Y = extend C Y*tensor fun _ => a := by
  by_cases hp : Fintype.card κ % 2 = Fintype.card ν % 2
  · rcases le_total (Fintype.card ν) (Fintype.card κ) with hl | hl
    · exact h.even ha ((Fintype.card κ-Fintype.card ν)/2) (by omega)
    · have ha' : aᵀ 0 0*aᵀ 1 1-aᵀ 0 1*aᵀ 1 0 = 1 := by
        rw [← ha]
        simp only [Matrix.transpose_apply]
        ring
      have hh := congrArg Matrix.transpose
        (h.transpose.even ha' ((Fintype.card ν-Fintype.card κ)/2) (by omega))
      rw [Matrix.transpose_mul,Matrix.transpose_mul] at hh
      have e₁ : (extend C Yᵀ)ᵀ = extend C Y := rfl
      have e₂ (μ : Type) [Fintype μ] [DecidableEq μ] :
          (tensor fun _ : μ => aᵀ)ᵀ = tensor fun _ => a := rfl
      rw [e₁,e₂,e₂] at hh
      exact hh.symm
  · rw [h.parity hp]
    simp [extend]

end Kpz.Yangian.Corrected.Spin
