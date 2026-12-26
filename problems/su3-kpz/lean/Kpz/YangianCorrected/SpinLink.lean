import Kpz.YangianCorrected.DoubletExchange
import Kpz.YangianCorrected.SpinPair
import Kpz.YangianCorrected.HalfSpin
import Kpz.Yangian.MixedLegs

/-!
# Exchange matrices of spin registers

For two registers of any sizes, and at every real rapidity difference
proportional to the difference of the sizes, there is a unitary matrix
that commutes with the total spin and exchanges the two rows. When the
first register is the larger one it is a sum of phases over the sectors
of total spin; in the other order it is the adjoint of the matrix for
the exchanged pair.
-/

noncomputable section
open Matrix hiding scalar
open Finset Complex Kpz.Yangian.Mixed Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.SpinPair
open Kpz.Yangian.Corrected.Rotor (pauli gate)
open Doublet Fundamental Fundamental.Braid Cartesian Symmetric Symmetric.Pair
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

section Coordinates
variable {A : Type*} [Ring A] [Algebra ℂ A]

lemma coordinates_intertwine {X Y : Cartesian A} {M : A} (h : ∀ a, basis X a*M = M*basis Y a) (i : Fin 3) :
    X i*M = M*Y i := by
  have he := h .e
  have hf := h .f
  have hh := h .h
  simp only [basis,add_mul,sub_mul,mul_add,mul_sub,smul_mul_assoc,mul_smul_comm] at he hf hh
  have c (x : A) : I • I • x = -x := by rw [smul_smul,I_mul_I,neg_one_smul]
  have e₀ : X 0*M = M*Y 0 := by linear_combination (norm := module) (2:ℂ)⁻¹ • he+(2:ℂ)⁻¹ • hf
  have e₁ : I • (X 1*M) = I • (M*Y 1) := by linear_combination (norm := module) (2:ℂ)⁻¹ • he-(2:ℂ)⁻¹ • hf
  have e₂ : X 2*M = M*Y 2 := by linear_combination (norm := module) (2:ℂ)⁻¹ • hh
  fin_cases i
  · exact e₀
  · exact smul_right_injective _ I_ne_zero e₁
  · exact e₂

end Coordinates

/-- The spin of the first register of a pair. -/
def fst (s t : ℕ) : Cartesian (PairM (SymIdx 2 s) (SymIdx 2 t)) := fun a => auxHom _ _ (Symmetric.spin s a)

/-- The spin of the second register of a pair. -/
def snd (s t : ℕ) : Cartesian (PairM (SymIdx 2 s) (SymIdx 2 t)) := fun a => siteHom _ _ (Symmetric.spin t a)

lemma fst_eq (s t : ℕ) : fst s t = cartesian (symA s t) := by
  funext a
  fin_cases a <;> simp [fst,Symmetric.spin,cartesian,axes,symA,generators,GlRel.map_g]

lemma snd_eq (s t : ℕ) : snd s t = cartesian (symB s t) := by
  funext a
  fin_cases a <;> simp [snd,Symmetric.spin,cartesian,axes,symB,generators,GlRel.map_g]

lemma fst_snd (s t : ℕ) (a b : Fin 3) : Commute (fst s t a) (snd s t b) := aux_site_comm _ _

/-- The matrix that exchanges a register with a smaller one. -/
def ordered (u : ℝ) (s t : ℕ) : PairM (SymIdx 2 s) (SymIdx 2 t) := linkMatrix (sector s t) ((s:ℝ)-t) (u*((s:ℝ)-t))

theorem ordered_links (u : ℝ) (h : t ≤ s) :
    Links (fst s t) (snd s t) ((u*((s:ℝ)-t):ℝ):ℂ) (ordered u s t) := by
  have hL := sector_ladder h
  have hd : (0:ℝ) ≤ (s:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast h)
  constructor
  · intro a
    rw [fst_eq,snd_eq]
    have hc (b : Axis) : Commute (ordered u s t) (symA s t b+symB s t b) := by
      unfold ordered linkMatrix
      exact Commute.sum_left _ _ _ fun i _ => ((hL.comm i b).symm).smul_left _
    fin_cases a <;> simp only [cartesian,axes,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val]
    · convert ((hc .e).add_right (hc .f)).smul_right (2:ℂ)⁻¹ using 1
      module
    · convert ((hc .e).sub_right (hc .f)).smul_right (-((2:ℂ)⁻¹*I)) using 1
      module
    · convert (hc .h).smul_right (2:ℂ)⁻¹ using 1
      module
  · refine coordinates_intertwine (X := fun a => ((u*((s:ℝ)-t):ℝ):ℂ) • fst s t a-cross (fst s t) (snd s t) a)
      (Y := fun a => ((u*((s:ℝ)-t):ℝ):ℂ) • fst s t a+cross (fst s t) (snd s t) a) fun a => ?_
    have e := hL.link_equation hd (u*((s:ℝ)-t)) a
    have hq : symA s t = basis (fst s t) := by rw [fst_eq,basis_cartesian]
    have hp : symB s t = basis (snd s t) := by rw [snd_eq,basis_cartesian]
    have ht : twist (symA s t) (symB s t) a = (-(2*I)) • basis (cross (fst s t) (snd s t)) a := by
      rw [hq,hp,← double_cross]
      simp only [double,level,Pi.add_apply,Pi.smul_apply]
      module
    have hb (δ z : ℂ) (Q Z : Cartesian (PairM (SymIdx 2 s) (SymIdx 2 t))) :
        basis (fun i => δ • Q i+z • Z i) a = δ • basis Q a+z • basis Z a := by
      cases a <;> simp only [basis] <;> module
    have h₁ := hb ((u*((s:ℝ)-t):ℝ):ℂ) (-1) (fst s t) (cross (fst s t) (snd s t))
    have h₂ := hb ((u*((s:ℝ)-t):ℝ):ℂ) 1 (fst s t) (cross (fst s t) (snd s t))
    simp only [neg_one_smul,one_smul,← sub_eq_add_neg] at h₁ h₂
    rw [h₁,h₂]
    rw [ht,hq] at e
    refine smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_
    dsimp only
    change _ • (_*linkMatrix (sector s t) ((s:ℝ)-t) (u*((s:ℝ)-t))) = _ • (linkMatrix (sector s t) ((s:ℝ)-t) (u*((s:ℝ)-t))*_)
    rw [← smul_mul_assoc,← mul_smul_comm]
    convert e using 2 <;> module

theorem ordered_unitary (u : ℝ) (h : t ≤ s) :
    (ordered u s t)ᴴ*ordered u s t = 1 ∧ ordered u s t*(ordered u s t)ᴴ = 1 := by
  have hd : (0:ℝ) ≤ (s:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast h)
  have hR := sector_resolution h
  have e : (ordered u s t)ᴴ*ordered u s t = 1 := by
    have hs : (ordered u s t)ᴴ = ∑ i : Fin (t+1), star (linkPhase ((s:ℝ)-t) (u*((s:ℝ)-t)) i) • sector s t i := by
      unfold ordered linkMatrix
      rw [conjTranspose_sum]
      exact sum_congr rfl fun i _ => by rw [conjTranspose_smul,← star_eq_conjTranspose,sector_hermitian h]
    rw [hs,Finset.sum_mul,← hR.complete]
    refine sum_congr rfl fun i _ => ?_
    rw [ordered,smul_mul_assoc,hR.link_left,smul_smul,linkPhase_unit hd,one_smul]
  exact ⟨e,mul_eq_one_comm.mp e⟩

section Map
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem Links.map {S T : Cartesian A} {δ : ℂ} {M : A} (k : Links S T δ M) (φ : A →ₐ[ℂ] B) :
    Links (fun a => φ (S a)) (fun a => φ (T a)) δ (φ M) := by
  have hc (a : Fin 3) : cross (fun a => φ (S a)) (fun a => φ (T a)) a = φ (cross S T a) := by
    fin_cases a <;> simp [cross]
  constructor
  · intro a
    rw [← map_add]
    exact (k.total a).map φ
  · intro a
    rw [hc,← map_smul,← map_sub,← map_add,← map_mul,← map_mul,k.relation]

theorem line_map (φ : A →ₐ[ℂ] B) (x : ℂ) (S : Cartesian A) :
    (line x S).map φ = line x fun a => φ (S a) := by
  ext i j
  rw [Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [line,pauli]

end Map

section Swap
variable (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Exchange of the two factors of a tensor product. -/
def swap : PairM α β ≃ₐ[ℂ] PairM β α := reindexAlgEquiv ℂ ℂ (Equiv.prodComm α β)

lemma swap_star (X : PairM α β) : swap α β Xᴴ = (swap α β X)ᴴ := rfl

lemma swap_aux (X : Mat α) : swap α β (auxHom α β X) = siteHom β α X := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change auxHom α β X (j,i) (l,k) = _
  rw [auxHom_apply,siteHom_apply,kronecker_apply,kronecker_apply,mul_comm]

lemma swap_site (X : Mat β) : swap α β (siteHom α β X) = auxHom β α X := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change siteHom α β X (j,i) (l,k) = _
  rw [auxHom_apply,siteHom_apply,kronecker_apply,kronecker_apply,mul_comm]

end Swap

/-- The exchange matrix of two registers. -/
def link (u : ℝ) (s t : ℕ) : PairM (SymIdx 2 s) (SymIdx 2 t) :=
  if t ≤ s then ordered u s t else (swap _ _ (ordered u t s))ᴴ

theorem link_unitary (u : ℝ) (s t : ℕ) : (link u s t)ᴴ*link u s t = 1 ∧ link u s t*(link u s t)ᴴ = 1 := by
  unfold link
  split_ifs with h
  · exact ordered_unitary u h
  · obtain ⟨h₁,h₂⟩ := ordered_unitary u (Nat.le_of_not_le h)
    rw [conjTranspose_conjTranspose]
    constructor
    · rw [← swap_star,← map_mul,h₂,map_one]
    · rw [← swap_star,← map_mul,h₁,map_one]

theorem link_links (u : ℝ) (s t : ℕ) :
    Links (fst s t) (snd s t) ((u*((s:ℝ)-t):ℝ):ℂ) (link u s t) := by
  by_cases h : t ≤ s
  · rw [link,ite_eq_left h]
    exact ordered_links u h
  · have h' := Nat.le_of_not_le h
    obtain ⟨h₁,h₂⟩ := ordered_unitary u h'
    rw [link,ite_eq_right h]
    have k := (ordered_links u h').map (swap (SymIdx 2 t) (SymIdx 2 s)).toAlgHom
    have e₁ : (fun a => (swap (SymIdx 2 t) (SymIdx 2 s)).toAlgHom (fst t s a)) = snd s t :=
      funext fun a => swap_aux _ _ _
    have e₂ : (fun a => (swap (SymIdx 2 t) (SymIdx 2 s)).toAlgHom (snd t s a)) = fst s t :=
      funext fun a => swap_site _ _ _
    rw [e₁,e₂] at k
    have f := k.flip (W := (swap _ _ (ordered u t s))ᴴ) (fun a b => (fst_snd s t b a).symm)
      (by change _*swap _ _ _ = 1; rw [← swap_star,← map_mul,h₁,map_one])
      (by change swap _ _ _*_ = 1; rw [← swap_star,← map_mul,h₂,map_one])
    convert f using 1
    push_cast
    ring

theorem link_exchange (u : ℝ) (s t : ℕ) {x y : ℂ} (hx : x-y = ((u*((s:ℝ)-t):ℝ):ℂ)) :
    scalar (link u s t)*(line x (fst s t)*line y (snd s t)) = line y (snd s t)*line x (fst s t)*scalar (link u s t) := by
  have k := link_links u s t
  have hc (r : ℕ) := Symmetric.casimir r
  refine k.exchange (fst_snd s t) (dot_commute (fst_snd s t) ⟨(s:ℂ)*((s:ℂ)+2)/4,?_⟩
    ⟨(t:ℂ)*((t:ℂ)+2)/4,?_⟩ k.total) hx
  · simp only [fst,← map_mul,← map_sum,hc,map_smul,map_one]
  · simp only [snd,← map_mul,← map_sum,hc,map_smul,map_one]

theorem gate_line (s : ℕ) (x : ℂ) : gate s x = line x (Symmetric.spin s) := rfl

/-- Exchange of the rows of two registers at one doublet. -/
theorem link_cross (u : ℝ) (s t : ℕ) {x y : ℂ} (hx : x-y = ((u*((s:ℝ)-t):ℝ):ℂ)) :
    emb12 (link u s t)*emb13 (flatten (gate s x))*emb23 (flatten (gate t y)) =
      emb23 (flatten (gate t y))*emb13 (flatten (gate s x))*emb12 (link u s t) := by
  have e₁ : flatten (line x (fst s t)) = Mixed.left _ _ _ (flatten (gate s x)) := by
    rw [gate_line]
    exact congrArg flatten (line_map (auxHom (SymIdx 2 s) (SymIdx 2 t)) x (Symmetric.spin s)).symm
  have e₂ : flatten (line y (snd s t)) = Mixed.right _ _ _ (flatten (gate t y)) := by
    rw [gate_line]
    exact congrArg flatten (line_map (siteHom (SymIdx 2 s) (SymIdx 2 t)) y (Symmetric.spin t)).symm
  have h := congrArg flatten (link_exchange u s t hx)
  rw [map_mul,map_mul,map_mul,map_mul,flatten_scalar,e₁,e₂] at h
  have h' := congrArg (reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc (SymIdx 2 s) (SymIdx 2 t) (Fin 2))) h
  have hf := as_first (γ := Fin 2) (link u s t)
  change reindexAlgEquiv ℂ ℂ _ (auxHom _ _ _) = _ at hf
  rw [map_mul,map_mul,map_mul,map_mul,hf,as_left,as_right] at h'
  rw [mul_assoc]
  exact h'

end Kpz.Yangian.Corrected.SpinPair
