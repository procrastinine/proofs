import Kpz.Hubbard.Energy

/-!
# The commutator of the energy with the corrected spin charge

The commutator of the hops with the sum of the currents is a calculation for one particle and leaves the first and the last spin. The commutator of the hops with the ordered pairs of spins
contains only the two spins of a bond, and it cancels the commutator of the interaction with the current of this bond.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.ThermalState Kpz.Yangian.Corrected Kpz.Rows Kpz.Setting Kpz.ThermalTransport.FiniteRow.SpinMoment
open Axis Complex
open scoped Kronecker
open Kpz.Yangian (One)
open Kpz.ThermalTransport.FiniteRow (Pattern Completion Isotropic siteOp)
open Kpz.ThermalTransport.FiniteRow.Pattern (spinAt)
attribute [local instance 100] LieRing.ofAssociativeRing

section Matrices
variable (k : ℕ)

/-- The hops of a chain as a matrix on the positions. -/
def hopMatrix : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := ∑ x : Fin k, (single x.castSucc x.succ 1+single x.succ x.castSucc 1)

/-- The current of a chain as a matrix on the positions. -/
def currentMatrix : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := ∑ x : Fin k, (single x.castSucc x.succ (-1)+single x.succ x.castSucc 1)

theorem hop_current : hopMatrix k*currentMatrix k-currentMatrix k*hopMatrix k = (2:ℂ)•(single 0 0 1-single (Fin.last k) (Fin.last k) 1) := by
  let B : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := ∑ x : Fin k, single x.castSucc x.succ 1
  let C : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := ∑ x : Fin k, single x.succ x.castSucc 1
  have h₁ : hopMatrix k = B+C := sum_add_distrib
  have h₂ : currentMatrix k = C-B := by
    rw [currentMatrix,sum_add_distrib,sub_eq_add_neg,add_comm C (-B)]
    congr 1
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => ((singleAddMonoidHom _ _).map_neg (1:ℂ))
  have h₃ : B*C = ∑ x : Fin k, single x.castSucc x.castSucc 1 := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,sum_eq_single x (fun y _ hy => single_mul_single_of_ne _ _ _ _ (fun h => hy (Fin.succ_injective _ h).symm) _) (fun h => (h (mem_univ x)).elim),
      single_mul_single_same,one_mul]
  have h₄ : C*B = ∑ x : Fin k, single x.succ x.succ 1 := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,sum_eq_single x (fun y _ hy => single_mul_single_of_ne _ _ _ _ (fun h => hy (Fin.castSucc_injective _ h).symm) _) (fun h => (h (mem_univ x)).elim),
      single_mul_single_same,one_mul]
  have h₅ : B*C+single (Fin.last k) (Fin.last k) 1 = single 0 0 1+C*B := by
    rw [h₃,h₄,← Fin.sum_univ_castSucc (f:=fun x : Fin (k+1) => (single x x 1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)),
      ← Fin.sum_univ_succ (f:=fun x : Fin (k+1) => (single x x 1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ))]
  have h₆ : single 0 0 1-single (Fin.last k) (Fin.last k) 1 = B*C-C*B := by rw [sub_eq_sub_iff_add_eq_add,← h₅]
  rw [h₁,h₂,h₆,two_smul]
  noncomm_ring

end Matrices

section Modes
variable {P A : Type*} [Fintype P] [DecidableEq P] [Ring A] [Algebra ℂ A] (m : Modes (P × Fin 2) A)

/-- The commutator of an operator that does not change the spin with the three operators of a matrix on the positions. -/
theorem triple_scalar (M N : Matrix P P ℂ) (a : Axis) : ⁅m.quad (M ⊗ₖ 1),m.triple N a⁆ = m.triple (M*N-N*M) a := by
  rw [Modes.triple_apply,Modes.quad_commutator,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Modes.triple_apply]
  congr 1
  ext x y
  simp only [Matrix.sub_apply,kroneckerMap_apply,sub_mul]

end Modes

variable (U μ : ℝ) (k : ℕ)

/-- The spins of a chain. -/
def spins (n : ℕ) : ℕ → Triple (Obs 4 n) := fun x => Cartesian.basis (spinAt spin n x)

theorem spins_site {n x : ℕ} (hx : x < n) : spins n x = (modes n).triple (single ⟨x,hx⟩ ⟨x,hx⟩ 1) := chain_site 1 0 hx

theorem spins_loc (n x : ℕ) (a : Axis) : spins n x a = if h : x < n then loc ⟨x,h⟩ (cast (spinTable a)) else 0 := by
  split
  · rename_i h
    rw [spins_site h,triple_site,one_smul]
  · rename_i h
    have h₀ : spinAt spin n x = 0 := funext fun i => dite_eq_right h
    rw [spins,h₀]
    cases a <;> simp [Cartesian.basis]

theorem spins_pair {n x : ℕ} (hx : x+2 ≤ n) : spins n x = image hx leftTable ∧ spins n (x+1) = image hx rightTable :=
  ⟨(spins_site (by omega)).trans (image_left_triple hx).symm,(spins_site (by omega)).trans (image_right_triple hx).symm⟩

/-- The commutator of the hops of a bond with the ordered pairs of spins contains only the pair on this bond. -/
theorem hops_ordered {n x : ℕ} (hx : x+2 ≤ n) (a : Axis) : ⁅pairHom hx kin,ordered (spins n) 0 n a⁆ = ⁅pairHom hx kin,image hx orderTable a⁆ := by
  let K : Triple (Obs 4 n) := fun _ => pairHom hx kin
  have far (y : ℕ) (hy : y < x ∨ x+2 ≤ y) : Apart K (spins n y) := fun _ b => by
    rw [spins_loc]
    exact sub_eq_zero.mpr (Kpz.ThermalTransport.FiniteRow.pad_avoid hx (base kin) y hy (cast (spinTable b))).eq
  have near : Apart K (total (spins n) x (x+2)) := fun _ b => by
    rw [total_two,(spins_pair hx).1,(spins_pair hx).2]
    change ⁅pairHom hx kin,pairHom hx (leftTable b)+pairHom hx (rightTable b)⁆ = 0
    have h (X : Pair) (hX : com kin X = 0) : ⁅pairHom hx kin,pairHom hx X⁆ = 0 := by
      rw [Ring.lie_def,← map_mul,← map_mul,← map_sub]
      exact (congrArg _ hX).trans (map_zero _)
    rw [← map_add]
    cases b
    · exact h _ pair_conserved.2.2.2.1
    · exact h _ pair_conserved.2.2.2.2.1
    · exact h _ pair_conserved.2.2.2.2.2.1
  have h₁ : Apart K (total (spins n) 0 x) := apart_total fun y _ hy => far y (.inl hy)
  have h₂ : Apart K (total (spins n) (x+2) n) := apart_total fun y hy _ => far y (.inr hy)
  have h₃ : Apart K (total (spins n) x n) := by rw [total_join _ (by omega : x ≤ x+2) hx]; exact near.add h₂
  have h₄ : Apart K (ordered (spins n) 0 x) := apart_ordered fun y _ hy => far y (.inl hy)
  have h₅ : Apart K (ordered (spins n) (x+2) n) := apart_ordered fun y hy _ => far y (.inr hy)
  have h₆ := h₁.twist h₃ e a
  have h₇ := near.twist h₂ e a
  have h₈ := h₄ e a
  have h₉ := h₅ e a
  change ⁅pairHom hx kin,_⁆ = 0 at h₆ h₇ h₈ h₉
  rw [ordered_join _ (Nat.zero_le x) (by omega : x ≤ n),ordered_join _ (by omega : x ≤ x+2) hx,ordered_two,(spins_pair hx).1,(spins_pair hx).2,← image_twist]
  simp only [Pi.add_apply,lie_add,h₆,h₇,h₈,h₉,zero_add,add_zero]

/-- The interaction of a chain commutes with the ordered pairs of spins. -/
theorem onsite_ordered (n : ℕ) (a : Axis) : ⁅∑ y : Fin n, loc y (onsite U μ),ordered (spins n) 0 n a⁆ = 0 := by
  refine apart_ordered (q:=fun _ => ∑ y : Fin n, loc y (onsite U μ)) (fun x _ hx => fun _ b => ?_) e a
  rw [spins_loc,dite_eq_left hx]
  refine sub_eq_zero.mpr (Commute.sum_left _ _ _ fun y _ => ?_).eq
  by_cases hy : y = ⟨x,hx⟩
  · rw [hy]
    change loc _ _*loc _ _ = loc _ _*loc _ _
    rw [loc_mul_loc,loc_mul_loc,(onsite_table U μ b).eq]
  · exact loc_comm hy _ _

/-- The commutator of the interaction with the current of a bond. -/
theorem onsite_current {n x : ℕ} (hx : x+2 ≤ n) (a : Axis) :
    ⁅∑ y : Fin n, loc y (onsite U μ),image hx currentTable a⁆ = ((U:ℂ)/2)•⁅pairHom hx kin,image hx orderTable a⁆ := by
  have h₁ : ⁅∑ y : Fin n, loc y (onsite U μ),image hx currentTable a⁆ =
      ⁅loc (⟨x,by omega⟩ : Fin n) (onsite U μ),image hx currentTable a⁆+⁅loc (⟨x+1,by omega⟩ : Fin n) (onsite U μ),image hx currentTable a⁆ := by
    rw [sum_lie]
    refine sum_eq_add (⟨x,by omega⟩ : Fin n) ⟨x+1,by omega⟩ (by simp) (fun y _ hy => ?_) (fun h => (h (mem_univ _)).elim) (fun h => (h (mem_univ _)).elim)
    have hv : y.val < x ∨ x+2 ≤ y.val := by
      have h₁ : y.val ≠ x := fun h => hy.1 (Fin.ext h)
      have h₂ : y.val ≠ x+1 := fun h => hy.2 (Fin.ext h)
      omega
    have h := (Kpz.ThermalTransport.FiniteRow.pad_avoid hx (base (currentTable a)) y.val hv (onsite U μ)).symm.eq
    rw [dite_eq_left y.isLt] at h
    exact sub_eq_zero.mpr h
  have h₂ : loc (⟨x,by omega⟩ : Fin n) (onsite U μ)+loc (⟨x+1,by omega⟩ : Fin n) (onsite U μ) =
      ((U:ℂ)/4)•pairHom hx (left parity+right parity)-(μ:ℂ)•pairHom hx (left charge+right charge) := by
    simp only [map_add,pairHom_left,pairHom_right,onsite,loc_sub,loc_smul,smul_add]
    abel
  have h₃ : com (left charge+right charge) (currentTable a) = 0 := by
    cases a
    exacts [pair_conserved.1,pair_conserved.2.1,pair_conserved.2.2.1]
  have h₄ : com (left parity+right parity) (currentTable a) = 2*com kin (orderTable a) := by
    cases a
    exacts [pair_energy.1,pair_energy.2.1,pair_energy.2.2]
  have h₅ (X Y : Pair) : ⁅pairHom hx X,pairHom hx Y⁆ = pairHom hx (com X Y) := by rw [Ring.lie_def,com,map_sub,map_mul,map_mul]
  rw [h₁,← add_lie,h₂,sub_lie,smul_commutator,smul_commutator,image,h₅,h₅,h₃,h₄,map_zero,smul_zero,sub_zero,image,h₅,map_mul,map_ofNat,two_mul,← two_smul ℂ,smul_smul]
  congr 1
  ring

/-- The energy of a chain with complete terms at the two ends. -/
def energy : Obs 4 (k+1) := (hubbard U μ).HZ 0 (k+1)+(ends U μ).ends k 0 (k+1)

/-- The hops of a chain as a quadratic operator. -/
theorem hop_sum : (modes (k+1)).quad (hopMatrix k ⊗ₖ 1) = ∑ x : Fin k, pairHom (n:=k+1) (x:=x.val) (by omega) kin := by
  have h₂ (x : Fin k) : pairHom (n:=k+1) (x:=x.val) (by omega) kin = (modes (k+1)).quad ((single x.castSucc x.succ 1+single x.succ x.castSucc 1) ⊗ₖ 1) := by
    have a := quad_hop (n:=k+1) (x:=x.val) (by omega) 1 1
    have b := quad_back (n:=k+1) (x:=x.val) (by omega) 1 1
    rw [map_one,one_smul] at a b
    rw [Matrix.add_kronecker,Modes.quad_add,kin,map_add]
    exact (congrArg₂ (·+·) a b).symm
  have h : hopMatrix k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = ∑ x : Fin k, (single x.castSucc x.succ 1+single x.succ x.castSucc 1) ⊗ₖ 1 := by
    ext i j
    simp only [hopMatrix,kroneckerMap_apply,Matrix.sum_apply,sum_mul]
  rw [h,Modes.quad_sum]
  exact sum_congr rfl fun x _ => (h₂ x).symm

/-- The bonds of a chain of electrons. -/
theorem chain_form {X : One 4} (hX : Xᴴ = X) : (electronChain X hX).HZ 0 (k+1) = -∑ x : Fin k, pairHom (n:=k+1) (x:=x.val) (by omega) kin+∑ x : Fin k, loc x.castSucc X := by
  have h₁ (x : Fin k) : (electronChain X hX).bondF 0 (k+1) x.val = -pairHom (n:=k+1) (x:=x.val) (by omega) kin+loc x.castSucc X := by
    rw [Bond.bondF,dite_eq_left (by omega)]
    change padL 4 0 (k+1) ((x.val:ℤ)-0).toNat 2 (bondEnergy X) = _
    rw [sub_zero,Int.toNat_natCast,bondEnergy,map_add,map_neg,padL_loc (r:=2) (L:=k+1) (o:=x.val) (by omega) 0 0 x.castSucc rfl]
    rfl
  rw [Kpz.Yangian.HZ_bonds,sum_congr rfl fun x _ => h₁ x,sum_add_distrib,sum_neg_distrib]

theorem bonds_form : (hubbard U μ).HZ 0 (k+1) = -(modes (k+1)).quad (hopMatrix k ⊗ₖ 1)+∑ x : Fin k, loc x.castSucc (onsite U μ) := by
  rw [hop_sum]
  exact chain_form k (onsite_real U μ)

theorem energy_form : energy U μ k = -(modes (k+1)).quad (hopMatrix k ⊗ₖ 1)+∑ y : Fin (k+1), loc y (onsite U μ) := by
  have h : (ends U μ).ends k 0 (k+1) = loc (Fin.last k) (onsite U μ) := by
    have a : siteOp k 0 (0 : One 4) = 0 := (dite_eq_left (Nat.succ_pos k)).trans (loc_zero _)
    have b : siteOp k k (onsite U μ) = loc (Fin.last k) (onsite U μ) := dite_eq_left (Nat.lt_succ_self k)
    exact (congrArg₂ (·+·) a b).trans (zero_add _)
  rw [energy,bonds_form,h,add_assoc,Fin.sum_univ_castSucc]

/-- The three components of the corrected charge. -/
def chargeTriple (a : Axis) : Obs 4 (k+1) := (I/2)•ordered (spins (k+1)) 0 (k+1) a+(I/U)•(modes (k+1)).triple (currentMatrix k) a

theorem current_sum (a : Axis) : (modes (k+1)).triple (currentMatrix k) a = ∑ x : Fin k, image (n:=k+1) (x:=x.val) (by omega) currentTable a := by
  rw [currentMatrix,Modes.triple_sum,Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  have h := congrFun (image_current (n:=k+1) (x:=x.val) (by omega) 1) a
  rw [one_smul] at h
  exact h.symm

/-- The commutator of the energy with the corrected charge contains only the two end spins. -/
theorem triple_boundary (hU : U ≠ 0) (a : Axis) : ⁅energy U μ k,chargeTriple U k a⁆ = (-(2*I/U))•(spins (k+1) 0 a-spins (k+1) k a) := by
  have hU' : (U:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU
  let m := modes (k+1)
  let W := ∑ x : Fin k, ⁅pairHom (n:=k+1) (x:=x.val) (by omega) kin,image (n:=k+1) (x:=x.val) (by omega) orderTable a⁆
  have h₁ : ⁅m.quad (hopMatrix k ⊗ₖ 1),ordered (spins (k+1)) 0 (k+1) a⁆ = W := by
    rw [hop_sum,sum_lie]
    exact sum_congr rfl fun x _ => hops_ordered _ a
  have h₂ : ⁅∑ y : Fin (k+1), loc y (onsite U μ),m.triple (currentMatrix k) a⁆ = ((U:ℂ)/2)•W := by
    rw [current_sum,lie_sum,smul_sum]
    exact sum_congr rfl fun x _ => onsite_current U μ _ a
  have h₃ : ⁅m.quad (hopMatrix k ⊗ₖ 1),m.triple (currentMatrix k) a⁆ = (2:ℂ)•(spins (k+1) 0 a-spins (k+1) k a) := by
    rw [triple_scalar,hop_current,Modes.triple_smul,spins_site (Nat.succ_pos k),spins_site (Nat.lt_succ_self k),sub_eq_add_neg,Modes.triple_add,Modes.triple_neg,
      ← sub_eq_add_neg]
    rfl
  rw [energy_form,chargeTriple,add_lie,lie_add,lie_add,neg_lie,neg_lie,comm_smul,comm_smul,comm_smul,comm_smul,h₁,h₂,h₃,onsite_ordered,smul_zero,zero_add,smul_smul,smul_smul]
  have h₄ : I/(U:ℂ)*(U/2) = I/2 := by field_simp
  have h₅ : I/(U:ℂ)*2 = 2*I/U := by ring
  rw [h₄,h₅]
  module

/-- The sum of the ordered pairs and of all corrections of a chain. -/
theorem corrected_triple (a : Fin 3) : ((spinPattern U).family (k+1)).corrected ((spinPattern U).inside (k+1)) 0 (k+1) a = cartesian (chargeTriple U k) a := by
  let F := (spinPattern U).family (k+1)
  let t := F.active ((spinPattern U).inside (k+1)) 0 (k+1)
  have h₁ (Z : Cartesian (Obs 4 (k+1))) : Cartesian.basis Z = (I/2)•Cartesian.double Z := by
    rw [Cartesian.double,Cartesian.level,← add_smul,smul_smul]
    rw [show I/2*(-I+-I) = 1 by linear_combination (-1:ℂ)*I_mul_I,one_smul]
  have h₂ (i : Unit × ℕ) (hi : i ∈ t) : i.2+2 ≤ k+1 := (Finset.mem_filter.mp hi).2.2
  have h₃ (x : Fin k) : Cartesian.double (F.z ((),x.val)) = ((2:ℂ)/U)•(modes (k+1)).triple (single x.castSucc x.succ (-1)+single x.succ x.castSucc 1) := by
    refine (chain_term U 0 (k+1) (some (),x.val)).trans ?_
    rw [coefficient,dite_eq_left (by omega),← image_current,← one_smul ℂ (image (n:=k+1) (x:=x.val) (by omega) currentTable),image_current]
    rfl
  have h₄ : ∑ i ∈ t, Cartesian.double (F.z i) = ((2:ℂ)/U)•(modes (k+1)).triple (currentMatrix k) := by
    rw [currentMatrix,Modes.triple_sum,smul_sum]
    symm
    refine sum_bij (fun x _ => ((),x.val)) (fun x _ => ?_) (fun x _ y _ h => Fin.ext (congrArg Prod.snd h)) (fun i hi => ?_) (fun x _ => (h₃ x).symm)
    · have hx : x.val+2 ≤ k+1 := by omega
      exact Finset.mem_filter.mpr ⟨(Pattern.mem_inside _).mpr hx,Nat.zero_le _,hx⟩
    · have hx := h₂ i hi
      exact ⟨⟨i.2,by omega⟩,mem_univ _,rfl⟩
  have h₅ : Cartesian.double (F.corrected ((spinPattern U).inside (k+1)) 0 (k+1)) = ordered (spins (k+1)) 0 (k+1)+((2:ℂ)/U)•(modes (k+1)).triple (currentMatrix k) := by
    rw [← h₄]
    refine (Cartesian.doubleHom.map_add _ _).trans (congrArg₂ (·+·) (Cartesian.double_pairs _ _ _) ?_)
    refine (Cartesian.double_sum _ _).trans (sum_congr rfl fun i _ => ?_)
    rw [one_smul]
  rw [← cartesian_basis (F.corrected ((spinPattern U).inside (k+1)) 0 (k+1)),h₁,h₅]
  congr 1
  funext b
  rw [smul_add,smul_smul,show I/2*((2:ℂ)/U) = I/U by ring]
  rfl

/-- The commutator of the energy with the corrected spin charge of the Hubbard chain. -/
theorem spin_boundary (hU : U ≠ 0) : (spinPattern U).Boundary (hubbard U μ) (ends U μ) (2/U) 0 := by
  intro k _ a
  let E := energy U μ k
  have h₁ : spinDeriv E (cartesian (chargeTriple U k) a) = cartesian (fun b => I•⁅E,chargeTriple U k b⁆) a :=
    cartesian_map (I•(LinearMap.mulLeft ℂ E-LinearMap.mulRight ℂ E)) (chargeTriple U k) a
  have h₂ (b : Axis) : I•⁅E,chargeTriple U k b⁆ = ((2/U:ℝ):ℂ)•(loc 0 (cast (spinTable b))-loc (Fin.last k) (cast (spinTable b))) := by
    rw [triple_boundary U μ k hU,spins_loc,spins_loc,dite_eq_left (Nat.succ_pos k),dite_eq_left (Nat.lt_succ_self k),smul_smul]
    congr 1
    push_cast
    linear_combination (-2/(U:ℂ))*I_mul_I
  rw [corrected_triple]
  refine h₁.trans ((congrArg (fun T => cartesian T a) (funext h₂)).trans ?_)
  exact (cartesian_map (((2/U:ℝ):ℂ)•(locHom (n:=k+1) 0-locHom (Fin.last k))) (fun b => cast (spinTable b)) a).symm

end Kpz.Hubbard
