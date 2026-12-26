import Kpz.Hubbard.FirstSite
import Kpz.ThermalCorrected.EquivalentChains

/-!
# Transport of the charge in the Hubbard chain

The exchange of creation and annihilation operators of the down electrons, with a sign that alternates along the chain, is a product of real matrices on the sites. It keeps the hops, changes
the sign of the interaction and exchanges the spin with the number of electrons minus one. The transport laws of the spin therefore give those of the charge at half filling, in the presence of
a magnetic field.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.LaxFamily Kpz.ThermalState Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.ThermalCurrent
open scoped Kronecker
open Kpz.Yangian (One)

/-- The exchange of creation and annihilation operators of the down electrons on an even and on an odd site. -/
def exchangeEven : Site := down+downᵀ
def exchangeOdd : Site := exchangeEven*!![1,0,0,0;0,-1,0,0;0,0,1,0;0,0,0,-1]

theorem exchange_site : exchangeEven*exchangeEvenᵀ = 1 ∧ exchangeOdd*exchangeOddᵀ = 1 ∧ exchangeEven*parity*exchangeEvenᵀ = -parity ∧ exchangeOdd*parity*exchangeOddᵀ = -parity ∧
    exchangeEven*charge*exchangeEvenᵀ = weight ∧ exchangeOdd*charge*exchangeOddᵀ = weight ∧ exchangeEven*weight*exchangeEvenᵀ = charge ∧ exchangeOdd*weight*exchangeOddᵀ = charge := by decide

set_option maxRecDepth 100000 in
theorem exchange_bond : (exchangeEven ⊗ₖ exchangeOdd)*kin*(exchangeEven ⊗ₖ exchangeOdd)ᵀ = kin ∧ (exchangeOdd ⊗ₖ exchangeEven)*kin*(exchangeOdd ⊗ₖ exchangeEven)ᵀ = kin ∧
    com kin (left charge+right charge) = 0 := by decide +kernel

/-- The exchange on the site `x`. -/
def exchange (x : ℕ) : Site := if x%2 = 0 then exchangeEven else exchangeOdd

theorem exchange_table (x : ℕ) : exchange x*(exchange x)ᵀ = 1 ∧ exchange x*parity*(exchange x)ᵀ = -parity ∧ exchange x*charge*(exchange x)ᵀ = weight ∧
    exchange x*weight*(exchange x)ᵀ = charge := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := exchange_site
  unfold exchange
  split
  exacts [⟨h₁,h₃,h₅,h₇⟩,⟨h₂,h₄,h₆,h₈⟩]

theorem exchange_kin (x : ℕ) : (exchange x ⊗ₖ exchange (x+1))*kin*(exchange x ⊗ₖ exchange (x+1))ᵀ = kin := by
  unfold exchange
  by_cases h : x%2 = 0
  · rw [ite_eq_left h,ite_eq_right (by omega)]
    exact exchange_bond.1
  · rw [ite_eq_right h,ite_eq_left (by omega)]
    exact exchange_bond.2.1

variable {n : ℕ}

/-- The product of the exchanges on all sites. -/
def exchangeAll (n : ℕ) : Obs 4 n := tpv fun x => cast (exchange x.val)

theorem exchange_unitary (n : ℕ) : exchangeAll n*(exchangeAll n)ᴴ = 1 := by
  rw [exchangeAll,tpv_conjTranspose,tpv_mul,← tpv_one]
  refine congrArg tpv (funext fun x => ?_)
  rw [← cast_transpose,← map_mul,(exchange_table x.val).1,map_one]

theorem exchange_loc (x : Fin n) (X : Site) : exchangeAll n*loc x (cast X)*(exchangeAll n)ᴴ = loc x (cast (exchange x.val*X*(exchange x.val)ᵀ)) := by
  rw [Matrix.mul_assoc,exchangeAll,tpv_conjTranspose,loc_mul_tpv,tpv_mul,← tpv_update_one]
  refine congrArg tpv (funext fun y => ?_)
  by_cases h : y = x
  · subst h
    rw [Function.update_self,Function.update_self,map_mul,map_mul,cast_transpose,Matrix.mul_assoc]
  · rw [Function.update_of_ne h,Function.update_of_ne h,← cast_transpose,← map_mul,(exchange_table y.val).1,map_one]

theorem exchange_pair {x : ℕ} (hx : x+2 ≤ n) (X : Pair) :
    exchangeAll n*pairHom hx X*(exchangeAll n)ᴴ = pairHom hx ((exchange x ⊗ₖ exchange (x+1))*X*(exchange x ⊗ₖ exchange (x+1))ᵀ) := by
  let W := exchangeAll n
  have hW : Wᴴ*W = 1 := mul_eq_one_comm.mp (exchange_unitary n)
  let F : Pair →+ Obs 4 n := ((AddMonoidHom.mulRight Wᴴ).comp (AddMonoidHom.mulLeft W)).comp (pairHom hx).toAddMonoidHom
  let G : Pair →+ Obs 4 n := (pairHom hx).toAddMonoidHom.comp ((AddMonoidHom.mulRight (exchange x ⊗ₖ exchange (x+1))ᵀ).comp (AddMonoidHom.mulLeft (exchange x ⊗ₖ exchange (x+1))))
  have h : F = G := by
    refine Matrix.ext_addMonoidHom fun p q => AddMonoidHom.ext fun c => ?_
    have hs : (single p q c : Pair) = single p.1 q.1 c ⊗ₖ single p.2 q.2 1 := by rw [single_kronecker_single,mul_one]
    change W*pairHom hx (single p q c)*Wᴴ = pairHom hx ((exchange x ⊗ₖ exchange (x+1))*single p q c*(exchange x ⊗ₖ exchange (x+1))ᵀ)
    rw [hs,← kroneckerMap_transpose,← mul_kronecker_mul,← mul_kronecker_mul,pairHom_product,pairHom_product,← exchange_loc,← exchange_loc]
    change _ = W*_*Wᴴ*(W*_*Wᴴ)
    calc _ = W*loc _ _*1*loc _ _*Wᴴ := by simp only [Matrix.mul_assoc,Matrix.one_mul]; rfl
      _ = _ := by rw [← hW]; simp only [Matrix.mul_assoc]
  exact DFunLike.congr_fun h X

theorem exchange_hops {x : ℕ} (hx : x+2 ≤ n) : exchangeAll n*pairHom hx kin*(exchangeAll n)ᴴ = pairHom hx kin := by rw [exchange_pair,exchange_kin]

variable (U ν : ℝ)

/-- The interaction and a magnetic field on a site. -/
def fieldSite : One 4 := ((U:ℂ)/4)•cast parity-(ν:ℂ)•cast weight

theorem fieldSite_real : (fieldSite U ν)ᴴ = fieldSite U ν := by
  have h₁ : star ((U:ℂ)/4) = U/4 := by simp
  have h₂ : weightᵀ = weight := by decide
  rw [fieldSite,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,← cast_transpose,← cast_transpose,site_conserved.2.2.2.2.2.2.1,h₂,h₁]
  exact congrArg (_-·) (congrArg (·•cast weight) (Complex.conj_ofReal ν))

/-- The Hubbard chain at half filling in a magnetic field. The field multiplies the difference of the numbers of up and down electrons. -/
def hubbardField : Bond 4 := electronChain (fieldSite U ν) (fieldSite_real U ν)

/-- Half of the number of electrons on a site after subtraction of one. -/
def number : One 4 := (2:ℂ)⁻¹•cast charge

theorem number_real : numberᴴ = number := by
  rw [number,conjTranspose_smul,← cast_transpose,site_conserved.2.2.2.2.2.2.2]
  simp

theorem number_trace : trace number = 0 := by
  simp [number,cast,charge,trace,Fin.sum_univ_four]

theorem number_ne : number ≠ 0 := by
  intro h
  have := congrFun (congrFun h 3) 3
  simp [number,cast,charge] at this

theorem number_conserved : (hubbardField U ν).Conserves number := by
  have hk : Commute (base kin) (loc 0 (cast charge)+loc 1 (cast charge)) := by
    have h₀ : base (left charge) = loc 0 (cast charge) := by rw [left,base_product,one,map_one,loc_one,Matrix.mul_one]
    have h₁ : base (right charge) = loc 1 (cast charge) := by rw [right,base_product,one,map_one,loc_one,Matrix.one_mul]
    refine sub_eq_zero.mp ?_
    rw [← h₀,← h₁,← map_add,← map_mul,← map_mul,← map_sub]
    exact (congrArg base exchange_bond.2.2).trans (map_zero _)
  have hn : loc 0 number+loc 1 number = (2:ℂ)⁻¹•(loc 0 (cast charge)+loc (1 : Fin 2) (cast charge)) := by
    rw [number,loc_smul,loc_smul,smul_add]
  have hs : Commute (fieldSite U ν) number := by
    have k {X Y : Site} (h : X*Y = Y*X) : Commute (cast X) (cast Y) := by
      change cast X*cast Y = cast Y*cast X
      rw [← map_mul,← map_mul,h]
    exact (((k (by decide)).smul_left _).sub_left ((k (by decide)).smul_left _)).smul_right _
  have h (y : Fin 2) : Commute (loc (d:=4) 0 (fieldSite U ν)) (loc y number) := by
    by_cases hy : 0 = y
    · rw [← hy]
      change loc 0 _*loc 0 _ = loc 0 _*loc 0 _
      rw [loc_mul_loc,loc_mul_loc,hs.eq]
    · exact loc_comm hy _ _
  have hk' : Commute (base kin) (loc 0 number+loc 1 number) := by
    rw [hn]
    exact hk.smul_right _
  exact (hk'.neg_left.add_left ((h 0).add_right (h 1))).eq

/-- The exchange maps the Hubbard chain with a chemical potential to a chain with the opposite interaction in a magnetic field. -/
theorem exchange_chains : Equivalent (hubbard U ν) (hubbardField (-U) ν) (spin 2) number exchangeAll where
  unitary := exchange_unitary
  energy n := by
    have hs (x : Fin n) : exchangeAll n*loc x (onsite U ν)*(exchangeAll n)ᴴ = loc x (fieldSite (-U) ν) := by
      rw [onsite,fieldSite,sub_eq_add_neg,sub_eq_add_neg,← neg_smul,← neg_smul,loc_add,loc_add,loc_smul,loc_smul,loc_smul,loc_smul,Matrix.mul_add,Matrix.add_mul,
        ← smul_turned,← smul_turned,exchange_loc,exchange_loc,(exchange_table x.val).2.1,(exchange_table x.val).2.2.1,map_neg,loc_neg,smul_neg,← neg_smul]
      congr 2
      push_cast
      ring
    cases n with
    | zero =>
      have h (η : Bond 4) : η.HZ 0 0 = 0 := by simp [Bond.HZ]
      rw [h,h,Matrix.mul_zero,Matrix.zero_mul]
    | succ k =>
      rw [hubbardField,hubbard,chain_form,chain_form,Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,mul_sum,sum_mul,mul_sum,sum_mul]
      congr 1
      · exact congrArg Neg.neg (sum_congr rfl fun x _ => (exchange_hops _).symm)
      · exact sum_congr rfl fun x _ => (hs _).symm
  density n x := by
    have h : spin 2 = (2:ℂ)⁻¹•cast weight := rfl
    rw [h,number,loc_smul,loc_smul,← smul_turned,exchange_loc,(exchange_table x.val).2.2.2]

/-- Superdiffusion with the exponent three halves of the charge in the Hubbard chain at half filling, at every temperature, in every magnetic field and for every nonzero interaction. -/
theorem charge_three_halves (β : ℝ) (hU : U ≠ 0) : ThreeHalves (hubbardField U ν) number β := by
  have h := exchange_chains (-U) ν
  rw [neg_neg] at h
  have hs : Kpz.ThermalTransport.FiniteRow.component spin (Pi.single 2 1) = spin 2 := by
    simp [Kpz.ThermalTransport.FiniteRow.component]
  have hl := spin_three_halves (-U) ν β (neg_ne_zero.mpr hU) (a:=Pi.single 2 1) (by rw [hs]; exact spin_ne)
  rw [hs] at hl
  exact h.threeHalves hl ((hubbard_isotropic (-U) ν).basis_zero 2 β) (number_conserved U ν) number_trace number_ne number_real

end Kpz.Hubbard
