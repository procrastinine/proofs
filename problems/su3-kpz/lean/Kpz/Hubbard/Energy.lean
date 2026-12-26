import Kpz.Hubbard.SpinTest
import Kpz.ThermalCorrected.IsotropicWave

/-!
# The energy of the Hubbard chain and its corrected spin charge

The energy consists of hops between neighbouring sites, of an interaction of the electrons on a site and of a chemical potential. If all these terms are complete at the ends of an interval,
the commutator of the energy with the corrected spin charge is a multiple of the difference of the first and of the last spin.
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

variable (U μ : ℝ)

/-- The interaction and the chemical potential on a site. The interaction is `U` times the product of the two numbers of electrons, each reduced by one half. -/
def onsite : One 4 := ((U:ℂ)/4)•cast parity-(μ:ℂ)•cast charge

theorem onsite_real : (onsite U μ)ᴴ = onsite U μ := by
  have h₁ : star ((U:ℂ)/4) = U/4 := by simp
  rw [onsite,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,← cast_transpose,← cast_transpose,site_conserved.2.2.2.2.2.2.1,site_conserved.2.2.2.2.2.2.2,h₁]
  exact congrArg (_-·) (congrArg (·•cast charge) (Complex.conj_ofReal μ))

theorem onsite_table (a : Axis) : Commute (onsite U μ) (cast (spinTable a)) := by
  have k {X Y : Site} (h : X*Y = Y*X) : Commute (cast X) (cast Y) := by
    change cast X*cast Y = cast Y*cast X
    rw [← map_mul,← map_mul,h]
  have h := site_conserved
  refine Commute.sub_left ?_ ?_ <;> refine Commute.smul_left (k ?_) _ <;> cases a
  exacts [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1]

theorem onsite_spin (i : Fin 3) : Commute (onsite U μ) (spin i) := commute_cartesian LinearMap.id (onsite_table U μ) i

/-- The energy of two neighbouring sites if the matrix `X` acts on every site. A bond contains the hops and the complete terms of its first site. -/
def bondEnergy (X : One 4) : Obs 4 2 := -base kin+loc 0 X

theorem bondEnergy_real {X : One 4} (h : Xᴴ = X) : (bondEnergy X)ᴴ = bondEnergy X := by
  rw [bondEnergy,conjTranspose_add,conjTranspose_neg,conjTranspose_loc,h,← base_transpose,pair_conserved.2.2.2.2.2.2]

/-- Electrons with hopping one and the energy `X` on every site. In a finite chain only the last site has no terms of its own. -/
def electronChain (X : One 4) (h : Xᴴ = X) : Bond 4 := Bond.ofHerm (bondEnergy X) (bondEnergy_real h)

/-- The Hubbard chain with hopping one, interaction `U` and chemical potential `μ`. -/
def hubbard : Bond 4 := electronChain (onsite U μ) (onsite_real U μ)

/-- The missing terms on the last site. -/
def ends : Completion spin where
  first := 0
  last := onsite U μ
  first_herm := conjTranspose_zero
  last_herm := onsite_real U μ
  first_spin _ := Commute.zero_left _
  last_spin i := onsite_spin U μ i

theorem kin_table (a : Axis) : Commute (base kin) (loc 0 (cast (spinTable a))+loc 1 (cast (spinTable a))) := by
  have k (X : Site) (hX : com kin (left X+right X) = 0) : Commute (base kin) (loc 0 (cast X)+loc 1 (cast X)) := by
    have h₀ : base (left X) = loc 0 (cast X) := by rw [left,base_product,one,map_one,loc_one,Matrix.mul_one]
    have h₁ : base (right X) = loc 1 (cast X) := by rw [right,base_product,one,map_one,loc_one,Matrix.one_mul]
    refine sub_eq_zero.mp ?_
    rw [← h₀,← h₁,← map_add,← map_mul,← map_mul,← map_sub]
    exact (congrArg base hX).trans (map_zero _)
  cases a
  · exact k raise pair_conserved.2.2.2.1
  · exact k lower pair_conserved.2.2.2.2.1
  · exact k weight pair_conserved.2.2.2.2.2.1

theorem kin_sites (i : Fin 3) : Commute (base kin) (loc 0 (spin i)+loc 1 (spin i)) := by
  have h := commute_cartesian (X:=base kin) (locHom (n:=2) 0+locHom 1) (q:=fun a => cast (spinTable a)) (fun a => by rw [LinearMap.add_apply]; exact kin_table a) i
  rw [LinearMap.add_apply] at h
  exact h

/-- The Hubbard chain conserves the spin. -/
theorem hubbard_isotropic : Isotropic (hubbard U μ) spin where
  herm := spin_real
  vector := spin_vector
  conserves i := by
    have h (y : Fin 2) : Commute (loc (d:=4) 0 (onsite U μ)) (loc y (spin i)) := by
      by_cases hy : 0 = y
      · rw [← hy]
        change loc 0 _*loc 0 _ = loc 0 _*loc 0 _
        rw [loc_mul_loc,loc_mul_loc,(onsite_spin U μ i).eq]
      · exact loc_comm hy _ _
    exact ((kin_sites i).neg_left.add_left ((h 0).add_right (h 1))).eq

end Kpz.Hubbard
