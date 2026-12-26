import Kpz.ThermalCorrected.CutClaim
import Kpz.ThermalCorrected.BondGrowth
import Kpz.ThermalRegister.CutBoxPad
import Kpz.ThermalRegister.CutSplitIndex
import Kpz.ThermalTransport.SweepBlock

/-!
# The conditional expectations of a chain with a window

The reference energy of a chain is a sum of an energy on the sites before a
window and of an energy on the sites after it. In its Gibbs state the window and
the registers have the normalized trace, so the unitary matrices of the window
preserve the state. The past of the cut in the middle of the window, its future
and the future of the end of the window are images of conditional expectations.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas

/-- The normalized trace is the only tracial functional with value one at the identity. -/
theorem tracial_unique {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (f : Mat κ →ₗ[ℂ] ℂ)
    (h : ∀ X Y, f (X*Y) = f (Y*X)) (h₁ : f 1 = 1) (X : Mat κ) : f X = ntr X := by
  have hz (i j : κ) (hij : i ≠ j) : f (Matrix.single i j 1) = 0 := by
    have k₁ : (Matrix.single i j (1:ℂ)) = Matrix.single i i 1*Matrix.single i j 1 := by
      rw [Matrix.single_mul_single_same,one_mul]
    rw [k₁,h,Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,map_zero]
  let i₀ : κ := Classical.arbitrary κ
  have hd (i : κ) : f (Matrix.single i i 1) = f (Matrix.single i₀ i₀ 1) := by
    have k₁ : (Matrix.single i i (1:ℂ)) = Matrix.single i i₀ 1*Matrix.single i₀ i 1 := by
      rw [Matrix.single_mul_single_same,one_mul]
    rw [k₁,h,Matrix.single_mul_single_same,one_mul]
  have hf (Y : Mat κ) : f Y = trace Y*f (Matrix.single i₀ i₀ 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    rw [map_sum,trace,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum,Finset.sum_eq_single i]
    · have k₁ : Matrix.single i i (Y i i) = Y i i•Matrix.single i i (1:ℂ) := by rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [k₁,map_smul,hd,smul_eq_mul,Matrix.diag_apply]
    · intro j _ hj
      have k₁ : Matrix.single i j (Y i j) = Y i j•Matrix.single i j (1:ℂ) := by rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [k₁,map_smul,hz i j hj.symm,smul_zero]
    · exact fun hi => absurd (mem_univ i) hi
  have hc : (Fintype.card κ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : f (Matrix.single i₀ i₀ 1) = (Fintype.card κ:ℂ)⁻¹ := by
    have k₁ := hf 1
    rw [h₁,Matrix.trace_one] at k₁
    exact eq_inv_of_mul_eq_one_right k₁.symm
  rw [hf,ht,ntr]
  first
  | rw [mul_comm]
  | rw [div_eq_mul_inv]

namespace Mean
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ} {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

/-- A symmetric projection is a contraction in the Hilbert space of the state. -/
theorem of_symmetric (hH : Hᴴ = H) (h₁ : ∀ X, ‖E X‖ ≤ ‖X‖) (h₂ : ∀ X, E (E X) = E X)
    (h₃ : ∀ X Y, gibbs H β ((E X)ᴴ*Y) = gibbs H β (Xᴴ*E Y)) : Mean H β E where
  contraction := h₁
  idempotent := h₂
  symmetric := h₃
  size X := by
    have k₁ : thermalNorm H β (E X)^2 ≤ thermalNorm H β X*thermalNorm H β (E X) := by
      rw [thermalNorm_sq H β _ hH,h₃,h₂]
      exact (Complex.re_le_norm _).trans (thermalNorm_pair H β X (E X) hH)
    rcases (thermalNorm_nonneg H β (E X)).eq_or_lt with h|h
    · rw [← h]
      exact thermalNorm_nonneg _ _ _
    · rw [sq] at k₁
      exact le_of_mul_le_mul_right k₁ h

/-- The conjugate of a projection by a matrix. -/
def turn (J : Matrix ι ι ℂ) (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := Jᴴ*E (J*X*Jᴴ)*J
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul,map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

omit [DecidableEq ι] [Nonempty ι] in
theorem turn_apply (J X : Matrix ι ι ℂ) : turn J E X = Jᴴ*E (J*X*Jᴴ)*J := rfl

/-- A unitary matrix that commutes with the energy conjugates one projection to another. -/
theorem conjugate (hH : Hᴴ = H) (h : Mean H β E) {J : Matrix ι ι ℂ} (h₁ : J*Jᴴ = 1) (h₂ : Jᴴ*J = 1) (hJ : Commute H J) :
    Mean H β (turn J E) := by
  have hg (X : Matrix ι ι ℂ) : gibbs H β (J*X*Jᴴ) = gibbs H β X := by
    rw [Matrix.mul_assoc,gibbs_cycle H _ _ β hJ,Matrix.mul_assoc,h₂,Matrix.mul_one]
  have hj : ‖J‖ ≤ 1 := Rotor.norm_of_unit h₂
  have hj' : ‖Jᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hn {A X B : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A*X*B‖ ≤ ‖X‖ := by
    calc ‖A*X*B‖ ≤ ‖A‖*‖X‖*‖B‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1*‖X‖*1 := by gcongr
      _ = ‖X‖ := by ring
  have hc (X : Matrix ι ι ℂ) : J*(Jᴴ*X*J)*Jᴴ = X := by
    rw [show J*(Jᴴ*X*J)*Jᴴ = J*Jᴴ*X*(J*Jᴴ) by simp only [Matrix.mul_assoc],h₁,Matrix.one_mul,Matrix.mul_one]
  have hs (X Y : Matrix ι ι ℂ) : J*(X*Y)*Jᴴ = J*X*Jᴴ*(J*Y*Jᴴ) := by
    rw [show J*X*Jᴴ*(J*Y*Jᴴ) = J*X*(Jᴴ*J)*Y*Jᴴ by simp only [Matrix.mul_assoc],h₂,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have ha (X : Matrix ι ι ℂ) : J*Xᴴ*Jᴴ = (J*X*Jᴴ)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  refine of_symmetric hH (fun X => ?_) (fun X => ?_) (fun X Y => ?_)
  · rw [turn_apply]
    exact (hn hj' hj).trans ((h.contraction _).trans (hn hj hj'))
  · rw [turn_apply,turn_apply,hc,h.idempotent]
  · rw [← hg,← hg (Xᴴ*_),hs,hs,ha,ha,turn_apply,turn_apply,hc,hc]
    exact h.symmetric _ _

end Mean

section Pad
variable {d n m o k l : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]

/-- The sites of an interval. -/
def between (n a b : ℕ) : Finset (Fin n) := univ.filter fun j => a ≤ j.val ∧ j.val < b

theorem mem_between {a b : ℕ} {j : Fin n} : j ∈ between n a b ↔ a ≤ j.val ∧ j.val < b := by simp [between]

theorem pad_sites (X : Joint α d m) : OnSites (between n o (o+m)) (pad n o X) := fun j hj => by
  refine pad_site_away j ?_ X
  rw [mem_between] at hj
  omega

theorem between_card (h : o+m ≤ n) : (between n o (o+m)).card = m := by
  have h₁ : between n o (o+m) = (univ : Finset (Fin m)).map ((Fin.natAddEmb o).trans (Fin.castLEEmb h)) := by
    ext j
    simp only [mem_between,mem_map,mem_univ,true_and]
    constructor
    · intro hj
      exact ⟨⟨j.val-o,by omega⟩,Fin.ext (Nat.add_sub_of_le hj.1)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
  rw [h₁,card_map,card_univ,Fintype.card_fin]

/-- Every operator on the sites of an interval comes from a shorter chain. -/
theorem exists_pad (h : o+m ≤ n) {X : Joint α d n} (hX : OnSites (between n o (o+m)) X) : ∃ Z : Joint α d m, pad n o Z = X := by
  classical
  let S := between n o (o+m)
  let f : Matrix (α × ({i // i ∈ S} → Fin d)) (α × ({i // i ∈ S} → Fin d)) ℂ →ₗ[ℂ] Joint α d n :=
    (splitHom S α d).symm.toLinearMap ∘ₗ (auxHom _ _).toLinearMap
  let p : Joint α d m →ₗ[ℂ] Joint α d n := pad n o
  have hp : LinearMap.range p ≤ LinearMap.range f := by
    rintro _ ⟨Z,rfl⟩
    obtain ⟨B,hB⟩ := (pad_sites (n:=n) (o:=o) Z).split
    refine ⟨B,?_⟩
    change (splitHom S α d).symm (auxHom _ _ B) = pad n o Z
    rw [← hB]
    exact (splitHom S α d).symm_apply_apply _
  have hd : Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ (LinearMap.range p) := by
    rw [LinearMap.finrank_range_of_inj (pad_inj h)]
    refine (LinearMap.finrank_range_le f).trans (le_of_eq ?_)
    rw [Module.finrank_matrix,Module.finrank_matrix]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    rw [between_card h]
  have he := Submodule.eq_of_le_of_finrank_le hp hd
  obtain ⟨B,hB⟩ := hX.split
  have hm : X ∈ LinearMap.range f := ⟨B,by
    change (splitHom S α d).symm (auxHom _ _ B) = X
    rw [← hB]
    exact (splitHom S α d).symm_apply_apply _⟩
  rw [← he] at hm
  exact hm

/-- A window with two halves as a part of a chain. -/
def place (α : Type) [Fintype α] [DecidableEq α] (h : o+(k+l) ≤ n) : PairM α (Cfg d k × Cfg d l) →⋆ₐ[ℂ] Joint α d n :=
  (amplify α (Experiment.padStar h 0)).comp
    (reindexStarAlgEquiv ℂ ℂ (Equiv.prodCongr (Equiv.refl α) (cfgSplit d (rfl : k+l = k+l)).symm)).toStarAlgHom

theorem place_apply (h : o+(k+l) ≤ n) (X : PairM α (Cfg d k × Cfg d l)) :
    place α h X = pad n o (X.submatrix (Prod.map id (cfgSplit d (rfl : k+l = k+l))) (Prod.map id (cfgSplit d rfl)) : Joint α d (k+l)) := rfl

theorem place_aux (h : o+(k+l) ≤ n) (F : Mat α) : place α h (auxHom α (Cfg d k × Cfg d l) F) = auxHom α (Cfg d n) F := by
  rw [place_apply,← pad_aux (n:=n) (o:=o) (m:=k+l) F]
  congr 1
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [auxHom_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Prod.map_apply,id_eq,Matrix.one_apply,
    (cfgSplit d (rfl : k+l = k+l)).injective.eq_iff]

theorem place_second (h : o+(k+l) ≤ n) (X : PairM α (Cfg d l)) :
    place α h (amplify α (siteStar (Cfg d k) (Cfg d l)) X) = pad n (o+k) (X : Joint α d l) := by
  rw [place_apply,← pad_nested_joint h (le_refl (k+l))]
  congr 1
  refine ext_blocks fun a b => ?_
  rw [block_pad,pad_cfg_right (rfl : k+l = k+l)]
  rfl

theorem place_first (h : o+(k+l) ≤ n) (X : PairM α (Cfg d k)) :
    place α h (amplify α (auxStar (Cfg d k) (Cfg d l)) X) = pad n o (X : Joint α d k) := by
  have h₁ : pad n o (X : Joint α d k) = pad n o (pad (k+l) 0 (X : Joint α d k) : Joint α d (k+l)) := by
    rw [pad_nested_joint h (by omega),Nat.add_zero]
  rw [place_apply,h₁]
  congr 1
  refine ext_blocks fun a b => ?_
  rw [block_pad,pad_cfg_left (rfl : k+l = k+l)]
  rfl

theorem place_left (h : o+(k+l) ≤ n) (X : Obs d k) :
    place α h (siteHom α _ (auxHom (Cfg d k) (Cfg d l) X)) = siteHom α (Cfg d n) (padL d 0 n o k X) := by
  have h₁ : padL d 0 n o k X = padL d 0 n o (k+l) (padL d 0 (k+l) 0 k X) := by
    rw [pad_nested h (by omega),Nat.add_zero]
  rw [place_apply,h₁,← pad_site,pad_cfg_left (rfl : k+l = k+l)]
  rfl

theorem place_right (h : o+(k+l) ≤ n) (X : Obs d l) :
    place α h (siteHom α _ (siteHom (Cfg d k) (Cfg d l) X)) = siteHom α (Cfg d n) (padL d 0 n (o+k) l X) := by
  rw [← pad_nested h (le_refl (k+l)),← pad_site,pad_cfg_right (rfl : k+l = k+l),place_apply]
  rfl

theorem place_site (h : o+(k+l) ≤ n) (X : Mat (Cfg d k × Cfg d l)) : place α h (siteHom α _ X) =
    siteHom α (Cfg d n) (padL d 0 n o (k+l) (X.submatrix (cfgSplit d (rfl : k+l = k+l)) (cfgSplit d rfl))) := by
  rw [place_apply,← pad_site]
  rfl

theorem place_injective (h : o+(k+l) ≤ n) : Function.Injective (place (d:=d) (k:=k) (l:=l) α h) := fun X Y hXY => by
  rw [place_apply,place_apply] at hXY
  have h₁ := pad_inj h hXY
  ext ⟨a,x⟩ ⟨b,y⟩
  have h₂ := congrFun (congrFun h₁ (a,(cfgSplit d rfl).symm x)) (b,(cfgSplit d rfl).symm y)
  simpa using h₂

theorem place_sites (h : o+(k+l) ≤ n) (X : PairM α (Cfg d k × Cfg d l)) : OnSites (between n o (o+(k+l))) (place α h X) :=
  pad_sites _

theorem exists_place (h : o+(k+l) ≤ n) {X : Joint α d n} (hX : OnSites (between n o (o+(k+l))) X) : ∃ Z, place α h Z = X := by
  obtain ⟨Z,hZ⟩ := exists_pad h hX
  refine ⟨Z.submatrix (Prod.map id (cfgSplit d rfl).symm) (Prod.map id (cfgSplit d rfl).symm),?_⟩
  rw [place_apply,← hZ]
  congr 1
  ext ⟨a,x⟩ ⟨b,y⟩
  simp

/-- The matrix on the window of an operator of the chain that acts only there. -/
def lift (h : o+(k+l) ≤ n) : Joint α d n →ₗ[ℂ] PairM α (Cfg d k × Cfg d l) :=
  Classical.choose ((place (d:=d) (k:=k) (l:=l) α h).toAlgHom.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (place_injective h)))

theorem lift_place (h : o+(k+l) ≤ n) (X : PairM α (Cfg d k × Cfg d l)) : lift h (place α h X) = X :=
  LinearMap.congr_fun (Classical.choose_spec ((place (d:=d) (k:=k) (l:=l) α h).toAlgHom.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (place_injective h)))) X

theorem place_lift (h : o+(k+l) ≤ n) {X : Joint α d n} (hX : OnSites (between n o (o+(k+l))) X) : place α h (lift h X) = X := by
  obtain ⟨Z,rfl⟩ := exists_place h hX
  rw [lift_place]

end Pad

section State
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {S T : Finset (Fin n)} {L Z : Obs d n} {β : ℝ}

/-- An energy on the sites of a set and an energy on the other sites. -/
structure Halves (S : Finset (Fin n)) (L Z : Obs d n) : Prop where
  herm : Lᴴ = L
  herm' : Zᴴ = Z
  inside : ∀ j, j ∉ S → (siteMU j).Comm L
  outside : ∀ j ∈ S, (siteMU j).Comm Z

namespace Halves
variable (h : Halves S L Z)
include h

omit [NeZero d] [Nonempty α] in
theorem energy_herm : (siteHom α (Cfg d n) (L+Z))ᴴ = siteHom α (Cfg d n) (L+Z) := by
  rw [conjTranspose_siteHom,conjTranspose_add,h.herm,h.herm']

theorem physical : OnSites S (siteHom α (Cfg d n) L) := fun j hj a b => by
  rw [SU_E,← map_mul,← map_mul]
  exact congrArg _ (h.inside j hj a b)

theorem state (X : Joint α d n) : gibbs (siteHom α _ (L+Z)) β (siteMean S Z β X) = gibbs (siteHom α _ (L+Z)) β X := by
  rw [map_add]
  exact gibbs_siteMean h.herm' h.outside h.physical (by rw [conjTranspose_siteHom,h.herm]) X

/-- The mean over the sites outside a set is a projection that preserves the state. -/
theorem mean : Mean (siteHom α (Cfg d n) (L+Z)) β (siteMean S Z β) := by
  refine Mean.of_symmetric h.energy_herm (siteMean_norm h.herm') (fun X => siteMean_self h.herm' (siteMean_sites S Z β X)) fun X Y => ?_
  rw [← h.state,← h.state (Xᴴ*_),siteMean_left (siteMean_sites S Z β X).star,siteMean_right (siteMean_sites S Z β Y),
    siteMean_star h.herm']

end Halves

/-- The state is the normalized trace on the sites that do not occur in the energy. -/
theorem gibbs_place {o k l : ℕ} [NeZero d] (ho : o+(k+l) ≤ n) {H : Obs d n} (hH : Hᴴ = H) (h : ∀ j ∈ between n o (o+(k+l)), (siteMU j).Comm H)
    (X : PairM α (Cfg d k × Cfg d l)) : gibbs (siteHom α _ H) β (place α ho X) = ntr X := by
  let f : PairM α (Cfg d k × Cfg d l) →ₗ[ℂ] ℂ :=
    { toFun := fun X => gibbs (siteHom α _ H) β (place α ho X)
      map_add' := fun X Y => by rw [map_add,gibbs_add]
      map_smul' := fun c X => by rw [map_smul,gibbs_smul]; rfl }
  refine tracial_unique f (fun X Y => ?_) ?_ X
  · change gibbs _ _ (place α ho (X*Y)) = gibbs _ _ (place α ho (Y*X))
    rw [map_mul,map_mul]
    exact gibbs_cycle _ _ _ _ ((place_sites ho X).commute_physical h).symm
  · change gibbs _ _ (place α ho 1) = 1
    rw [map_one]
    exact gibbs_one _ _ (by rw [conjTranspose_siteHom,hH])

/-- A Gibbs state is faithful. -/
theorem thermalNorm_faithful {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ} (hH : Hᴴ = H)
    {X : Matrix ι ι ℂ} (h : thermalNorm H β X = 0) : X = 0 := by
  have h₁ : gibbsVector H β X = 0 := by rw [← norm_eq_zero,gibbsVector_norm hH,h]
  have hZ : ((Real.sqrt (partition H β).re : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (partition_pos H β hH)))
  have h₂ : hsEquiv (X*weight H (β/2)) = 0 := (smul_eq_zero.mp h₁).resolve_left hZ
  have h₃ : X*weight H (β/2) = 0 := by simpa using h₂
  calc X = X*weight H (β/2)*weight H (-(β/2)) := by
        rw [Matrix.mul_assoc,← weight_add,add_neg_cancel,weight_zero,Matrix.mul_one]
    _ = 0 := by rw [h₃,Matrix.zero_mul]

/-- The mean over a larger complement does not change if one first averages over a part of it. -/
theorem siteMean_nested {S T : Finset (Fin n)} {L Z L' Z' : Obs d n} (h : Halves S L Z) (h' : Halves T L' Z') (he : L+Z = L'+Z')
    (hS : S ⊆ T) (X : Joint α d n) : siteMean S Z β (siteMean T Z' β X) = siteMean S Z β X := by
  rw [← sub_eq_zero,← map_sub]
  set D := siteMean S Z β (siteMean T Z' β X-X) with hD
  have hs : OnSites S D := siteMean_sites _ _ _ _
  refine thermalNorm_faithful h.energy_herm (β:=β) ?_
  have h₁ : gibbs (siteHom α _ (L+Z)) β (Dᴴ*D) = 0 := by
    rw [hD,← siteMean_left hs.star,h.state,Matrix.mul_sub,gibbs_sub,← siteMean_left (hs.mono hS).star]
    rw [he,h'.state,sub_self]
  rw [thermalNorm,h₁]
  simp

/-- The energy of the two sides of a window. -/
structure Outer (o m : ℕ) (L Z : Obs d n) : Prop where
  herm : Lᴴ = L
  herm' : Zᴴ = Z
  before : ∀ j : Fin n, o ≤ j.val → (siteMU j).Comm L
  after : ∀ j : Fin n, j.val < o+m → (siteMU j).Comm Z

namespace Outer
variable {o m : ℕ} (h : Outer o m L Z)
include h

/-- The sites before a cut of the window. -/
theorem lower {c : ℕ} (hc : o ≤ c) (hc' : c ≤ o+m) : Halves (between n 0 c) L Z where
  herm := h.herm
  herm' := h.herm'
  inside j hj := h.before j (by rw [mem_between] at hj; omega)
  outside j hj := h.after j (by rw [mem_between] at hj; omega)

/-- The sites after a cut of the window. -/
theorem upper {c : ℕ} (hc : o ≤ c) (hc' : c ≤ o+m) : Halves (between n c n) Z L where
  herm := h.herm'
  herm' := h.herm
  inside j hj := h.after j (by rw [mem_between] at hj; omega)
  outside j hj := h.before j (by rw [mem_between] at hj; omega)

theorem window : Halves (between n o (o+m)) 0 (L+Z) where
  herm := conjTranspose_zero
  herm' := by rw [conjTranspose_add,h.herm,h.herm']
  inside j _ a b := by rw [Matrix.mul_zero,Matrix.zero_mul]
  outside j hj := by
    rw [mem_between] at hj
    exact (siteMU j).comm_add (h.before j hj.1) (h.after j hj.2)

theorem commute_window {X : Joint α d n} (hX : OnSites (between n o (o+m)) X) : Commute (siteHom α (Cfg d n) (L+Z)) X :=
  (hX.commute_physical h.window.outside).symm

/-- A shorter window. -/
theorem shorten {m' : ℕ} (hm : m' ≤ m) : Outer o m' L Z where
  herm := h.herm
  herm' := h.herm'
  before := h.before
  after j hj := h.after j (by omega)

end Outer
end State

section Sides
variable {d n o k l : ℕ} [NeZero d]
  {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀} {K : ℝ} {h : ℕ} {C : ℝ}
  (x : Frame W₁ W₂ W K h C) (p : Sensor S₁ S₂) (ho : o+(k+l) ≤ n) {L Z : Obs d n} (β : ℝ)

/-- The unitary matrix of the join in a chain. -/
def chainJoin : Joint x.α d n := place x.α ho x.J

/-- The matrix of the second half of the window in a chain. -/
def chainEnd : Joint x.α d n := place x.α ho (amplify x.α (siteStar (Cfg d k) (Cfg d l)) x.R)

/-- The product of the join and of the matrix of the second half. -/
def chainTurn : Joint x.α d n := chainEnd x ho*chainJoin x ho

theorem chain_unit {X : PairM x.α (Cfg d k × Cfg d l)} (h : X*Xᴴ = 1 ∧ Xᴴ*X = 1) :
    place x.α ho X*(place x.α ho X)ᴴ = 1 ∧ (place x.α ho X)ᴴ*place x.α ho X = 1 := by
  have h₁ : (place x.α ho X)ᴴ = place x.α ho Xᴴ := (map_star (place x.α ho) X).symm
  rw [h₁,← map_mul,← map_mul,h.1,h.2,map_one]
  exact ⟨rfl,rfl⟩

/-- The matrix of the turn in the window. -/
def windowTurn : PairM x.α (Cfg d k × Cfg d l) := amplify x.α (siteStar (Cfg d k) (Cfg d l)) x.R*x.J

theorem windowTurn_unit : windowTurn x*(windowTurn x)ᴴ = 1 ∧ (windowTurn x)ᴴ*windowTurn x = 1 := by
  let E := amplify x.α (siteStar (Cfg d k) (Cfg d l)) x.R
  have hE : Eᴴ = amplify x.α (siteStar (Cfg d k) (Cfg d l)) x.Rᴴ := (map_star (amplify x.α (siteStar (Cfg d k) (Cfg d l))) x.R).symm
  have h₁ : E*Eᴴ = 1 := by rw [hE,← map_mul,x.unitary₂.1,map_one]
  have h₂ : Eᴴ*E = 1 := by rw [hE,← map_mul,x.unitary₂.2,map_one]
  change E*x.J*(E*x.J)ᴴ = 1 ∧ (E*x.J)ᴴ*(E*x.J) = 1
  rw [conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc x.J,x.unit.1,Matrix.one_mul,h₁]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ,h₂,Matrix.one_mul,x.unit.2]

theorem chainTurn_eq : chainTurn x ho = place x.α ho (windowTurn x) := (map_mul (place x.α ho) _ _).symm

theorem chainJoin_unit : chainJoin x ho*(chainJoin x ho)ᴴ = 1 ∧ (chainJoin x ho)ᴴ*chainJoin x ho = 1 := chain_unit x ho x.unit

theorem chainTurn_unit : chainTurn x ho*(chainTurn x ho)ᴴ = 1 ∧ (chainTurn x ho)ᴴ*chainTurn x ho = 1 := by
  rw [chainTurn_eq]
  exact chain_unit x ho (windowTurn_unit x)

theorem chainJoin_sites : OnSites (between n o (o+(k+l))) (chainJoin x ho) := place_sites ho _

theorem chainTurn_sites : OnSites (between n o (o+(k+l))) (chainTurn x ho) := by
  rw [chainTurn_eq]
  exact place_sites ho _

theorem between_mono {a b a' b' : ℕ} (h₁ : a' ≤ a) (h₂ : b ≤ b') : between n a b ⊆ between n a' b' := fun j hj => by
  rw [mem_between] at *
  omega

/-- The mean over the sites outside the window as a matrix on the window. -/
def windowMean (α : Type) [Fintype α] [DecidableEq α] (ho : o+(k+l) ≤ n) (L Z : Obs d n) (β : ℝ) :
    Joint α d n →ₗ[ℂ] PairM α (Cfg d k × Cfg d l) :=
  (lift ho).comp (siteMean (between n o (o+(k+l))) (L+Z) β)

section Mean
variable {α : Type} [Fintype α] [DecidableEq α] (hr : Outer o (k+l) L Z)

theorem place_mean (Y : Joint α d n) : place α ho (windowMean α ho L Z β Y) = siteMean (between n o (o+(k+l))) (L+Z) β Y :=
  place_lift ho (siteMean_sites _ _ _ _)

theorem windowMean_left (X : PairM α (Cfg d k × Cfg d l)) (Y : Joint α d n) :
    windowMean α ho L Z β (place α ho X*Y) = X*windowMean α ho L Z β Y := by
  apply place_injective ho
  rw [map_mul (place α ho),place_mean,place_mean,siteMean_left (place_sites ho X)]

theorem windowMean_right (X : PairM α (Cfg d k × Cfg d l)) (Y : Joint α d n) :
    windowMean α ho L Z β (Y*place α ho X) = windowMean α ho L Z β Y*X := by
  apply place_injective ho
  rw [map_mul (place α ho),place_mean,place_mean,siteMean_right (place_sites ho X)]

include hr

theorem windowMean_one : windowMean α ho L Z β 1 = 1 := by
  apply place_injective ho
  rw [place_mean,map_one (place α ho),siteMean_self hr.window.herm' OnSites.one]

theorem windowMean_state [Nonempty α] (Y : Joint α d n) : ntr (windowMean α ho L Z β Y) = gibbs (siteHom α _ (L+Z)) β Y := by
  rw [← gibbs_place (β:=β) ho hr.window.herm' hr.window.outside,place_mean]
  have h₁ := hr.window.state (α:=α) (β:=β) Y
  rwa [zero_add] at h₁

/-- An operator of the past has the same mean over the left part and over the complement of the window. -/
theorem past_window [Nonempty α] {B : Joint α d n} (hB : siteMean (between n 0 (o+k)) Z β B = B) :
    siteMean (between n o n) L β B = place α ho (windowMean α ho L Z β B) := by
  have h₁ : OnSites (between n o (o+(k+l))) (siteMean (between n o n) L β B) := by
    refine (siteMean_support (S:=between n o n) (Z:=L) (t:=β) (hB ▸ siteMean_sites (between n 0 (o+k)) Z β B)).mono fun j hj => ?_
    rw [mem_inter,mem_between,mem_between] at hj
    rw [mem_between]
    omega
  rw [place_mean,← siteMean_nested hr.window (hr.upper le_rfl (by omega)) (by rw [zero_add,add_comm]) (between_mono le_rfl ho)]
  exact (siteMean_self hr.window.herm' h₁).symm

theorem past_commute [Nonempty α] {B : Joint α d n} (hB : siteMean (between n 0 (o+k)) Z β B = B) (a : Obs d l) :
    Commute (windowMean α ho L Z β B) (siteHom α (Cfg d k × Cfg d l) (siteHom (Cfg d k) (Cfg d l) a)) := by
  have h₁ : OnSites (between n o (o+k)) (place α ho (windowMean α ho L Z β B)) := by
    rw [place_mean]
    refine (siteMean_support (hB ▸ siteMean_sites (between n 0 (o+k)) Z β B)).mono fun j hj => ?_
    rw [mem_inter,mem_between,mem_between] at hj
    rw [mem_between]
    omega
  apply place_injective ho
  rw [map_mul,map_mul,place_right]
  refine (h₁.commute_physical fun j hj => ?_).eq
  rw [mem_between] at hj
  exact pad_after a j hj.2

end Mean

/-- A unitary matrix at the end of the window that does not change the operators on the first half and a given family of operators
on the second half. -/
structure EndTurn (o m : ℕ) (Q : Joint x.α d n) : Prop where
  sites : OnSites (between n (o+k) (o+m)) Q
  unit : Q*Qᴴ = 1 ∧ Qᴴ*Q = 1
  pointer : ∀ i, Commute Q (siteHom x.α (Cfg d n) (padL d 0 n (o+k) l (p.D i))) ∧
    Commute Q (siteHom x.α (Cfg d n) (padL d 0 n (o+k) l (p.D i)ᴴ))

variable {m : ℕ} (hm : k+l ≤ m) (hr : Outer o m L Z) {Q : Joint x.α d n} (hQ : EndTurn x p o m Q)

theorem far_unit (hQ : Q*Qᴴ = 1 ∧ Qᴴ*Q = 1) : Q*chainTurn x ho*(Q*chainTurn x ho)ᴴ = 1 ∧ (Q*chainTurn x ho)ᴴ*(Q*chainTurn x ho) = 1 := by
  have h₁ := chainTurn_unit x ho
  constructor
  · calc Q*chainTurn x ho*(Q*chainTurn x ho)ᴴ = Q*(chainTurn x ho*(chainTurn x ho)ᴴ)*Qᴴ := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₁.1,Matrix.mul_one,hQ.1]
  · calc (Q*chainTurn x ho)ᴴ*(Q*chainTurn x ho) = (chainTurn x ho)ᴴ*(Qᴴ*Q)*chainTurn x ho := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ.2,Matrix.mul_one,h₁.2]

/-- An operator of a later future is not changed by the mean over the left part. -/
theorem far_left (hL : Lᴴ = L) (hs : OnSites (between n (o+k) (o+m)) Q) {D : Joint x.α d n}
    (hD : Mean.turn (Q*chainTurn x ho) (siteMean (between n (o+(k+l)) n) L β) D = D) : siteMean (between n o n) L β D = D := by
  refine siteMean_self hL ?_
  have h₁ : OnSites (between n o n) (Q*chainTurn x ho) :=
    (hs.mono fun j hj => by
      rw [mem_between] at *
      exact ⟨by omega,j.isLt⟩).mul ((chainTurn_sites x ho).mono (between_mono le_rfl ho))
  rw [← hD,Mean.turn_apply]
  exact (h₁.star.mul ((siteMean_sites _ _ _ _).mono (between_mono (by omega) le_rfl))).mul h₁

/-- An operator of a later future commutes with the operators on the window, after conjugation by the turn. -/
theorem far_commute {D : Joint x.α d n} (hQ : Q*Qᴴ = 1 ∧ Qᴴ*Q = 1)
    (hD : Mean.turn (Q*chainTurn x ho) (siteMean (between n (o+(k+l)) n) L β) D = D)
    (a : Mat (Cfg d k × Cfg d l)) (ha : Commute Q (place x.α ho (siteHom x.α _ a))) :
    Commute (windowMean x.α ho L Z β D) ((windowTurn x)ᴴ*siteHom x.α _ a*windowTurn x) := by
  let T := Q*chainTurn x ho
  let A := place x.α ho (siteHom x.α _ a)
  have hT := far_unit x ho hQ
  have h₁ : place x.α ho ((windowTurn x)ᴴ*siteHom x.α _ a*windowTurn x) = Tᴴ*A*T := by
    have h₂ : (place x.α ho (windowTurn x))ᴴ = place x.α ho (windowTurn x)ᴴ := (map_star (place x.α ho) (windowTurn x)).symm
    have h₃ : Qᴴ*A*Q = A := by rw [Matrix.mul_assoc,← ha.eq,← Matrix.mul_assoc,hQ.2,Matrix.one_mul]
    calc _ = (chainTurn x ho)ᴴ*A*chainTurn x ho := by
          rw [map_mul (place x.α ho),map_mul (place x.α ho),← h₂,← chainTurn_eq]
      _ = (chainTurn x ho)ᴴ*(Qᴴ*A*Q)*chainTurn x ho := by rw [h₃]
      _ = Tᴴ*A*T := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc,T]
  have h₂ : Commute (siteMean (between n (o+(k+l)) n) L β (T*D*Tᴴ)) A := by
    change Commute _ (place x.α ho (siteHom x.α _ a))
    rw [place_site]
    refine (siteMean_sites (between n (o+(k+l)) n) L β _).commute_physical fun j hj => ?_
    rw [mem_between] at hj
    exact pad_before _ j hj.1
  have h₃ : Commute D (Tᴴ*A*T) := by
    rw [← hD,Mean.turn_apply]
    have h₄ (B C : Joint x.α d n) : Tᴴ*B*T*(Tᴴ*C*T) = Tᴴ*(B*C)*T := by
      calc _ = Tᴴ*B*(T*Tᴴ)*C*T := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hT.1,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    change Commute (Tᴴ*_*T) (Tᴴ*A*T)
    rw [Commute,SemiconjBy,h₄,h₄,h₂.eq]
  rw [Commute,SemiconjBy,← windowMean_left,← windowMean_right,h₁,h₃.eq]

/-- The matrix of the second half commutes with the operators on the first half. -/
theorem end_commute (X : PairM x.α (Cfg d l)) (a : Mat (Cfg d k)) :
    Commute (amplify x.α (siteStar (Cfg d k) (Cfg d l)) X) (siteHom x.α _ (auxHom (Cfg d k) (Cfg d l) a)) := by
  have h₁ : 0+(k+l) ≤ k+l := by omega
  apply place_injective h₁
  rw [map_mul (place x.α h₁),map_mul (place x.α h₁),place_second,place_left]
  refine ((pad_sites (n:=k+l) (o:=0+k) (X : Joint x.α d l)).commute_physical fun j hj => ?_).eq
  rw [mem_between] at hj
  exact pad_before a j hj.1

/-- The turn of an operator on the first half does not depend on the matrix of the second half. -/
theorem turn_first (a : Mat (Cfg d k)) : (windowTurn x)ᴴ*siteHom x.α _ (auxHom (Cfg d k) (Cfg d l) a)*windowTurn x =
    x.Jᴴ*siteHom x.α _ (auxHom (Cfg d k) (Cfg d l) a)*x.J := by
  let E := amplify x.α (siteStar (Cfg d k) (Cfg d l)) x.R
  have hE : Eᴴ = amplify x.α (siteStar (Cfg d k) (Cfg d l)) x.Rᴴ := (map_star (amplify x.α (siteStar (Cfg d k) (Cfg d l))) x.R).symm
  have h₂ : Eᴴ*E = 1 := by rw [hE,← map_mul,x.unitary₂.2,map_one]
  have h₃ := (end_commute x x.R a).eq
  change (E*x.J)ᴴ*_*(E*x.J) = _
  change E*_ = _*E at h₃
  calc _ = x.Jᴴ*Eᴴ*(siteHom x.α _ (auxHom (Cfg d k) (Cfg d l) a)*E)*x.J := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = x.Jᴴ*(Eᴴ*E)*siteHom x.α _ (auxHom (Cfg d k) (Cfg d l) a)*x.J := by
        rw [← h₃]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₂,Matrix.mul_one]

/-- The turn of an operator on the second half. -/
theorem turn_second (a : Mat (Cfg d l)) : (windowTurn x)ᴴ*siteHom x.α _ (siteHom (Cfg d k) (Cfg d l) a)*windowTurn x =
    x.Jᴴ*amplify x.α (siteStar (Cfg d k) (Cfg d l)) (x.Rᴴ*siteHom x.α _ a*x.R)*x.J := by
  let E := amplify x.α (siteStar (Cfg d k) (Cfg d l))
  have hE : (E x.R)ᴴ = E x.Rᴴ := (map_star E x.R).symm
  have h₁ : siteHom x.α _ (siteHom (Cfg d k) (Cfg d l) a) = E (siteHom x.α _ a) := by
    have h₂ : 0+(k+l) ≤ k+l := by omega
    apply place_injective h₂
    rw [place_right]
    exact ((place_second h₂ (siteHom x.α _ a)).trans (pad_site a)).symm
  rw [h₁,map_mul,map_mul]
  change (E x.R*x.J)ᴴ*_*(E x.R*x.J) = _
  rw [conjTranspose_mul,hE]
  simp only [Matrix.mul_assoc]
  rfl

include hQ in
theorem EndTurn.first (a : Obs d k) : Commute Q (siteHom x.α (Cfg d n) (padL d 0 n o k a)) := by
  refine hQ.sites.commute_physical fun j hj => ?_
  rw [mem_between] at hj
  exact pad_before a j hj.1

/-- The conditional expectations of a chain at a cut in a window. The matrix Q allows for the join of the rows at the end of the window. -/
def chainSides : Sides x p (siteHom x.α (Cfg d n) (L+Z)) β where
  herm := (hr.lower (c:=o) le_rfl (by omega)).energy_herm
  embed := place x.α ho
  central X := (hr.shorten hm).commute_window (place_sites ho X)
  mean := windowMean x.α ho L Z β
  mean_left X Y := windowMean_left ho β X Y
  mean_right X Y := windowMean_right ho β X Y
  mean_one := windowMean_one ho β (hr.shorten hm)
  mean_state Y := windowMean_state ho β (hr.shorten hm) Y
  left := siteMean (between n o n) L β
  left_size := by
    have := (hr.upper (c:=o) le_rfl (by omega)).mean (α:=x.α) (β:=β)
    rw [add_comm] at this
    exact this.size
  past := siteMean (between n 0 (o+k)) Z β
  isPast := (hr.lower (by omega) (by omega)).mean
  future := Mean.turn (chainJoin x ho) (siteMean (between n (o+k) n) L β)
  isFuture := by
    have := (hr.upper (c:=o+k) (by omega) (by omega)).mean (α:=x.α) (β:=β)
    rw [add_comm] at this
    exact this.conjugate (hr.lower (c:=o) le_rfl (by omega)).energy_herm (chainJoin_unit x ho).1 (chainJoin_unit x ho).2
      ((hr.shorten hm).commute_window (chainJoin_sites x ho))
  far := Mean.turn (Q*chainTurn x ho) (siteMean (between n (o+(k+l)) n) L β)
  isFar := by
    have := (hr.upper (c:=o+(k+l)) (by omega) (by omega)).mean (α:=x.α) (β:=β)
    rw [add_comm] at this
    have hu := far_unit x ho hQ.unit
    exact this.conjugate (hr.lower (c:=o) le_rfl (by omega)).energy_herm hu.1 hu.2 (hr.commute_window
      ((hQ.sites.mono (between_mono (by omega) le_rfl)).mul ((chainTurn_sites x ho).mono (between_mono le_rfl (by omega)))))
  past_register F := by
    rw [place_aux]
    exact siteMean_self hr.herm' (OnSites.aux F)
  future_register F := by
    have h₁ : place x.α ho (x.Jᴴ*auxHom x.α _ F*x.J) = (chainJoin x ho)ᴴ*auxHom x.α _ F*chainJoin x ho := by
      have h₂ : (chainJoin x ho)ᴴ = place x.α ho x.Jᴴ := (map_star (place x.α ho) x.J).symm
      rw [map_mul (place x.α ho),map_mul (place x.α ho),place_aux,h₂]
      rfl
    have h₂ := (chainJoin_unit x ho).1
    have h₃ : chainJoin x ho*((chainJoin x ho)ᴴ*auxHom x.α _ F*chainJoin x ho)*(chainJoin x ho)ᴴ = auxHom x.α _ F := by
      calc _ = chainJoin x ho*(chainJoin x ho)ᴴ*auxHom x.α _ F*(chainJoin x ho*(chainJoin x ho)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h₂,Matrix.one_mul,Matrix.mul_one]
    rw [h₁,Mean.turn_apply,h₃,siteMean_self hr.herm (OnSites.aux F)]
  past_left B hB := past_window ho β (hr.shorten hm) hB
  past_mean B hB a := past_commute ho β (hr.shorten hm) hB a
  far_left D hD := far_left x ho β hr.herm hQ.sites hD
  far_mean D hD a := by
    rw [← turn_first x a]
    exact far_commute x ho β hQ.unit hD _ (by rw [place_left]; exact EndTurn.first x p hQ a)
  far_pointer D hD i := by
    constructor
    · rw [← turn_second x (p.D i)]
      exact far_commute x ho β hQ.unit hD _ (by rw [place_right]; exact (hQ.pointer i).1)
    · rw [← turn_second x (p.D i)ᴴ]
      exact far_commute x ho β hQ.unit hD _ (by rw [place_right]; exact (hQ.pointer i).2)

end Sides
end Kpz.ThermalCorrected
