import Kpz.ThermalCorrected.RegisterStep
import Kpz.ThermalCorrected.PatternRegisters
import Kpz.YangianCorrected.WindowExchange

/-!
# The order of the rows of registers

The rows of two registers of different sizes can be exchanged with the unitary matrix of the network of all spin registers. The error is smaller than any power of the
smaller size that the order of the correction allows. It follows that the rows of two lists can be exchanged with the matrix that restores the order of the registers.
-/

noncomputable section
open Matrix hiding scalar
open Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps Consistent)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
open Fundamental Symmetric Cartesian

section Pair
variable {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

theorem productStar_swap (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y)) (X : PairM α β) :
    productStar g f (fun X Y => (hc Y X).symm) (SpinPair.swap α β X) = productStar f g hc X := by
  rw [Kpz.Rows.Finite.kron_decomp X]
  simp only [map_sum,map_smul,map_mul,SpinPair.swap_aux,SpinPair.swap_site,productStar_aux,productStar_site]
  try exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [(hc _ _).eq]

theorem extend_left (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y)) (X : PairM α δ) :
    extendStar δ (productStar f g hc) (Mixed.left α β δ X) = extendStar δ f X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change productStar f g hc (auxHom α β (blkM X x y)) a b = f (blkM X x y) a b
  rw [productStar_aux]

theorem extend_right (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y)) (Y : PairM β δ) :
    extendStar δ (productStar f g hc) (Mixed.right α β δ Y) = extendStar δ g Y := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change productStar f g hc (siteHom α β (blkM Y x y)) a b = g (blkM Y x y) a b
  rw [productStar_site]

end Pair

namespace Registers
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) {W : Network HalfSpin.rows} {z : ℝ}

/-- The matrix of the network that exchanges a register with a larger one is the matrix of the corrected rows. -/
theorem link_rational (hz : z ≠ 0) (hW : W.u = z⁻¹) {i j : ι} (hij : j ≠ i) (hs : R.size i < R.size j) :
    W.link (R.slot i) (R.slot j) = productStar (R.put j) (R.put i) (R.apart j i hij) (Pair.rational (R.size j) (R.size i) (-(z:ℂ))) := by
  have h₁ : W.link (R.slot i) (R.slot j) = insertPair (R.put i) (R.put j) (SpinPair.link W.u (R.size i) (R.size j)) := rfl
  have h₂ : (SpinPair.ordered W.u (R.size j) (R.size i))ᴴ = Pair.rational (R.size j) (R.size i) (-(z:ℂ)) := by
    have h₃ : SpinPair.ordered W.u (R.size j) (R.size i) = Pair.rational (R.size j) (R.size i) (z:ℂ) := by
      rw [SpinPair.ordered,hW]
      exact linkMatrix_eq hz
    rw [h₃]
    exact Pair.rational_star hs.le z
  rw [h₁,← productStar_apply _ _ (fun X Y => (R.apart j i hij Y X).symm),SpinPair.link,ite_eq_right (not_le.mpr hs),
    ← SpinPair.swap_star,h₂]
  exact productStar_swap _ _ _ _

end Registers

/-- Two rows, one after the other, and a matrix on the registers that exchanges them up to an error. -/
def Exchanged {d n : ℕ} [NeZero d] {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Mat Ω) (X Y : Joint Ω d n) (ε : ℝ) : Prop :=
  ‖X*Y*auxHom Ω (Cfg d n) M-auxHom Ω (Cfg d n) M*(Y*X)‖ ≤ ε

section Rows
variable {d : ℕ} [NeZero d] {S : Cartesian (One d)} {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ}

omit S [Fintype γ] [DecidableEq γ] P in
/-- The constant for the exchange of two rows. -/
def exchangeCost (L a e : ℕ) (K : ℝ) : ℝ := (8*(e:ℝ)+5)*(Family.cost L (a+2) K+Family.shortCost L K)

theorem exchangeCost_nonneg (L a e : ℕ) (K : ℝ) : 0 ≤ exchangeCost L a e K :=
  mul_nonneg (by positivity) (add_nonneg (Family.cost_nonneg L (a+2) K) (Family.shortCost_nonneg L K))

/-- The rows of a family of corrections for two registers of different sizes are exchanged by the matrix of the network, up to a small error. -/
theorem family_exchange {ω : Type} [DecidableEq ω] {n : ℕ} {F : Family ω (Mat (Cfg d n))} {A : Finset ω} {r L e a : ℕ} {K b z : ℝ} (ht : F.Tested A r) (hW : F.Windows A L K) (hz : z ≠ 0) (hz₁ : |z| ≤ 1/2)
    (hzb : |z| ≤ b/2) (hz₂ : |z| ≤ 1/8) (he : 0 < e) (hr : 2*(a+2)*r ≤ e) (hL : 2*e+1 ≤ L) {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) {i j : ι}
    (hi : Ready L K b (a+2) (R.size i)) (hj : Ready L K b (a+2) (R.size j)) (hs : 4 ≤ R.size i) {X : Network HalfSpin.rows} (hX : X.u = z⁻¹) (hij : j ≠ i) (hsize : 2*R.size i ≤ R.size j) (k : ℕ) :
    Exchanged (X.link (R.slot i) (R.slot j)) (extendStar (Cfg d n) (R.put j) ((ht.intervals hW hj).whole hz₁ e 0 k)) (extendStar (Cfg d n) (R.put i) ((ht.intervals hW hi).whole hz₁ e 0 k))
      ((2*k+1)*(exchangeCost L a e K/(R.size i : ℝ)^a)) := by
  let c₁ := Family.cost L (a+2) K
  have hc₁ : 0 ≤ c₁ := Family.cost_nonneg L (a+2) K
  have hc₂ : 0 ≤ Family.shortCost L K := Family.shortCost_nonneg L K
  let s := R.size j
  let w := R.size i
  have hw₄ : 4 ≤ w := hs
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hws : (w:ℝ) ≤ s := by exact_mod_cast (by omega : w ≤ s)
  let U := ht.intervals hW hj
  let V := ht.intervals hW hi
  let δ := c₁/(w:ℝ)^(a+2)
  have hδ : 0 ≤ δ := by positivity
  have hU : Consistent (U.realRows hz₁) e δ := (U.consistent ht hW hj he hr hL hz₁ hzb).enlarge (by
    simp only [δ]; gcongr)
  have hV : Consistent (V.realRows hz₁) e δ := V.consistent ht hW hi he hr hL hz₁ hzb
  have hmain := U.long_exchange V ht hW (p:=a) hL hsize (by omega) le_rfl hz₂ hδ hU hV (Nat.zero_le k)
  let F := productStar (R.put j) (R.put i) (R.apart j i hij)
  have hlink : X.link (R.slot i) (R.slot j) = F (Pair.rational s w (-(z:ℂ))) := R.link_rational hz hX hij (by omega)
  let x : PairM (SymIdx 2 s) (Cfg d n) := U.whole hz₁ e 0 k
  let y : PairM (SymIdx 2 w) (Cfg d n) := V.whole hz₁ e 0 k
  let C : PairM (SymIdx 2 s × SymIdx 2 w) (Cfg d n) := auxHom _ _ (Pair.rational s w (-(z:ℂ)))
  have e₁ : extendStar (Cfg d n) F (Mixed.left (SymIdx 2 s) (SymIdx 2 w) (Cfg d n) x*Mixed.right (SymIdx 2 s) (SymIdx 2 w) (Cfg d n) y*C-
      C*(Mixed.right (SymIdx 2 s) (SymIdx 2 w) (Cfg d n) y*Mixed.left (SymIdx 2 s) (SymIdx 2 w) (Cfg d n) x)) =
      extendStar (Cfg d n) (R.put j) x*extendStar (Cfg d n) (R.put i) y*auxHom Ω (Cfg d n) (X.link (R.slot i) (R.slot j))-
        auxHom Ω (Cfg d n) (X.link (R.slot i) (R.slot j))*(extendStar (Cfg d n) (R.put i) y*extendStar (Cfg d n) (R.put j) x) := by
    rw [map_sub,map_mul,map_mul,map_mul,map_mul,extend_left,extend_right,extendStar_aux,← hlink]
  change ‖extendStar (Cfg d n) (R.put j) x*extendStar (Cfg d n) (R.put i) y*auxHom Ω (Cfg d n) (X.link (R.slot i) (R.slot j))-
        auxHom Ω (Cfg d n) (X.link (R.slot i) (R.slot j))*(extendStar (Cfg d n) (R.put i) y*extendStar (Cfg d n) (R.put j) x)‖ ≤ _
  rw [← e₁]
  refine (NonUnitalStarAlgHom.norm_apply_le (extendStar (Cfg d n) F) _).trans (hmain.trans ?_)
  have k₁ : δ ≤ c₁/(w:ℝ)^a := div_le_div_of_nonneg_left hc₁ (by positivity) (pow_le_pow_right₀ hw₁ (by omega))
  rw [Nat.sub_zero]
  calc _ ≤ (2*(k:ℝ)+1)*(8*(e:ℝ)+5)*(c₁/(w:ℝ)^a+Family.shortCost L K/(w:ℝ)^a) := by gcongr
    _ = _ := by rw [exchangeCost]; ring

/-- The rows of a pattern for two registers of different sizes are exchanged by the matrix of the network. -/
theorem pattern_exchange {r : ℕ} (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) {L e a : ℕ} {b z : ℝ} (hz : z ≠ 0) (hz₁ : |z| ≤ 1/2) (hzb : |z| ≤ b/2) (hz₂ : |z| ≤ 1/8)
    (he : 0 < e) (hr : 2*(a+2)*r ≤ e) (hL : 2*e+1 ≤ L) {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) (hR : ∀ i, Ready L (P.size L) b (a+2) (R.size i))
    (hs : ∀ i, 4 ≤ R.size i) {X : Network HalfSpin.rows} (hX : X.u = z⁻¹) {i j : ι} (hij : j ≠ i) (hsize : 2*R.size i ≤ R.size j) (n k : ℕ) :
    Exchanged (X.link (R.slot i) (R.slot j))
      (liftRow (R.put j) ((patternRows R h hw hR hz₁ hzb hs (Nat.succ_pos _) he hr hL).steps j n) 0 k : Joint Ω d n)
      (liftRow (R.put i) ((patternRows R h hw hR hz₁ hzb hs (Nat.succ_pos _) he hr hL).steps i n) 0 k : Joint Ω d n) ((2*k+1)*(exchangeCost L a e (P.size L)/(R.size i : ℝ)^a)) :=
  family_exchange (h.tested hw n) (P.windows n L) hz hz₁ hzb hz₂ he hr hL R (hR i) (hR j) (hs i) hX hij hsize k

end Rows

section Lists
variable {d n : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {W : Network HalfSpin.rows} {e : ℕ} {c : ℝ} (P : RegisterRows R d e c)

theorem Exchanged.symm_adjoint {M : Mat Ω} (hM : Mᴴ*M = 1) {X Y : Joint Ω d n} {ε : ℝ} (h : Exchanged M X Y ε) :
    ‖Y*X*auxHom Ω (Cfg d n) Mᴴ-auxHom Ω (Cfg d n) Mᴴ*(X*Y)‖ ≤ ε := by
  let m := auxHom Ω (Cfg d n) M
  have hm : auxHom Ω (Cfg d n) Mᴴ = mᴴ := (conjTranspose_auxHom M).symm
  have h₁ : mᴴ*m = 1 := by rw [← hm,← map_mul,hM,map_one]
  have h₂ : m*mᴴ = 1 := mul_eq_one_comm.mp h₁
  have e₁ : Y*X*mᴴ-mᴴ*(X*Y) = -(mᴴ*(X*Y*m-m*(Y*X))*mᴴ) := by
    calc _ = (mᴴ*m)*(Y*X)*mᴴ-mᴴ*(X*Y)*(m*mᴴ) := by rw [h₁,h₂,Matrix.one_mul,Matrix.mul_one]
      _ = _ := by noncomm_ring
  have h₃ : ‖mᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry h₁
  rw [hm,e₁,norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h₃).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₃).trans h)))

/-- Two exchanges, one after the other. -/
theorem Exchanged.mul {M M' : Mat Ω} (hM : ‖M‖ ≤ 1) (hM' : ‖M'‖ ≤ 1) {X X' Y : Joint Ω d n} (hX : ‖X‖ ≤ 1) (hX' : ‖X'‖ ≤ 1) {ε ε' : ℝ} (h : Exchanged M X Y ε) (h' : Exchanged M' X' Y ε')
    (h₁ : Commute X (auxHom Ω (Cfg d n) M')) (h₂ : Commute X' (auxHom Ω (Cfg d n) M)) : Exchanged (M'*M) (X*X') Y (ε+ε') := by
  let m := auxHom Ω (Cfg d n) M
  let m' := auxHom Ω (Cfg d n) M'
  have e₁ : X*X'*Y*(m'*m)-m'*m*(Y*(X*X')) = X*(X'*Y*m'-m'*(Y*X'))*m+m'*(X*Y*m-m*(Y*X))*X' := by
    have k₁ : X*m' = m'*X := h₁.eq
    have k₂ : X'*m = m*X' := h₂.eq
    have k₃ : X*(m'*(Y*X'))*m = m'*(X*Y*m)*X' := by
      calc _ = X*m'*Y*(X'*m) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [k₁,k₂]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,k₃]
    simp only [Matrix.mul_assoc]
    abel
  have b₁ : ‖m‖ ≤ 1 := (aux_norm_le M).trans hM
  have b₂ : ‖m'‖ ≤ 1 := (aux_norm_le M').trans hM'
  rw [Exchanged,map_mul,e₁,add_comm ε]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) b₁).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans h')))
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hX').trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) b₂).trans h)))

/-- The same for a product on the right side. -/
theorem Exchanged.mul_right {M M' : Mat Ω} (hM : ‖M‖ ≤ 1) (hM' : ‖M'‖ ≤ 1) {X Y Y' : Joint Ω d n} (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1) {ε ε' : ℝ} (h : Exchanged M X Y ε) (h' : Exchanged M' X Y' ε')
    (h₁ : Commute Y (auxHom Ω (Cfg d n) M')) (h₂ : Commute Y' (auxHom Ω (Cfg d n) M)) : Exchanged (M*M') X (Y*Y') (ε+ε') := by
  let m := auxHom Ω (Cfg d n) M
  let m' := auxHom Ω (Cfg d n) M'
  have e₁ : X*(Y*Y')*(m*m')-m*m'*(Y*Y'*X) = (X*Y*m-m*(Y*X))*(Y'*m')+m*Y*(X*Y'*m'-m'*(Y'*X)) := by
    have k₁ : Y*m' = m'*Y := h₁.eq
    have k₂ : Y'*m = m*Y' := h₂.eq
    have k₃ : X*Y*Y'*(m*m') = X*Y*m*(Y'*m') := by
      calc _ = X*Y*(Y'*m)*m' := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [k₂]; simp only [Matrix.mul_assoc]
    have k₄ : m*Y*(m'*(Y'*X)) = m*m'*(Y*Y'*X) := by
      calc _ = m*(Y*m')*(Y'*X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [k₁]; simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul,Matrix.mul_sub,k₄,← Matrix.mul_assoc X Y Y',k₃]
    simp only [Matrix.mul_assoc]
    abel
  have b₁ : ‖m‖ ≤ 1 := (aux_norm_le M).trans hM
  have b₂ : ‖m'‖ ≤ 1 := (aux_norm_le M').trans hM'
  rw [Exchanged,map_mul,e₁]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le _ _).trans (mul_le_one₀ hY' (norm_nonneg _) b₂))).trans h)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ((norm_mul_le _ _).trans (mul_le_one₀ b₁ (norm_nonneg _) hY))).trans h')

/-- The product of some operators in the order of a list. -/
def rowProduct (x : ι → Joint Ω d n) (L : List ι) : Joint Ω d n := (L.map x).prod

omit [NeZero d] in
theorem rowProduct_append (x : ι → Joint Ω d n) (L L' : List ι) : rowProduct x (L++L') = rowProduct x L*rowProduct x L' := by
  rw [rowProduct,List.map_append,List.prod_append]; rfl

variable (R) in
/-- Unitary operators, each of which uses one register only. -/
structure Separate (x : ι → Joint Ω d n) : Prop where
  unit : ∀ i, (x i)ᴴ*x i = 1
  apart : ∀ i j, j ≠ i → ∀ F, Commute (x i) (auxHom Ω (Cfg d n) (R.put j F))

omit [NeZero d] in
theorem Separate.product_unit {x : ι → Joint Ω d n} (H : Separate R x) (L : List ι) : (rowProduct x L)ᴴ*rowProduct x L = 1 := IsUnitary.prod L _ fun i _ => H.unit i

omit [NeZero d] in
theorem Separate.outside {x : ι → Joint Ω d n} (H : Separate R x) {L : List ι} {F : Mat Ω} (hF : ∀ i ∈ L, Commute (x i) (auxHom Ω (Cfg d n) F)) :
    Commute (rowProduct x L) (auxHom Ω (Cfg d n) F) := Commute.list_prod_left _ _ fun y hy => by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact hF i hi

/-- The products of two lists are exchanged by the matrix that restores the order of the registers. -/
theorem Separate.exchange {x : ι → Joint Ω d n} (H : Separate R x) (hc : ∀ i (F : Mat Ω), F ∈ R.commutant [i] → Commute (x i) (auxHom Ω (Cfg d n) F)) {ε : ℝ} {A T : List ι}
    (hA : A.Nodup) (hT : T.Nodup) (hAT : ∀ i ∈ T, i ∉ A) (h : ∀ i ∈ T, ∀ j ∈ A, Exchanged (W.link (R.slot i) (R.slot j)) (x j) (x i) ε) :
    Exchanged (R.sort W A T) (rowProduct x A) (rowProduct x T) (T.length*(A.length*ε)) := by
  have hu (i : ι) : ‖x i‖ ≤ 1 := norm_isometry (H.unit i)
  have hu' (L : List ι) : ‖rowProduct x L‖ ≤ 1 := norm_isometry (H.product_unit L)
  have hone (i : ι) (hi : i ∈ T) : ∀ B : List ι, B.Nodup → (∀ j ∈ B, j ∈ A) → Exchanged (R.move W i B) (rowProduct x B) (x i) (B.length*ε) := by
    intro B hB hBA
    induction B with
    | nil =>
      have e₁ : R.move W i [] = 1 := rfl
      have e₂ : rowProduct x [] = 1 := rfl
      rw [Exchanged,e₁,e₂,map_one,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,sub_self,norm_zero,List.length_nil,Nat.cast_zero,zero_mul]
    | cons j B ih =>
      obtain ⟨hj,hB'⟩ := List.nodup_cons.mp hB
      have hiA (x : ι) (hx : x ∈ j :: B) : i ≠ x := fun e => hAT i hi (e ▸ hBA x hx)
      have hiB : i ∉ B := fun hh => hiA i (List.mem_cons_of_mem j hh) rfl
      have e₁ : R.move W i (j :: B) = R.move W i B*W.link (R.slot i) (R.slot j) := by
        simp only [Registers.move,Network.outgoing,List.map_cons,List.reverse_cons,List.map_append,List.prod_append,List.map_nil,List.prod_singleton]
      have c₁ : Commute (x j) (auxHom Ω (Cfg d n) (R.move W i B)) := hc j _ fun l hl X => by
        cases List.mem_singleton.mp hl
        exact R.move_commutant (i:=i) (j:=j) (hiA j List.mem_cons_self).symm hj X
      have c₂ : Commute (rowProduct x B) (auxHom Ω (Cfg d n) (W.link (R.slot i) (R.slot j))) := H.outside fun y hy => hc y _ fun l hl X => by
        cases List.mem_singleton.mp hl
        exact W.link_comm (R.slot_apart (hiA y (List.mem_cons_of_mem j hy)).symm) (R.slot_apart fun e : y = j => hj (e ▸ hy)) X
      have k₁ := (h i hi j (hBA j List.mem_cons_self)).mul (norm_isometry (W.link_unit (R.slot_apart (hiA j List.mem_cons_self)))) (norm_isometry (R.move_unit W hiB)) (hu _) (hu' _)
        (ih hB' fun x hx => hBA x (List.mem_cons_of_mem j hx)) c₁ c₂
      rw [e₁,List.length_cons]
      refine LE.le.trans k₁ (le_of_eq ?_)
      push_cast
      ring
  induction T with
  | nil =>
    have e₁ : R.sort W A [] = 1 := rfl
    have e₂ : rowProduct x [] = 1 := rfl
    rw [Exchanged,e₁,e₂,map_one,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,sub_self,norm_zero,List.length_nil,Nat.cast_zero,zero_mul]
  | cons i T ih =>
    obtain ⟨hi,hT'⟩ := List.nodup_cons.mp hT
    have hTA (x : ι) (hx : x ∈ T) : x ∉ A := hAT x (List.mem_cons_of_mem i hx)
    have e₁ : R.sort W A (i :: T) = R.move W i A*R.sort W A T := by rw [Registers.sort,List.map_cons,List.prod_cons]; rfl
    have c₁ : Commute (x i) (auxHom Ω (Cfg d n) (R.sort W A T)) := hc i _ (R.sort_commutant (D:=[i]) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hAT i List.mem_cons_self)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hi))
    have c₂ : Commute (rowProduct x T) (auxHom Ω (Cfg d n) (R.move W i A)) := H.outside fun y hy => hc y _ fun l hl X => by
      cases List.mem_singleton.mp hl
      exact R.move_commutant (i:=i) (j:=y) (fun e => hi (e ▸ hy)) (hTA y hy) X
    have k₁ := (hone i List.mem_cons_self A hA fun _ hx => hx).mul_right (norm_isometry (R.move_unit W (hAT i List.mem_cons_self))) (norm_isometry (R.sort_unit W hTA)) (hu _) (hu' _)
      (ih hT' hTA (fun x hx => h x (List.mem_cons_of_mem i hx)) fun x hx => hone x (List.mem_cons_of_mem i hx)) c₁ c₂
    rw [e₁,List.length_cons]
    refine LE.le.trans k₁ (le_of_eq ?_)
    push_cast
    ring

/-- The complete row of one register on an interval. -/
def liftedRow (l k : ℕ) (i : ι) : Joint Ω d n := (liftRow (R.put i) (P.steps i n) l k : Joint Ω d n)

theorem list_rows (L : List ι) (l k : ℕ) : (P.list n L l k : Joint Ω d n) = rowProduct (liftedRow P l k) L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change _*(P.list n L l k : Joint Ω d n) = _
    rw [ih,rowProduct,rowProduct,List.map_cons,List.prod_cons]
    rfl

theorem lifted_commutant (l k : ℕ) (i : ι) {F : Mat Ω} (hF : F ∈ R.commutant [i]) : Commute (liftedRow P l k i : Joint Ω d n) (auxHom Ω (Cfg d n) F) :=
  extendStar_commutes _ _ _ fun X => hF i (List.mem_singleton.mpr rfl) X

theorem lifted_separate (l k : ℕ) : Separate R (liftedRow P l k : ι → Joint Ω d n) :=
  ⟨fun _ => Unitary.coe_star_mul_self _,fun i j hij F => lifted_commutant P l k i (R.put_commutant (by simpa using hij) F)⟩

/-- The rows of two lists are exchanged by the matrix that restores the order of the registers. -/
theorem list_exchange {ε : ℝ} {l k : ℕ} {A T : List ι} (hA : A.Nodup) (hT : T.Nodup) (hAT : ∀ i ∈ T, i ∉ A)
    (h : ∀ i ∈ T, ∀ j ∈ A, Exchanged (W.link (R.slot i) (R.slot j)) (liftRow (R.put j) (P.steps j n) l k : Joint Ω d n) (liftRow (R.put i) (P.steps i n) l k : Joint Ω d n) ε) :
    Exchanged (R.sort W A T) (P.list n A l k : Joint Ω d n) (P.list n T l k : Joint Ω d n) (T.length*(A.length*ε)) := by
  rw [list_rows,list_rows]
  exact (lifted_separate P l k).exchange (fun i F hF => lifted_commutant P l k i hF) hA hT hAT h

/-- The rows with a bounded memory up to a site are close to the products of the rows. -/
theorem short_close (h : ℕ) {L : List ι} (hL : L.Nodup) (hD : P.load L ≤ 1) {y : ℕ} (hy : y ≤ n+1) :
    ‖rowMatrix (P.short h n L) 0 y-(P.list (n+1) L 0 y : Joint Ω d (n+1))‖ ≤ 2*(n+1 : ℕ)*P.load L^(h+1) := by
  have h₁ := (P.listRow (n+1) hL).close (P.load_nonneg L) h (Nat.zero_le y) hy
  have h₂ := (RegisterEnds.tail_le (P.load_nonneg L) hD h).2.1
  have h₃ := (RegisterEnds.tail_le (P.load_nonneg L) hD h).1
  have h₄ : ((y-0 : ℕ):ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast (by omega : y-0 ≤ n+1)
  calc _ ≤ _ := h₁
    _ ≤ ((n+1 : ℕ):ℝ)*(2*P.load L^(h+1)) := by gcongr
    _ = _ := by ring

theorem product_near {σ : Type} [Fintype σ] [DecidableEq σ] {X X' Y Y' : Mat σ} (hX : ‖X‖ ≤ 1) (hY : ‖Y'‖ ≤ 1) {a b : ℝ} (h : ‖X-X'‖ ≤ a) (h' : ‖Y-Y'‖ ≤ b) : ‖X*Y-X'*Y'‖ ≤ a+b := by
  have e₁ : X*Y-X'*Y' = (X-X')*Y'+X*(Y-Y') := by noncomm_ring
  rw [e₁]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hY).trans h))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans h')))

/-- The rows of the longer sorted list are the rows of its parts, up to the matrix that restores the order and a small error. -/
theorem short_relation (h : ℕ) {H T A : List ι} (hD : (H++(T++A)).Nodup) (hl : P.load (H++(T++A)) ≤ 1) {y : ℕ} (hy : y ≤ n+1) {ε : ℝ}
    (hx : Exchanged (R.sort W A T) (P.list (n+1) A 0 y : Joint Ω d (n+1)) (P.list (n+1) T 0 y : Joint Ω d (n+1)) ε) :
    ‖rowMatrix (P.short h n (H++(T++A))) 0 y*auxHom Ω (Cfg d (n+1)) (R.sort W A T)ᴴ-
      auxHom Ω (Cfg d (n+1)) (R.sort W A T)ᴴ*(rowMatrix (P.short h n H) 0 y*(rowMatrix (P.short h n A) 0 y*rowMatrix (P.short h n T) 0 y))‖ ≤
        ε+8*(n+1 : ℕ)*P.load (H++(T++A))^(h+1) := by
  obtain ⟨hH,hTA',hHTA⟩ := List.nodup_append.mp hD
  obtain ⟨hT,hA,hTA₀⟩ := List.nodup_append.mp hTA'
  have hTA (i : ι) (hi : i ∈ T) : i ∉ A := fun hh => hTA₀ i hi i hh rfl
  have hHA (i : ι) (hi : i ∈ H) : i ∉ A := fun hh => hHTA i hi i (List.mem_append_right _ hh) rfl
  have hHT (i : ι) (hi : i ∈ H) : i ∉ T := fun hh => hHTA i hi i (List.mem_append_left _ hh) rfl
  have l₁ := P.load_nonneg H
  have l₂ := P.load_nonneg T
  have l₃ := P.load_nonneg A
  have l₄ : P.load (H++(T++A)) = P.load H+(P.load T+P.load A) := by rw [P.load_append,P.load_append]
  let lam := P.load (H++(T++A))
  let q : ℝ := 2*(n+1 : ℕ)*lam^(h+1)
  have hq (L : List ι) (hL : L.Nodup) (hL' : P.load L ≤ lam) : ‖rowMatrix (P.short h n L) 0 y-(P.list (n+1) L 0 y : Joint Ω d (n+1))‖ ≤ q := by
    refine (short_close P h hL (hL'.trans hl) hy).trans ?_
    have := P.load_nonneg L
    simp only [q]
    gcongr
  have hu (V : unitary (Joint Ω d (n+1))) : ‖(V : Joint Ω d (n+1))‖ ≤ 1 := norm_isometry (Unitary.coe_star_mul_self V)
  have hr (T : Steps (Joint Ω d (n+1))) : ‖rowMatrix T 0 y‖ ≤ 1 := norm_isometry (rowMatrix_unit 0 y).2
  let s := auxHom Ω (Cfg d (n+1)) (R.sort W A T)ᴴ
  have hs : ‖s‖ ≤ 1 := (aux_norm_le _).trans (by rw [l2_opNorm_conjTranspose]; exact norm_isometry (R.sort_unit W hTA))
  let pH : Joint Ω d (n+1) := P.list (n+1) H 0 y
  let pT : Joint Ω d (n+1) := P.list (n+1) T 0 y
  let pA : Joint Ω d (n+1) := P.list (n+1) A 0 y
  have hP : (P.list (n+1) (H++(T++A)) 0 y : Joint Ω d (n+1)) = pH*(pT*pA) := by rw [P.list_append,P.list_append]; rfl
  have hsH : Commute pH s := (P.listRow (n+1) hH).outside 0 y _ (R.commutant_star (R.sort_commutant hHA hHT))
  have h₁ : ‖pH*(pT*pA)*s-s*(pH*(pA*pT))‖ ≤ ε := by
    have e₁ : pH*(pT*pA)*s-s*(pH*(pA*pT)) = pH*(pT*pA*s-s*(pA*pT)) := by
      rw [← Matrix.mul_assoc s,← hsH.eq,Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    rw [e₁]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (hx.symm_adjoint (R.sort_unit W hTA)))
  have h₂ := hq _ hD le_rfl
  rw [hP] at h₂
  have h₃ : ‖rowMatrix (P.short h n H) 0 y*(rowMatrix (P.short h n A) 0 y*rowMatrix (P.short h n T) 0 y)-pH*(pA*pT)‖ ≤ q+(q+q) :=
    product_near (hr _) ((norm_mul_le _ _).trans (mul_le_one₀ (hu _) (norm_nonneg _) (hu _))) (hq H hH (by simp only [lam]; linarith))
      (product_near (hr _) (hu _) (hq A hA (by simp only [lam]; linarith)) (hq T hT (by simp only [lam]; linarith)))
  let x := rowMatrix (P.short h n (H++(T++A))) 0 y
  let y' := rowMatrix (P.short h n H) 0 y*(rowMatrix (P.short h n A) 0 y*rowMatrix (P.short h n T) 0 y)
  have e₂ : x*s-s*y' = (x-pH*(pT*pA))*s+(pH*(pT*pA)*s-s*(pH*(pA*pT)))-s*(y'-pH*(pA*pT)) := by noncomm_ring
  change ‖x*s-s*y'‖ ≤ _
  rw [e₂]
  have b₁ : ‖(x-pH*(pT*pA))*s‖ ≤ q := (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans h₂)
  have b₂ : ‖s*(y'-pH*(pA*pT))‖ ≤ q+(q+q) := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hs).trans h₃)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b₁ h₁)) b₂).trans (le_of_eq ?_))
  simp only [q,lam]
  ring

end Lists
end Kpz.ThermalCorrected
