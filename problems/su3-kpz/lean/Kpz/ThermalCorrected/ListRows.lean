import Kpz.ThermalCorrected.GibbsStability
import Kpz.ThermalCorrected.RowCut
import Kpz.ThermalCurrent.VertexLaurentTensor
import Kpz.YangianCorrected.WindowEmbedding

/-!
# Rows of lists of registers

Several registers pass through a chain one after the other. The product of their rows on an interval has steps
that depend on all the preceding sites of the interval. A step is a sum of
operators whose supports grow by a fixed length from one term to the next. Every term contains one more join of a
row than the preceding one, and a join is close to one. The norms of the terms are therefore bounded by the terms of an exponential series,
uniformly in the number of registers.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join quotient)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace Nat
namespace Kpz.ThermalCorrected

variable {d n : ℕ} {Ω κ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]

section Separate
variable [NeZero d]

omit [NeZero d] in
/-- The physical parts of an operator commute with the sites outside its support. -/
theorem block_outside {S : Finset (Fin n)} {Z : Joint κ d n} (hZ : OnSites S Z) {j : Fin n} (hj : j ∉ S) (a b : κ) :
    (siteMU j).Comm (block a b Z) := by
  intro u v
  have h₁ := congrArg (block a b) (hZ j hj u v)
  rw [SU_E,block_mul,block_mul] at h₁
  change block a b Z*loc j (eu u v) = loc j (eu u v)*block a b Z
  simpa only [block_site,Matrix.one_apply,ite_smul,one_smul,zero_smul,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true] using h₁

omit [NeZero d] in
/-- The expansion of an operator in the matrix units of the register. -/
theorem register_expansion (f : Emb κ Ω) (Z : Joint κ d n) :
    extendStar (Cfg d n) f Z = ∑ a, ∑ b, auxHom Ω (Cfg d n) (f (Matrix.single a b 1))*siteHom Ω (Cfg d n) (block a b Z) := by
  have h₁ : Z = ∑ a, ∑ b, auxHom κ (Cfg d n) (Matrix.single a b 1)*siteHom κ (Cfg d n) (block a b Z) := by
    ext ⟨a,x⟩ ⟨b,y⟩
    rw [Matrix.sum_apply,Finset.sum_eq_single a]
    · rw [Matrix.sum_apply,Finset.sum_eq_single b]
      · rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,kroneckerMap_apply,Matrix.single_apply_same,one_mul]
        rfl
      · intro b' _ hb
        rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,kroneckerMap_apply,
          Matrix.single_apply_of_ne (h:=fun hh => hb hh.2),zero_mul]
      · exact fun h => absurd (mem_univ _) h
    · intro a' _ ha
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,kroneckerMap_apply,
        Matrix.single_apply_of_ne (h:=fun hh => ha hh.1),zero_mul]
    · exact fun h => absurd (mem_univ _) h
  conv_lhs => rw [h₁]
  simp only [map_sum,map_mul,extendStar_aux,extendStar_site]

/-- Operators with different registers and different sites commute. -/
theorem separate_commute (f : Emb κ Ω) {S S' : Finset (Fin n)} (hS : Disjoint S S') {Z : Joint κ d n} (hZ : OnSites S Z)
    {X : Joint Ω d n} (hX : OnSites S' X) (h : ∀ F, Commute X (auxHom Ω (Cfg d n) (f F))) : Commute X (extendStar (Cfg d n) f Z) := by
  rw [register_expansion]
  refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => (h _).mul_right (hX.commute_physical fun j hj => ?_)
  exact block_outside hZ (fun hh => disjoint_left.mp hS hh hj) a b

omit [NeZero d] in
/-- The embedding of a register keeps the support. -/
theorem OnSites.extend (f : Emb κ Ω) {S : Finset (Fin n)} {Z : Joint κ d n} (hZ : OnSites S Z) : OnSites S (extendStar (Cfg d n) f Z) := by
  intro j hj a b
  have h₁ := congrArg (extendStar (Cfg d n) f) (hZ j hj a b)
  rw [map_mul,map_mul] at h₁
  have h₂ : extendStar (Cfg d n) f ((SU κ j).E a b) = (SU Ω j).E a b := by
    rw [SU_E,SU_E]
    exact extendStar_site _ _
  rwa [h₂] at h₁

end Separate

theorem power_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : a^(k+1)/((k+1)! : ℝ)+b*(a^k/(k ! : ℝ)) ≤ (a+b)^(k+1)/((k+1)! : ℝ) := by
  have h₁ : ∀ k : ℕ, a^(k+1)+(k+1)*b*a^k ≤ (a+b)^(k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h₂ := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      have h₃ : 0 ≤ (k+1)*b*a^k*b := by positivity
      rw [pow_succ (a+b)]
      refine le_trans ?_ h₂
      push_cast
      ring_nf at h₃ ⊢
      linarith
  rw [Nat.factorial_succ]
  push_cast
  have h₂ : 0 < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_add' _ _ _ (by positivity),div_le_div_iff_of_pos_right (by positivity)]
  refine le_trans (le_of_eq ?_) (h₁ k)
  field_simp

/-- Operators on intervals that end at the site before y and grow to the left of the cut x. Their norms decrease fast, and they commute with the matrices of a set
of other registers. -/
structure Terms (x y e : ℕ) (b D : ℝ) (𝔠 : Set (Mat Ω)) (A : ℕ → Joint Ω d n) : Prop where
  inside : ∀ k, (k+2)*e ≤ x → OnSites (between n (x-(k+1)*e) y) (A k) ∧ ‖A k‖ ≤ b*(D^k/(k ! : ℝ))
  outside : ∀ k, ∀ F ∈ 𝔠, Commute (A k) (auxHom Ω (Cfg d n) F)

/-- The operator is the sum of the terms up to an error of the size of the next term. -/
def Expands (A : ℕ → Joint Ω d n) (b D : ℝ) (K : ℕ) (Z : Joint Ω d n) : Prop := ‖Z-∑ k ∈ range (K+1), A k‖ ≤ b*(D^(K+1)/((K+1)! : ℝ))

/-- The steps of the products of rows are sums of local operators with small norms. The set contains matrices of other registers. -/
def Layers (V : Steps (Joint Ω d n)) (e : ℕ) (D : ℝ) (𝔠 : Set (Mat Ω)) : Prop :=
  ∀ j < n, ∃ A : ℕ → Joint Ω d n, Terms j (j+1) e 1 D 𝔠 A ∧ ∀ l K, l+(K+2)*e ≤ j → Expands A 1 D K (quotient V l j : Joint Ω d n)

/-- One operator near the cut, followed by zeros. -/
theorem Terms.single {x y e : ℕ} {b : ℝ} {𝔠 : Set (Mat Ω)} {Z : Joint Ω d n} (hZ : OnSites (between n (x-e) y) Z) (hb : ‖Z‖ ≤ b)
    (hc : ∀ F ∈ 𝔠, Commute Z (auxHom Ω (Cfg d n) F)) :
    Terms x y e b 0 𝔠 (fun k => if k = 0 then Z else 0) ∧ ∀ K, Expands (fun k => if k = 0 then Z else 0) b 0 K Z := by
  refine ⟨⟨fun k _ => ?_,fun k F hF => ?_⟩,fun K => ?_⟩
  · beta_reduce
    by_cases h : k = 0
    · subst h
      rw [ite_eq_left rfl,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,Nat.zero_add,Nat.one_mul]
      exact ⟨hZ,hb⟩
    · rw [ite_eq_right h,norm_zero,zero_pow h,zero_div,mul_zero]
      exact ⟨OnSites.zero,le_rfl⟩
  · beta_reduce
    by_cases h : k = 0
    · rw [ite_eq_left h]
      exact hc F hF
    · rw [ite_eq_right h]
      exact Commute.zero_left _
  · rw [Expands,Finset.sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.succ_pos K)),sub_self,norm_zero,zero_pow (Nat.succ_ne_zero K),zero_div,mul_zero]

theorem Layers.nil (e : ℕ) (𝔠 : Set (Mat Ω)) : Layers (d:=d) (n:=n) (fun _ _ => 1) e 0 𝔠 := by
  intro j hj
  have h₁ (l : ℕ) : (quotient (fun _ _ => (1 : unitary (Joint Ω d n))) l j : Joint Ω d n) = 1 := by
    rw [Window.quotient,mul_inv_cancel]
    rfl
  obtain ⟨h₂,h₃⟩ := Terms.single (x:=j) (y:=j+1) (e:=e) (𝔠:=𝔠) (Z:=(1 : Joint Ω d n)) OnSites.one
    (norm_isometry (by rw [conjTranspose_one,Matrix.one_mul])) fun F _ => Commute.one_left _
  exact ⟨_,h₂,fun l K _ => by rw [h₁]; exact h₃ K⟩

/-- The rows of one register in the algebra of all registers. -/
def liftRow (f : Emb κ Ω) (W : Steps (Joint κ d n)) : Steps (Joint Ω d n) := Window.image (extendStar (Cfg d n) f) (Window.row W)

theorem liftRow_eq (f : Emb κ Ω) (W : Steps (Joint κ d n)) (l k : ℕ) :
    (liftRow f W l k : Joint Ω d n) = extendStar (Cfg d n) f (rowMatrix W l k) := rfl

/-- A row with joins that are close to one. -/
structure NearRow (W : Steps (Joint κ d n)) (e : ℕ) (ε : ℝ) : Prop extends RowSystem W e where
  near : ∀ k, e ≤ k → k+e ≤ n → ‖(join W (k-e) k (k+e) : Joint κ d n)-1‖ ≤ ε

variable [NeZero d]

/-- Positions of the cuts in the terms of a step. -/
theorem layer_position {j k e : ℕ} (h : (k+2)*e ≤ j) : e ≤ j-(k+1)*e ∧ j-(k+1)*e+e ≤ j ∧ j-(k+1)*e-e = j-(k+2)*e ∧ e ≤ j := by
  have h₁ : (k+1)*e = k*e+e := by ring
  have h₂ : (k+2)*e = k*e+e+e := by ring
  rw [h₂] at h
  rw [h₁,h₂]
  omega

omit [NeZero d] in
theorem turn_near {U X : Joint Ω d n} (h : Uᴴ*U = 1) : ‖turnBy U X-X‖ ≤ 2*‖U-1‖*‖X‖ := by
  have h₁ : turnBy U X-X = (U-1)*X*Uᴴ+X*(U-1)ᴴ := by
    rw [turnBy,conjTranspose_sub,conjTranspose_one]
    noncomm_ring
  have h₂ : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry h
  rw [h₁]
  refine (norm_add_le _ _).trans ?_
  have h₃ : ‖(U-1)*X*Uᴴ‖ ≤ ‖U-1‖*‖X‖*1 := (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) h₂ (norm_nonneg _) (by positivity))
  have h₄ : ‖X*(U-1)ᴴ‖ ≤ ‖X‖*‖U-1‖ := (norm_mul_le _ _).trans_eq (by rw [l2_opNorm_conjTranspose])
  linarith

omit [NeZero d] in
/-- The last step of a row acts on the sites from the beginning of the row. -/
theorem RowSystem.step_sites {W : Steps (Joint κ d n)} {e l j : ℕ} (h : RowSystem W e) (hl : l ≤ j) :
    OnSites (between n l (j+1)) (W l j : Joint κ d n) := by
  have h₁ : (W l j : Joint κ d n) = rowMatrix W l (j+1)*(rowMatrix W l j)ᴴ := by
    have h₂ : Window.row W l (j+1) = W l j*Window.row W l j := Window.row_step W hl
    have h₃ : rowMatrix W l (j+1) = (W l j : Joint κ d n)*rowMatrix W l j := congrArg Subtype.val h₂
    rw [h₃,Matrix.mul_assoc,(rowMatrix_unit (T:=W) l j).1,Matrix.mul_one]
  rw [h₁]
  exact (h.sites (by omega)).mul ((h.sites hl).mono (between_mono le_rfl (Nat.le_succ j))).star

/-- Terms with two parts, where the second part is added to the next term. -/
def joinTerms (X Y : ℕ → Joint Ω d n) : ℕ → Joint Ω d n
  | 0 => X 0
  | k+1 => X (k+1)+Y k

omit [NeZero d] in
theorem joinTerms_step {b D ε : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hε : 0 ≤ ε) (k : ℕ) :
    b*(D^(k+1)/((k+1)! : ℝ))+2*ε*(b*(D^k/(k ! : ℝ))) ≤ b*((D+2*ε)^(k+1)/((k+1)! : ℝ)) := by
  have := mul_le_mul_of_nonneg_left (power_step hD (show 0 ≤ 2*ε by linarith) k) hb
  linarith

omit [NeZero d] in
theorem joinTerms_norm {X Y : ℕ → Joint Ω d n} {b D ε : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hε : 0 ≤ ε) {k : ℕ} (hX : ‖X k‖ ≤ b*(D^k/(k ! : ℝ)))
    (hY : ∀ j, j+1 = k → ‖Y j‖ ≤ 2*ε*(b*(D^j/(j ! : ℝ)))) : ‖joinTerms X Y k‖ ≤ b*((D+2*ε)^k/(k ! : ℝ)) := by
  cases k with
  | zero => exact hX.trans (by simp)
  | succ k => exact (norm_add_le _ _).trans ((add_le_add hX (hY k rfl)).trans (joinTerms_step hb hD hε k))

omit [NeZero d] in
/-- The expansion of an operator after a conjugation that splits every term into two parts. -/
theorem joinTerms_expands {A X Y : ℕ → Joint Ω d n} {b D ε : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hε : 0 ≤ ε) {K : ℕ} {U Z : Joint Ω d n} (hU : Uᴴ*U = 1)
    (hA : ∀ k ≤ K, turnBy U (A k) = X k+Y k) (hY : ‖Y K‖ ≤ 2*ε*(b*(D^K/(K ! : ℝ)))) (h : Expands A b D K Z) : Expands (joinTerms X Y) b (D+2*ε) K (turnBy U Z) := by
  have hsum (K : ℕ) : ∑ k ∈ range (K+1), (X k+Y k) = ∑ k ∈ range (K+1), joinTerms X Y k+Y K := by
    induction K with
    | zero => rw [sum_range_one,sum_range_one,joinTerms]
    | succ K ih =>
      rw [sum_range_succ,ih,sum_range_succ _ (K+1),joinTerms]
      abel
  let r := Z-∑ k ∈ range (K+1), A k
  have k₂ : turnBy U Z = ∑ k ∈ range (K+1), (X k+Y k)+turnBy U r := by
    have k₃ : Z = ∑ k ∈ range (K+1), A k+r := (add_sub_cancel _ _).symm
    have k₄ (s : Finset ℕ) (g : ℕ → Joint Ω d n) : turnBy U (∑ k ∈ s, g k) = ∑ k ∈ s, turnBy U (g k) := by
      simp only [turnBy,Matrix.mul_sum,Matrix.sum_mul]
    conv_lhs => rw [k₃,turnBy_add,k₄]
    congr 1
    exact sum_congr rfl fun k hk => hA k (Nat.le_of_lt_succ (mem_range.mp hk))
  have k₃ : turnBy U Z-∑ k ∈ range (K+1), joinTerms X Y k = Y K+turnBy U r := by
    rw [k₂,hsum]
    abel
  rw [Expands,k₃]
  refine (norm_add_le _ _).trans ((add_le_add hY ((turnBy_norm_eq hU r).le.trans h)).trans ?_)
  rw [add_comm]
  exact joinTerms_step hb hD hε K

/-- Conjugation of a sum of terms by the row of a register that does not occur in the terms. -/
theorem Terms.turn {x y e : ℕ} {b D ε : ℝ} {𝔠 𝔠' : Set (Mat Ω)} {A : ℕ → Joint Ω d n} (h : Terms x y e b D 𝔠 A) (hxy : x ≤ y) (hxn : x ≤ n) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (f : Emb κ Ω) {W : Steps (Joint κ d n)} (hW : NearRow W e ε) (hε : 0 ≤ ε) (h₁ : ∀ F, f F ∈ 𝔠) (h₂ : 𝔠' ⊆ 𝔠) (h₃ : ∀ F ∈ 𝔠', ∀ X, Commute (f X) F) :
    ∃ B : ℕ → Joint Ω d n, Terms x y e b (D+2*ε) 𝔠' B ∧ B 0 = turnBy (extendStar (Cfg d n) f (rowMatrix W (x-e) x)) (A 0) ∧
      ∀ l K Z, l+(K+2)*e ≤ x → Expands A b D K Z → Expands B b (D+2*ε) K (turnBy (extendStar (Cfg d n) f (rowMatrix W l x)) Z) := by
  let Φ := extendStar (Cfg d n) f
  let c (k : ℕ) := x-(k+1)*e
  let ρ (k : ℕ) : Joint Ω d n := Φ (rowMatrix W (c k) x)
  let J (k : ℕ) : Joint Ω d n := Φ (join W (c k-e) (c k) (c k+e) : Joint κ d n)
  let X (k : ℕ) := turnBy (ρ k) (A k)
  let Y (k : ℕ) := turnBy (ρ k) (turnBy (J k) (A k)-A k)
  let B := joinTerms X Y
  have hu {U : Joint κ d n} (h : Uᴴ*U = 1) : (Φ U)ᴴ*Φ U = 1 := by
    have k₁ : (Φ U)ᴴ = Φ Uᴴ := (map_star Φ U).symm
    rw [k₁,← map_mul,h,map_one]
  have hR := hW.toRowSystem
  have hρ (k : ℕ) : (ρ k)ᴴ*ρ k = 1 := hu (rowMatrix_unit (T:=W) (c k) x).2
  have hJ (k : ℕ) : (J k)ᴴ*J k = 1 := hu (Unitary.coe_star_mul_self (join W (c k-e) (c k) (c k+e)))
  have hφ (k : ℕ) (F : Mat κ) : Commute (A k) (auxHom Ω (Cfg d n) (f F)) := h.outside k _ (h₁ F)
  -- the change of one term by the row of the new register
  have hturn (l k : ℕ) (hl : l+(k+2)*e ≤ x) : turnBy (Φ (rowMatrix W l x)) (A k) = X k+Y k := by
    obtain ⟨p₁,p₂,p₃,p₄⟩ := layer_position (show (k+2)*e ≤ x by omega)
    have k₁ : rowMatrix W l x = rowMatrix W (c k) x*(join W (c k-e) (c k) (c k+e) : Joint κ d n)*rowMatrix W l (c k) :=
      hR.split_row (show l ≤ c k-e by simp only [c]; omega) (show c k-e+e ≤ c k by simp only [c]; omega) p₂
    have k₂ : Commute (A k) (Φ (rowMatrix W l (c k))) := separate_commute f (S:=between n l (c k)) (S':=between n (c k) y)
      (disjoint_left.mpr fun i hi hi' => by rw [mem_between] at hi hi'; omega) (hR.sites (show l ≤ c k by simp only [c]; omega))
      (h.inside k (by omega)).1 (hφ k)
    have k₃ : turnBy (Φ (rowMatrix W l (c k))) (A k) = A k := by
      rw [turnBy,← k₂.eq,Matrix.mul_assoc]
      have k₄ : Φ (rowMatrix W l (c k))*(Φ (rowMatrix W l (c k)))ᴴ = 1 := mul_eq_one_comm.mp (hu (rowMatrix_unit (T:=W) l (c k)).2)
      rw [k₄,Matrix.mul_one]
    rw [k₁,map_mul,map_mul,← turnBy_comp,k₃,← turnBy_comp]
    change turnBy (ρ k) (turnBy (J k) (A k)) = turnBy (ρ k) (A k)+turnBy (ρ k) (turnBy (J k) (A k)-A k)
    rw [← turnBy_add,add_sub_cancel]
  have hY (k : ℕ) (hk : (k+2)*e ≤ x) : ‖Y k‖ ≤ 2*ε*(b*(D^k/(k ! : ℝ))) := by
    obtain ⟨p₁,p₂,p₃,p₄⟩ := layer_position hk
    rw [turnBy_norm_eq (hρ k)]
    refine (turn_near (hJ k)).trans ?_
    have k₁ : ‖J k-1‖ ≤ ε := by
      have k₂ : J k-1 = Φ ((join W (c k-e) (c k) (c k+e) : Joint κ d n)-1) := by rw [map_sub,map_one]
      rw [k₂]
      exact (NonUnitalStarAlgHom.norm_apply_le Φ _).trans (hW.near (c k) p₁ (p₂.trans hxn))
    have k₃ := (h.inside k hk).2
    gcongr
  have hX (k : ℕ) (hk : (k+2)*e ≤ x) : ‖X k‖ ≤ b*(D^k/(k ! : ℝ)) := (turnBy_norm_eq (hρ k) _).le.trans (h.inside k hk).2
  have hsρ (k : ℕ) {a : ℕ} (ha : a ≤ c k) : OnSites (between n a y) (ρ k) :=
    ((hR.sites (Nat.sub_le x _)).extend f).mono (between_mono ha hxy)
  have hturn_sites {S : Finset (Fin n)} {U Z : Joint Ω d n} (hU : OnSites S U) (hZ : OnSites S Z) : OnSites S (turnBy U Z) :=
    (hU.mul hZ).mul hU.star
  have hsX (k : ℕ) (hk : (k+2)*e ≤ x) : OnSites (between n (c k) y) (X k) := hturn_sites (hsρ k le_rfl) (h.inside k hk).1
  have hsY (k : ℕ) (hk : (k+2)*e ≤ x) : OnSites (between n (c k-e) y) (Y k) := by
    obtain ⟨p₁,p₂,p₃,p₄⟩ := layer_position hk
    have k₁ : OnSites (between n (c k-e) y) (A k) := (h.inside k hk).1.mono (between_mono (Nat.sub_le _ _) le_rfl)
    have k₂ : OnSites (between n (c k-e) y) (J k) :=
      ((hR.join_sites (Nat.sub_le (c k) e)).extend f).mono (between_mono le_rfl (by simp only [c]; omega))
    exact hturn_sites (hsρ k (Nat.sub_le _ _)) ((hturn_sites k₂ k₁).sub k₁)
  have hcu (Z : Joint κ d n) {F : Mat Ω} (hF : F ∈ 𝔠') : Commute (Φ Z) (auxHom Ω (Cfg d n) F) := extendStar_commutes f Z F (h₃ F hF)
  have hst (Z : Joint κ d n) : (Φ Z)ᴴ = Φ Zᴴ := (map_star Φ Z).symm
  have hct (U : Joint κ d n) {Z : Joint Ω d n} {F : Mat Ω} (hF : F ∈ 𝔠') (hZ : Commute Z (auxHom Ω (Cfg d n) F)) :
      Commute (turnBy (Φ U) Z) (auxHom Ω (Cfg d n) F) := ((hcu U hF).mul_left hZ).mul_left (by rw [hst]; exact hcu _ hF)
  have hB₀ : B 0 = turnBy (Φ (rowMatrix W (x-e) x)) (A 0) := by
    change turnBy (Φ (rowMatrix W (x-(0+1)*e) x)) (A 0) = _
    rw [Nat.zero_add,Nat.one_mul]
  refine ⟨B,⟨fun k hk => ?_,fun k F hF => ?_⟩,hB₀,fun l K Z hK hr => ?_⟩
  · refine ⟨?_,joinTerms_norm hb hD hε (hX k hk) fun j hj => hY j (by subst hj; exact (Nat.mul_le_mul_right e (Nat.le_succ _)).trans hk)⟩
    cases k with
    | zero => exact hsX 0 hk
    | succ k =>
      have hk' : (k+2)*e ≤ x := (Nat.mul_le_mul_right e (Nat.le_succ _)).trans hk
      obtain ⟨p₅,p₆,p₇,p₈⟩ := layer_position hk'
      refine (hsX (k+1) hk).add ?_
      have := hsY k hk'
      rwa [show c k-e = c (k+1) from p₇] at this
  · have hF' (k : ℕ) := h.outside k F (h₂ hF)
    cases k with
    | zero => exact hct _ hF (hF' 0)
    | succ k => exact (hct _ hF (hF' (k+1))).add_left (hct _ hF ((hct _ hF (hF' k)).sub_left (hF' k)))
  · refine joinTerms_expands hb hD hε (hu (rowMatrix_unit (T:=W) l x).2) (fun k hk => hturn l k ?_) (hY K (by omega)) hr
    have : (k+2)*e ≤ (K+2)*e := Nat.mul_le_mul_right e (by omega)
    omega

theorem Layers.cons {V : Steps (Joint Ω d n)} {e : ℕ} {D ε : ℝ} {𝔠 𝔠' : Set (Mat Ω)} (h : Layers V e D 𝔠) (hD : 0 ≤ D) (f : Emb κ Ω)
    {W : Steps (Joint κ d n)} (hW : NearRow W e ε) (hε : 0 ≤ ε) (h₁ : ∀ F, f F ∈ 𝔠) (h₂ : 𝔠' ⊆ 𝔠) (h₃ : ∀ F ∈ 𝔠', ∀ X, Commute (f X) F) :
    Layers (fun l k => liftRow f W l k*V l k) e (D+2*ε) 𝔠' := by
  intro j hj
  obtain ⟨A,hA,hr⟩ := h j hj
  obtain ⟨B,hB,-,hs⟩ := hA.turn (Nat.le_succ j) hj.le zero_le_one hD f hW hε h₁ h₂ h₃
  let Φ := extendStar (Cfg d n) f
  let u : Joint Ω d n := Φ (W (j-e) j : Joint κ d n)
  have hR := hW.toRowSystem
  have hu₁ : uᴴ*u = 1 := by
    have k₁ : uᴴ = Φ (W (j-e) j : Joint κ d n)ᴴ := (map_star Φ _).symm
    have k₂ : (W (j-e) j : Joint κ d n)ᴴ*(W (j-e) j : Joint κ d n) = 1 := Unitary.coe_star_mul_self (W (j-e) j)
    rw [k₁,← map_mul,k₂,map_one]
  have hu₂ (Z : Joint Ω d n) : ‖u*Z‖ ≤ ‖Z‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_isometry hu₁))
  refine ⟨fun k => u*B k,⟨fun k hk => ⟨OnSites.mul ?_ (hB.inside k hk).1,(hu₂ _).trans (hB.inside k hk).2⟩,
    fun k F hF => (extendStar_commutes f _ F (h₃ F hF)).mul_left (hB.outside k F hF)⟩,fun l K hK => ?_⟩
  · refine ((hR.step_sites (Nat.sub_le j e)).extend f).mono (between_mono (Nat.sub_le_sub_left ?_ j) le_rfl)
    exact Nat.le_mul_of_pos_left e (Nat.succ_pos _)
  · obtain ⟨p₁,p₂,p₃,p₄⟩ := layer_position (show (K+2)*e ≤ j by omega)
    have hl : l ≤ j := by omega
    have hle : l+e ≤ j := by
      have : e ≤ (K+2)*e := Nat.le_mul_of_pos_left e (Nat.succ_pos _)
      omega
    have k₁ : (quotient (fun l k => liftRow f W l k*V l k) l j : Joint Ω d n) = u*turnBy (Φ (rowMatrix W l j)) (quotient V l j : Joint Ω d n) := by
      have k₂ : Window.row W l (j+1) = W (j-e) j*Window.row W l j := by
        rw [Window.row_step W hl,hR.memory (show l ≤ j-e by omega) (show j-e+e ≤ j by omega)]
      have k₃ : quotient (fun l k => liftRow f W l k*V l k) l j =
          liftRow f W l (j+1)*quotient V l j*(liftRow f W l j)⁻¹ := by
        simp only [Window.quotient]
        group
      have k₄ : (liftRow f W l (j+1) : Joint Ω d n) = u*Φ (rowMatrix W l j) := by
        rw [liftRow_eq,rowMatrix,k₂,Submonoid.coe_mul,map_mul]
        rfl
      rw [k₃,Submonoid.coe_mul,Submonoid.coe_mul,k₄]
      change u*Φ (rowMatrix W l j)*(quotient V l j : Joint Ω d n)*(Φ (rowMatrix W l j))ᴴ = _
      simp only [turnBy,Matrix.mul_assoc]
    rw [Expands,k₁,← Matrix.mul_sum,← Matrix.mul_sub]
    exact (hu₂ _).trans (hs l K _ hK (hr l K hK))

/-- The products of the rows of a list of registers on the intervals of a chain. -/
structure ListRow (V : Steps (Joint Ω d n)) (e : ℕ) (D : ℝ) (𝔠 : Set (Mat Ω)) : Prop where
  empty : ∀ l, V l l = 1
  support : ∀ l k, l ≤ k → OnSites (between n l k) (V l k : Joint Ω d n)
  outside : ∀ l k, ∀ F ∈ 𝔠, Commute (V l k : Joint Ω d n) (auxHom Ω (Cfg d n) F)
  layers : Layers V e D 𝔠

namespace ListRow

omit [NeZero d] in
theorem nil (e : ℕ) (𝔠 : Set (Mat Ω)) : ListRow (d:=d) (n:=n) (fun _ _ => 1) e 0 𝔠 where
  empty _ := rfl
  support _ _ _ := OnSites.one
  outside _ _ _ _ := Commute.one_left _
  layers := Layers.nil e 𝔠

theorem cons {V : Steps (Joint Ω d n)} {e : ℕ} {D ε : ℝ} {𝔠 𝔠' : Set (Mat Ω)} (h : ListRow V e D 𝔠) (hD : 0 ≤ D) (f : Emb κ Ω)
    {W : Steps (Joint κ d n)} (hW : NearRow W e ε) (hε : 0 ≤ ε) (h₁ : ∀ F, f F ∈ 𝔠) (h₂ : 𝔠' ⊆ 𝔠) (h₃ : ∀ F ∈ 𝔠', ∀ X, Commute (f X) F) :
    ListRow (fun l k => liftRow f W l k*V l k) e (D+2*ε) 𝔠' where
  empty l := by
    have k₁ : liftRow f W l l = 1 := Subtype.ext (by
      rw [liftRow_eq,rowMatrix,Window.row,Window.product_empty _ le_rfl,Submonoid.coe_one,map_one]
      rfl)
    rw [k₁,h.empty,one_mul]
  support l k hl := ((hW.toRowSystem.sites hl).extend f).mul (h.support l k hl)
  outside l k F hF := (extendStar_commutes f _ F (h₃ F hF)).mul_left (h.outside l k F (h₂ hF))
  layers := h.layers.cons hD f hW hε h₁ h₂ h₃

variable {V : Steps (Joint Ω d n)} {e : ℕ} {D : ℝ} {𝔠 : Set (Mat Ω)} (h : ListRow V e D 𝔠)
include h

omit [NeZero d] in
theorem quotient_sites {l j : ℕ} (hl : l ≤ j) : OnSites (between n l (j+1)) (quotient V l j : Joint Ω d n) :=
  (h.support l (j+1) (by omega)).mul ((h.support l j hl).mono (between_mono le_rfl (Nat.le_succ j))).star

omit [NeZero d] in
/-- Steps with a bounded memory define rows with a bounded memory. -/
theorem system (w : ℕ) : RowSystem (Window.truncate V w) w where
  memory := Window.local_truncate V w
  support l k hl := by
    induction k,hl using Nat.le_induction with
    | base =>
      rw [Window.row,Window.product_empty _ le_rfl]
      exact OnSites.one
    | succ k hl ih =>
      rw [Window.row_step _ hl]
      refine OnSites.mul ?_ (ih.mono (between_mono le_rfl (Nat.le_succ k)))
      exact (h.quotient_sites (max_le hl (Nat.sub_le _ _))).mono (between_mono (le_max_left _ _) le_rfl)

omit [NeZero d] in
/-- The rows with a bounded memory are close to the products of the rows. -/
theorem close (hD : 0 ≤ D) (K : ℕ) {l k : ℕ} (hl : l ≤ k) (hk : k ≤ n) :
    ‖rowMatrix (Window.truncate V ((K+2)*e)) l k-(V l k : Joint Ω d n)‖ ≤ (k-l : ℕ)*(2*(D^(K+1)/((K+1)! : ℝ))) := by
  let w := (K+2)*e
  let η := D^(K+1)/((K+1)! : ℝ)
  have hη : 0 ≤ η := by positivity
  have hstep {j : ℕ} (hj : j < n) (hl : l ≤ j) : ‖(Window.truncate V w l j : Joint Ω d n)-(quotient V l j : Joint Ω d n)‖ ≤ 2*η := by
    rcases le_total (l+w) j with hw | hw
    · obtain ⟨A,-,hA⟩ := h.layers j hj
      have k₁ := hA (j-w) K (by omega)
      have k₂ := hA l K hw
      rw [Expands,one_mul] at k₁ k₂
      have k₃ : max l (j-w) = j-w := max_eq_right (by omega)
      rw [Window.truncate,k₃]
      have k₄ := norm_sub_le_norm_sub_add_norm_sub (quotient V (j-w) j : Joint Ω d n) (∑ k ∈ range (K+1), A k) (quotient V l j : Joint Ω d n)
      rw [norm_sub_rev (∑ k ∈ range (K+1), A k)] at k₄
      linarith
    · have k₃ : max l (j-w) = l := max_eq_left (by omega)
      rw [Window.truncate,k₃,sub_self,norm_zero]
      linarith
  induction k,hl using Nat.le_induction with
  | base =>
    rw [rowMatrix,Window.row,Window.product_empty _ le_rfl,h.empty,sub_self,norm_zero]
    positivity
  | succ k hl ih =>
    let T := Window.truncate V w
    have k₁ : rowMatrix T l (k+1) = (T l k : Joint Ω d n)*rowMatrix T l k := congrArg Subtype.val (Window.row_step T hl)
    have k₂ : (V l (k+1) : Joint Ω d n) = (quotient V l k : Joint Ω d n)*(V l k : Joint Ω d n) := by
      rw [← Submonoid.coe_mul,Window.quotient,inv_mul_cancel_right]
    have k₃ : rowMatrix T l (k+1)-(V l (k+1) : Joint Ω d n) =
        ((T l k : Joint Ω d n)-(quotient V l k : Joint Ω d n))*rowMatrix T l k+(quotient V l k : Joint Ω d n)*(rowMatrix T l k-(V l k : Joint Ω d n)) := by
      rw [k₁,k₂]
      noncomm_ring
    have k₄ : ‖rowMatrix T l k‖ ≤ 1 := norm_isometry (rowMatrix_unit (T:=T) l k).2
    have k₅ : ‖(quotient V l k : Joint Ω d n)‖ ≤ 1 := norm_isometry (Unitary.coe_star_mul_self (quotient V l k))
    have k₆ := ih (by omega)
    rw [k₃]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hstep (by omega) hl) k₄ (norm_nonneg _) (by linarith)))
      ((norm_mul_le _ _).trans (mul_le_mul k₅ k₆ (norm_nonneg _) zero_le_one))).trans_eq ?_)
    rw [show k+1-l = k-l+1 by omega]
    push_cast
    ring

end ListRow
end Kpz.ThermalCorrected
