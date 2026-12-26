import Kpz.YangianCorrected.Rotor
import Kpz.YangianCorrected.RotorRing
import Kpz.YangianCorrected.PairControl
import Kpz.ThermalCurrent.VertexLaurentSlots

/-!
# Products of rotations

The product of two rotations with commuting entries is a rotation again, and
the two small numbers are added. In this way a list of registers is treated
as a single one.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Pencil
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor
variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
variable {K δ δ' : ℝ}

theorem flatten_map (φ : Emb α γ) (X : Block (Mat α)) :
    flatten (X.map φ) = extendStar (Fin 2) φ (flatten X) := rfl

theorem lift_norm (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Emb α γ) (Y : Mat (α × κ)) :
    ‖extendStar κ φ Y‖ ≤ ‖Y‖ := NonUnitalStarAlgHom.norm_apply_le (extendStar κ φ) Y

theorem value_image {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    (c : ℕ → Block A) (k : ℕ) (w : ℂ) :
    value (fun n => (c n).map φ) k w = (value c k w).map φ := by
  change _ = φ.mapMatrix (∑ n ∈ range (k+1), w^n • c n)
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ext i j
  exact (map_smul φ _ _).symm

/-- The same rotation in a larger algebra. -/
def lift (G : Rotor α K δ) (φ : Emb α γ) : Rotor γ K δ where
  degree := G.degree
  coefficient n := (G.coefficient n).map φ
  scale := G.scale
  decay n := by
    rw [flatten_map]
    exact (lift_norm (Fin 2) φ _).trans (G.decay n)
  unit := by
    rw [flatten_map,← star_eq_conjTranspose,← map_star,← map_mul,star_eq_conjTranspose,G.unit,map_one]
  exchange v w i j k l := by
    have h := congrArg φ (G.exchange v w i j k l)
    have e (u) : value (fun n => (G.coefficient n).map φ) G.degree u =
      (value G.coefficient G.degree u).map φ := value_image φ.toAlgHom _ _ _
    rw [e,e]
    simp only [Matrix.map_apply]
    simpa only [Ring.lie_def,map_smul,map_sub,map_mul] using h
  crossing w := by
    have h := congrArg (fun X : Block (Mat α) => X.map φ) (G.crossing w)
    have e (u) : value (fun n => (G.coefficient n).map φ) G.degree u =
      (value G.coefficient G.degree u).map φ := value_image φ.toAlgHom _ _ _
    rw [e,e]
    refine (Probe.map_sharp_mul φ.toAlgHom _ _).symm.trans (h.trans ?_)
    change φ.toAlgHom.mapMatrix (G.scale w • 1) = _
    rw [map_smul,map_one]
  scale_near := G.scale_near
  commutator := by
    rw [flatten_map]
    have h : ⁅thA (r:=2) 0 (extendStar (Fin 2) φ (flatten (G.coefficient 0))),
        thA (r:=2) 1 (extendStar (Fin 2) φ (flatten (G.coefficient 0)))⁆ =
        extendStar (Cfg 2 2) φ ⁅thA (r:=2) 0 (flatten (G.coefficient 0)),
          thA (r:=2) 1 (flatten (G.coefficient 0))⁆ := by
      rw [Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul]
      have e (i : Fin 2) : extendStar (Cfg 2 2) φ (thA (r:=2) i (flatten (G.coefficient 0))) =
          thA (r:=2) i (extendStar (Fin 2) φ (flatten (G.coefficient 0))) :=
        Profile.Cut.extend_thA φ.toAlgHom _ _
      rw [e,e]
    rw [h]
    exact (lift_norm (Cfg 2 2) φ _).trans G.commutator

theorem lift_at (G : Rotor α K δ) (φ : Emb α γ) (w : ℂ) : (G.lift φ).at' w = (G.at' w).map φ :=
  value_image φ.toAlgHom _ _ _

/-- The entries of two rotations commute. -/
def Apart (G : Rotor α K δ) (H : Rotor α K δ') : Prop :=
  ∀ m n i j k l, Commute (G.coefficient m i j) (H.coefficient n k l)

/-- The coefficients of the product of two polynomials. -/
def multiply {A : Type*} [Ring A] (a b : ℕ → A) (k l n : ℕ) : A :=
  ∑ p ∈ (range (k+1) ×ˢ range (l+1)).filter (fun p => p.1+p.2 = n), a p.1*b p.2

theorem value_multiply {A : Type*} [Ring A] [Algebra ℂ A] (a b : ℕ → A) (k l : ℕ) (w : ℂ) :
    value (multiply a b k l) (k+l) w = value a k w*value b l w := by
  rw [value,value,value,Finset.sum_mul_sum,← Finset.sum_product']
  simp only [multiply,Finset.smul_sum]
  have hm : ∀ p ∈ range (k+1) ×ˢ range (l+1), p.1+p.2 ∈ range (k+l+1) := by
    intro p hp
    simp only [mem_product,mem_range] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2,pow_add,smul_mul_smul_comm]

theorem multiply_zero {A : Type*} [Ring A] (a b : ℕ → A) (k l : ℕ) :
    multiply a b k l 0 = a 0*b 0 := by
  have h : (range (k+1) ×ˢ range (l+1)).filter (fun p => p.1+p.2 = 0) = {(0,0)} := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_product,mem_range,mem_singleton,Prod.mk.injEq]
    omega
  rw [multiply,h,sum_singleton]

theorem binomial_factorial (δ δ' : ℝ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (δ^p.1/p.1.factorial)*(δ'^p.2/p.2.factorial) = (δ+δ')^n/n.factorial := by
  rw [Commute.add_pow' (Commute.all δ δ'),Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := mem_antidiagonal.mp hp
  have hc := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [← Nat.choose_symm_add,h] at hc
  have hc' : ((n.choose p.1:ℕ):ℝ)*p.1.factorial*p.2.factorial = n.factorial := by exact_mod_cast hc
  rw [nsmul_eq_mul,← hc']
  have h₁ : ((n.choose p.1:ℕ):ℝ) ≠ 0 := by
    have := Nat.choose_pos (show p.1 ≤ n by omega)
    positivity
  field_simp

theorem multiply_bound (a b : ℕ → Block (Mat α)) (k l n : ℕ) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (ha : ∀ n, ‖flatten (a n)‖ ≤ δ^n/n.factorial) (hb : ∀ n, ‖flatten (b n)‖ ≤ δ'^n/n.factorial) :
    ‖flatten (multiply a b k l n)‖ ≤ (δ+δ')^n/n.factorial := by
  rw [multiply,map_sum,← binomial_factorial]
  refine (norm_sum_le _ _).trans ?_
  have hs : (range (k+1) ×ˢ range (l+1)).filter (fun p => p.1+p.2 = n) ⊆ antidiagonal n := by
    intro p hp
    exact mem_antidiagonal.mpr (mem_filter.mp hp).2
  refine (Finset.sum_le_sum fun p _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by positivity)
  rw [map_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul (ha _) (hb _) (norm_nonneg _) (by positivity))

theorem value_commute {G : Rotor α K δ} {H : Rotor α K δ'} (h : G.Apart H) (v w : ℂ)
    (i j k l : Fin 2) : Commute (G.at' v i j) (H.at' w k l) := by
  have e (c : ℕ → Block (Mat α)) (m : ℕ) (u : ℂ) (a b : Fin 2) :
      value c m u a b = ∑ n ∈ range (m+1), u^n • c n a b := by
    rw [value,Matrix.sum_apply]
    rfl
  rw [at',at',e,e]
  refine Commute.sum_left _ _ _ fun m _ => Commute.sum_right _ _ _ fun n _ => ?_
  exact ((h m n i j k l).smul_left _).smul_right _

/-- The exchange relation of the product. -/
theorem exchange_product {A : Type*} [Ring A] [Algebra ℂ A] {a a' b b' : Block A} {z : ℂ}
    (ha : ∀ i j k l, z • ⁅a i j,a' k l⁆ = Complex.I • (a' k j*a i l-a k j*a' i l))
    (hb : ∀ i j k l, z • ⁅b i j,b' k l⁆ = Complex.I • (b' k j*b i l-b k j*b' i l))
    (h₁ : ∀ i j k l, Commute (a i j) (b' k l)) (h₂ : ∀ i j k l, Commute (a' i j) (b k l))
    (i j k l : Fin 2) : z • ⁅(a*b) i j,(a'*b') k l⁆ =
      Complex.I • ((a'*b') k j*(a*b) i l-(a*b) k j*(a'*b') i l) := by
  have e (m n : Fin 2) : z • ⁅a i m*b m j,a' k n*b' n l⁆ =
      Complex.I • ((a' k m*a i n-a k m*a' i n)*(b m j*b' n l)) +
        Complex.I • ((a' k n*a i m)*(b' n j*b m l-b n j*b' m l)) := by
    have h : ⁅a i m*b m j,a' k n*b' n l⁆ =
        ⁅a i m,a' k n⁆*(b m j*b' n l)+(a' k n*a i m)*⁅b m j,b' n l⁆ := by
      simp only [Ring.lie_def,sub_mul,mul_sub]
      have e₁ : a i m*b m j*(a' k n*b' n l) = a i m*a' k n*(b m j*b' n l) := by
        rw [mul_assoc,← mul_assoc (b m j),← (h₂ k n m j).eq]
        noncomm_ring
      have e₂ : a' k n*b' n l*(a i m*b m j) = a' k n*a i m*(b' n l*b m j) := by
        rw [mul_assoc,← mul_assoc (b' n l),← (h₁ i m n l).eq]
        noncomm_ring
      rw [e₁,e₂]
      abel
    rw [h,smul_add,← smul_mul_assoc,ha,← mul_smul_comm,hb,smul_mul_assoc,mul_smul_comm]
  have hs : z • ⁅(a*b) i j,(a'*b') k l⁆ = ∑ m, ∑ n, z • ⁅a i m*b m j,a' k n*b' n l⁆ := by
    rw [Matrix.mul_apply,Matrix.mul_apply,sum_lie,Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [lie_sum,Finset.smul_sum]
  have hr : (a'*b') k j*(a*b) i l-(a*b) k j*(a'*b') i l =
      ∑ m, ∑ n, ((a' k n*a i m)*(b' n j*b m l)-(a k n*a' i m)*(b n j*b' m l)) := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,mul_add,add_mul]
    have f₁ (n m : Fin 2) : a' k n*b' n j*(a i m*b m l) = a' k n*a i m*(b' n j*b m l) := by
      rw [mul_assoc,← mul_assoc (b' n j),← (h₁ i m n j).eq]
      noncomm_ring
    have f₂ (n m : Fin 2) : a k n*b n j*(a' i m*b' m l) = a k n*a' i m*(b n j*b' m l) := by
      rw [mul_assoc,← mul_assoc (b n j),← (h₂ i m n j).eq]
      noncomm_ring
    simp only [f₁,f₂]
    abel
  rw [hs,hr]
  simp only [e,Fin.sum_univ_two,← smul_add,mul_sub,sub_mul]
  congr 1
  abel

theorem place_commute [Nonempty α] {X Y : Block (Mat α)} (h : ∀ i j k l, Commute (X i j) (Y k l))
    {p q : Fin 2} (hpq : p ≠ q) :
    Commute (thA (r:=2) p (flatten X)) (thA (r:=2) q (flatten Y)) :=
  Kpz.Profile.Scatter.thA_commuting h hpq

theorem place_norm (i : Fin 2) (Y : PairM α (Fin 2)) : ‖thA (r:=2) i Y‖ ≤ ‖Y‖ :=
  Symmetric.Pair.norm_embedding (thA (r:=2) i) (fun X => (thA_conjTranspose i X).symm) Y

theorem commutator_product {A : Type*} [Ring A] {a b a' b' : A} (h₁ : Commute a' b)
    (h₂ : Commute a b') : ⁅a*b,a'*b'⁆ = ⁅a,a'⁆*(b*b')+a'*a*⁅b,b'⁆ := by
  have e₁ : a*b*(a'*b') = a*a'*(b*b') := by
    rw [mul_assoc,← mul_assoc b,← h₁.eq]
    noncomm_ring
  have e₂ : a'*b'*(a*b) = a'*a*(b'*b) := by
    rw [mul_assoc,← mul_assoc b',← h₂.eq]
    noncomm_ring
  simp only [Ring.lie_def,e₁,e₂]
  noncomm_ring

/-- The product of two rotations with commuting entries. -/
def mul [Nonempty α] (G : Rotor α K δ) (H : Rotor α K δ') (h : G.Apart H) (hδ : 0 ≤ δ)
    (hδ' : 0 ≤ δ') : Rotor α K (δ+δ') where
  degree := G.degree+H.degree
  coefficient := multiply G.coefficient H.coefficient G.degree H.degree
  scale w := G.scale w*H.scale w
  decay n := multiply_bound _ _ _ _ _ hδ hδ' G.decay H.decay
  unit := by
    rw [multiply_zero,map_mul,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ᴴ (flatten _) (flatten _),
      G.unit,Matrix.one_mul,H.unit]
  exchange v w i j k l := by
    rw [value_multiply,value_multiply]
    exact exchange_product (G.exchange v w) (H.exchange v w)
      (fun i j k l => value_commute h v w i j k l) (fun i j k l => value_commute h w v i j k l) i j k l
  crossing w := by
    rw [value_multiply,value_multiply]
    have hc : ∀ a b c d, value G.coefficient G.degree (w-Complex.I) a b*
        value H.coefficient H.degree (w-Complex.I) c d = _ := fun a b c d =>
      (value_commute h (w-Complex.I) (w-Complex.I) a b c d).eq
    rw [sharp_product hc,mul_assoc,← mul_assoc (sharp _) (value _ _ _) (value _ _ _),
      G.crossing,smul_mul_assoc,one_mul,mul_smul_comm,H.crossing,smul_smul]
  scale_near w := by
    have h₁ := G.scale_near w
    have h₂ := H.scale_near w
    have e : G.scale w*H.scale w-1 = (G.scale w-1)*(H.scale w-1)+(G.scale w-1)+(H.scale w-1) := by ring
    rw [e]
    have hx := norm_add₃_le (a:=(G.scale w-1)*(H.scale w-1)) (b:=G.scale w-1) (c:=H.scale w-1)
    rw [norm_mul] at hx
    have e' : Real.exp (K*(δ+δ')*(1+‖w‖)) = Real.exp (K*δ*(1+‖w‖))*Real.exp (K*δ'*(1+‖w‖)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e']
    nlinarith [mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)]
  commutator := by
    rw [multiply_zero,map_mul,map_mul,map_mul,commutator_product
      (place_commute (fun i j k l => h 0 0 i j k l) one_ne_zero)
      (place_commute (fun i j k l => h 0 0 i j k l) zero_ne_one)]
    have hg (i : Fin 2) : ‖thA (r:=2) i (flatten (G.coefficient 0))‖ ≤ 1 :=
      (place_norm i _).trans ((G.decay 0).trans (by simp))
    have hh (i : Fin 2) : ‖thA (r:=2) i (flatten (H.coefficient 0))‖ ≤ 1 :=
      (place_norm i _).trans ((H.decay 0).trans (by simp))
    have hp {A B : PairM α (Cfg 2 2)} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg A,norm_nonneg B])
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hp (hh 0) (hh 1))).trans G.commutator
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hp (hg 1) (hg 0))).trans H.commutator

end Rotor
end Kpz.Yangian.Corrected
