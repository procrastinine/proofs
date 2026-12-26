import Kpz.ThermalCorrected.ChainPattern
import Kpz.ThermalCorrected.OpenCharge

/-!
# Finite tests and boundary terms for a translation-invariant correction

Both assumptions on a translation-invariant correction are conditions on
short chains or on one interval at a time. They are transferred here to
every interval of every chain.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b j k l e o r m x y z : ℕ} [NeZero d] {S : Cartesian (One d)}
  {η : Bond d} {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Pattern
variable (P : Pattern S γ)

/-- The finite test on all sufficiently short chains. -/
def Passes (r : ℕ) : Prop :=
  ∀ k ≤ 3*(r-1)+1, ∀ u ⊆ P.inside k, u.card ≤ 3 →
    (∀ x, 0 < x → x < k → ∃ i ∈ u, i.2 < x ∧ x < i.2 + P.width i.1) →
    ∀ c : γ × ℕ → ℝ, (∀ i ∈ u, Sample (c i)) → (P.family k).test 0 k u c

omit [Fintype γ] [DecidableEq γ] in
lemma test_shift (h : o+k ≤ n) (hx : x ≤ y) (hy : y ≤ k) (u : Finset (γ × ℕ))
    (hu : ∀ i ∈ u, i.2 + P.width i.1 ≤ k) (c : γ × ℕ → ℝ)
    (ht : (P.family k).test x y u fun i => c (move o i)) :
    (P.family n).test (o+x) (o+y) (u.map (move o)) c := by
  let f := (Experiment.padStar (d:=d) h 0).toAlgHom
  have hz : (fun a => f ((P.family k).Z x y u (fun i => c (move o i)) a)) =
      (P.family n).Z (o+x) (o+y) (u.map (move o)) c := funext fun a => P.charge_shift h hy u hu c a
  have hq : (fun a => f (Q (P.family k).S x y a)) = Q (P.family n).S (o+x) (o+y) := by
    funext a
    change padL d 0 n o k (Q (spinAt S k) x y a) = Q (spinAt S n) (o+x) (o+y) a
    rw [sum_spin,sum_spin,spinOn_shift h hy hx]
  have hb (q : Cartesian (Obs d k)) (i : Axis) : f (basis q i) = basis (fun a => f (q a)) i := by
    cases i <;> simp [basis]
  have hl (q : Cartesian (Obs d k)) (i : Axis) : f (level q i) = level (fun a => f (q a)) i := by
    rw [level,level,Pi.smul_apply,Pi.smul_apply,map_smul,hb]
  have he := congrArg f ht
  simp only [Ring.lie_def,map_mul,map_sub,hl,hb,hz,hq] at he
  exact he

omit [Fintype γ] [DecidableEq γ] in
/-- The test is empty on an interval without sites. -/
lemma test_nothing {u : Finset (γ × ℕ)} {c : γ × ℕ → ℝ} (hu : ∀ i ∈ u, m ≤ i.2 ∧ i.2+P.width i.1 ≤ k)
    (hf : ∀ i ∈ u, i.2+P.width i.1 ≤ n) (h : ∀ x ∈ Finset.Ico m k, n ≤ x) :
    (P.family n).test m k u c := by
  have h₀ (x) (hx : x ∈ Finset.Ico m k) : (P.family n).S x = 0 :=
    funext fun a => dite_eq_right (by have := h x hx; omega)
  have hu₀ : u = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
    have h₁ := hu i hi
    have h₂ := hf i hi
    have h₃ := P.positive i.1
    have := h i.2 (Finset.mem_Ico.mpr (by omega))
    omega
  have hz : (P.family n).Z m k u c = 0 := by
    rw [hu₀,Family.Z,Finset.sum_empty,add_zero,pairs]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
    rw [h₀ x hx]
    funext a
    fin_cases a <;> simp [cross]
  have hl (i : Axis) : level ((P.family n).Z m k u c) i = 0 := by
    rw [hz]; cases i <;> simp [level,basis]
  have hq (i : Axis) : basis (Q (P.family n).S m k) i = 0 := by
    rw [Q,Finset.sum_eq_zero h₀]; cases i <;> simp [basis]
  change ⁅⁅_,_⁆,_⁆ = _
  simp only [hl,hq,lie_zero,mul_zero]

omit [Fintype γ] [DecidableEq γ] in
lemma family_star (n : ℕ) : (P.family n).Hermitian where
  spin x a := by
    change (spinAt S n x a)ᴴ = spinAt S n x a
    unfold spinAt
    split
    · rw [conjTranspose_loc,P.real]
    · exact conjTranspose_zero
  term i a := by
    change (P.place n i a)ᴴ = P.place n i a
    by_cases hi : i.2+P.width i.1 ≤ n
    · rw [P.place_fits i hi]
      have hs := (map_star (Experiment.padStar (d:=d) hi 0) (P.term i.1 a)).symm
      change star _ = padL d 0 n i.2 (P.width i.1) (P.term i.1 a)ᴴ at hs
      rw [P.hermitian] at hs
      exact hs
    · rw [show P.place n i a = 0 from ite_eq_right hi,conjTranspose_zero]

variable {P} in
theorem Passes.tested (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) (n : ℕ) :
    (P.family n).Tested (P.inside n) r where
  width i _ := by
    change i.2+P.width i.1-i.2 ≤ r
    rw [Nat.add_sub_cancel_left]
    exact hw _
  hermitian := P.family_star n
  samples m n' hm hs u hu hin hc hcross c hsample := by
    by_cases ha : ∀ x ∈ Finset.Ico m n', n ≤ x
    · exact P.test_nothing hin (fun i hi => P.mem_inside.mp (hu hi)) ha
    push Not at ha
    obtain ⟨x,hx,hxn⟩ := ha
    have hx' := Finset.mem_Ico.mp hx
    have hn : n' ≤ n := by
      by_contra hn
      obtain ⟨i,hi,h₁,h₂⟩ := hcross n (by omega) (by omega)
      have := P.mem_inside.mp (hu hi)
      change n < i.2+P.width i.1 at h₂
      omega
    let v := u.image fun i => (i.1,i.2-m)
    have hv : u = v.map (move m) := by
      ext i
      simp only [v,Finset.mem_map,Finset.mem_image]
      constructor
      · intro hi
        have hh := (hin i hi).1
        change m ≤ i.2 at hh
        exact ⟨_,⟨i,hi,rfl⟩,Prod.ext rfl (by change m+(i.2-m) = i.2; omega)⟩
      · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
        have hh := (hin i hi).1
        change m ≤ i.2 at hh
        rwa [show move m (i.1,i.2-m) = i from Prod.ext rfl (by change m+(i.2-m) = i.2; omega)]
    have hvi : ∀ i ∈ v, move m i ∈ u := fun i hi => by rw [hv]; exact Finset.mem_map_of_mem _ hi
    have hfit : ∀ i ∈ v, i.2+P.width i.1 ≤ n'-m := fun i hi => by
      have hh := (hin _ (hvi i hi)).2
      change m+i.2+P.width i.1 ≤ n' at hh
      omega
    have ht := h (n'-m) hs v (fun i hi => P.mem_inside.mpr (hfit i hi))
      (Finset.card_image_le.trans hc) (fun k h₁ h₂ => by
        obtain ⟨i,hi,h₃,h₄⟩ := hcross (m+k) (by omega) (by omega)
        change i.2 < m+k at h₃
        change m+k < i.2+P.width i.1 at h₄
        have hh := (hin i hi).1
        change m ≤ i.2 at hh
        exact ⟨_,Finset.mem_image_of_mem _ hi,by dsimp only; omega,by dsimp only; omega⟩)
      (fun i => c (move m i)) (fun i hi => hsample _ (hvi i hi))
    have hr := P.test_shift (n:=n) (o:=m) (by omega) (Nat.zero_le (n'-m)) le_rfl v hfit c ht
    rwa [← hv,Nat.add_zero,Nat.add_sub_cancel' hm] at hr

lemma realSpins (n : ℕ) : RealSpins S (P.family (n+1)) (P.inside (n+1)) where
  site _ _ := rfl
  local_term i hi x hx a := by
    change (siteMU x).Comm (P.place (n+1) i a)
    rw [P.place_fits i (P.mem_inside.mp hi)]
    exact pad_site_outside x hx _

/-- A bound for the spins and the corrections in one window. -/
def size (L : ℕ) : ℝ := (∑ a, ‖S a‖) + (L+1) * ∑ c, ‖P.term c‖

omit [DecidableEq γ] in
lemma size_nonneg (L : ℕ) : 0 ≤ P.size L := by unfold size; positivity

theorem windows (n L : ℕ) : (P.family n).Windows (P.inside n) L (P.size L) := by
  intro l k hl hL
  refine ⟨P.size_nonneg L,hL,fun x _ i => ?_,?_⟩
  · have h : ‖spinAt S n x i‖ ≤ ‖S i‖ := by
      unfold spinAt
      split
      · exact Experiment.norm_loc_op_le _ _
      · rw [norm_zero]; exact norm_nonneg _
    refine h.trans ((Finset.single_le_sum (f:=fun a => ‖S a‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (by positivity)))
  · have hz (i : γ × ℕ) : ‖P.place n i‖ ≤ ‖P.term i.1‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
      unfold place
      split
      · rename_i h
        exact (Experiment.norm_padL_le h 0 _).trans (norm_le_pi_norm (P.term i.1) a)
      · rw [norm_zero]; exact norm_nonneg _
    have hs : (P.family n).active (P.inside n) l k ⊆ Finset.univ ×ˢ Finset.Ico l k := fun i hi => by
      have hh := (Finset.mem_filter.mp hi).2
      change l ≤ i.2 ∧ i.2+P.width i.1 ≤ k at hh
      have := P.positive i.1
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Ico.mpr (by omega)⟩
    refine (Finset.sum_le_sum fun i _ => hz i).trans ((Finset.sum_le_sum_of_subset_of_nonneg hs
      fun _ _ _ => norm_nonneg _).trans ?_)
    have hc (c : γ) : ∑ _x ∈ Finset.Ico l k, ‖P.term c‖ = ((k-l:ℕ):ℝ) * ‖P.term c‖ := by
      rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
    rw [Finset.sum_product,size,Finset.sum_congr rfl fun c _ => hc c,← Finset.mul_sum]
    have h₁ : ((k-l:ℕ):ℝ) ≤ L+1 := by exact_mod_cast hL.trans (Nat.le_succ L)
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_le_mul_of_nonneg_right h₁ (Finset.sum_nonneg fun _ _ => norm_nonneg _))

section Tagged

omit [Fintype γ] [DecidableEq γ] in
/-- Every site also carries its own spin as a correction. -/
def tagged (κ : ℝ) : Pattern S (Option γ) where
  width c := c.elim 1 P.width
  positive c := by
    cases c with
    | none => exact Nat.one_pos
    | some c => exact P.positive c
  term c := match c with
    | none => fun a => (κ:ℂ) • loc (0 : Fin 1) (S a)
    | some c => P.term c
  hermitian c i := by
    cases c with
    | none =>
      change ((κ:ℂ) • loc (0 : Fin 1) (S i))ᴴ = _
      rw [conjTranspose_smul,conjTranspose_loc,P.real]
      exact congrArg (· • loc (0 : Fin 1) (S i)) (Complex.conj_ofReal κ)
    | some c => exact P.hermitian c i
  vector c := by
    cases c with
    | none =>
      have h := site_vector (n:=1) P.spin 0
      have he : spinOn S 1 0 (0+1) = fun a => loc (0 : Fin 1) (S a) := by
        rw [spin_one]
        exact funext fun a => dite_eq_left Nat.one_pos
      rw [he] at h
      have hq : (fun i => sumSpin (S i) 1) = fun a => loc (0 : Fin 1) (S a) :=
        funext fun a => Fin.sum_univ_one _
      change Cartesian.Vector (fun i => sumSpin (S i) 1) fun a => (κ:ℂ) • loc (0 : Fin 1) (S a)
      rw [hq]
      have k (X Y : Obs d 1) : ⁅X,(κ:ℂ) • Y⁆ = (κ:ℂ) • ⁅X,Y⁆ := by
        simp only [Ring.lie_def,mul_smul_comm,smul_mul_assoc,smul_sub]
      constructor <;> simp only [k,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz,smul_zero,
        smul_neg,smul_comm (κ:ℂ) Complex.I]
    | some c => exact P.vector c
  real := P.real
  spin := P.spin

lemma tagged_corrected (κ : ℝ) (l k : ℕ) (hk : k ≤ n) (a : Fin 3) :
    ((P.tagged κ).family n).corrected ((P.tagged κ).inside n) l k a =
      (P.family n).corrected (P.inside n) l k a + (κ:ℂ) • spinOn S n l k a := by
  have h {δ : Type} [Fintype δ] [DecidableEq δ] (R : Pattern S δ) :
      (R.family n).corrected (R.inside n) l k a = pairs (spinAt S n) l k a +
        ∑ c, ∑ x ∈ Finset.range (n+1), if l ≤ x ∧ x+R.width c ≤ k then R.place n (c,x) a else 0 := by
    rw [Family.corrected,Family.Z,Pi.add_apply,Finset.sum_apply,Family.active,Finset.sum_filter,
      inside,Finset.sum_filter,Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    change (if x+R.width c ≤ n then if l ≤ x ∧ x+R.width c ≤ k then
      ((1:ℝ) • R.place n (c,x) a) else 0 else 0) = _
    rw [one_smul]
    by_cases hh : l ≤ x ∧ x+R.width c ≤ k
    · rw [ite_eq_left (show x+R.width c ≤ n by omega)]
    · rw [ite_eq_right hh,ite_self]
  rw [h,h,Fintype.sum_option,add_comm (∑ x ∈ Finset.range (n+1), _),← add_assoc]
  congr 1
  have hs : ∀ x ∈ Finset.range (n+1), (if l ≤ x ∧ x+(P.tagged κ).width none ≤ k then
      (P.tagged κ).place n (none,x) a else 0) =
      if x ∈ Finset.Ico l k then (κ:ℂ) • spinAt S n x a else 0 := by
    intro x _
    change (if l ≤ x ∧ x+1 ≤ k then _ else 0) = _
    simp only [Finset.mem_Ico,Nat.succ_le_iff]
    split
    · rename_i hh
      have hx : x < n := by omega
      rw [(P.tagged κ).place_fits (none,x) (by change x+1 ≤ n; omega),spinAt,dite_eq_left hx]
      change padL d 0 n x 1 ((κ:ℂ) • loc (0 : Fin 1) (S a)) = _
      rw [map_smul,padL_loc (by omega) 0 (0 : Fin 1) ⟨x,hx⟩ (by simp)]
    · rfl
  rw [Finset.sum_congr rfl hs,Finset.sum_ite_mem,Finset.inter_eq_right.mpr
    (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hx; omega)),← Finset.smul_sum]
  rfl

end Tagged

/-- The commutator of the charge of a whole chain with the energy, which contains the complete terms at the two ends. -/
def Boundary (η : Bond d) (f : Completion S) (κ : ℝ) (m : ℕ) : Prop :=
  ∀ k, m ≤ k → ∀ a, spinDeriv (η.HZ 0 (k+1) + f.ends k 0 (k+1))
    ((P.family (k+1)).corrected (P.inside (k+1)) 0 (k+1) a) =
      (κ:ℂ) • (loc 0 (S a) - loc (Fin.last k) (S a))

omit [Fintype γ] [DecidableEq γ] [NeZero d] in
lemma windowH_shift [NeZero d] (η : Bond d) (h : l+(k+1) ≤ n+1) :
    padL d 0 (n+1) l (k+1) (η.HZ 0 (k+1)) = windowH η n l (l+(k+1)) := by
  rw [HZ_bonds,map_sum,windowH,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    Finset.sum_range_succ',ite_eq_right (by omega),add_zero,Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pad_bond η h,ite_eq_left (by omega)]
  congr 1
  push_cast
  ring

lemma siteOp_pad (q : One d) {k n l x : ℕ} (h : l+(k+1) ≤ n+1) (hx : x < k+1) : padL d 0 (n+1) l (k+1) (siteOp k x q) = siteOp n (l+x) q := by
  have hx' : l+x < n+1 := by omega
  have h₁ : siteOp k x q = loc ⟨x,hx⟩ q := dite_eq_left hx
  have h₂ : siteOp n (l+x) q = loc ⟨l+x,hx'⟩ q := dite_eq_left hx'
  rw [h₁,h₂]
  exact padL_loc (d:=d) h 0 (⟨x,hx⟩ : Fin (k+1)) (⟨l+x,hx'⟩ : Fin (n+1)) rfl q

lemma ends_pad (f : Completion S) {k n l : ℕ} (h : l+(k+1) ≤ n+1) : padL d 0 (n+1) l (k+1) (f.ends k 0 (k+1)) = f.ends n l (l+(k+1)) := by
  rw [Completion.ends,Completion.ends,map_add,siteOp_pad _ h (Nat.succ_pos k),siteOp_pad _ h (by omega : k+1-1 < k+1)]
  congr 2

variable {P} in
theorem Boundary.open {f : Completion S} {κ : ℝ} (h : P.Boundary η f κ m) (hη : Isotropic η S) (n : ℕ) :
    OpenCharge η S f ((P.tagged κ).family (n+1)) ((P.tagged κ).inside (n+1))
      (fun a => (none,a)) κ (m+1) where
  toRealSpins := (P.tagged κ).realSpins n
  isotropic := hη
  member a ha := (P.tagged κ).mem_inside.mpr (by change a+1 ≤ n+1; omega)
  start _ _ := rfl
  stop _ _ := rfl
  shift a ha z := by
    change (P.tagged κ).place (n+1) (none,a) z = (κ:ℂ) • spinAt S (n+1) a z
    have hx : a < n+1 := by omega
    rw [(P.tagged κ).place_fits (none,a) (by change a+1 ≤ n+1; omega),spinAt,dite_eq_left hx]
    change padL d 0 (n+1) a 1 ((κ:ℂ) • loc (0 : Fin 1) (S z)) = _
    rw [map_smul,padL_loc (by omega) 0 (0 : Fin 1) ⟨a,hx⟩ (by simp)]
  ends l j hl hj hlj z := by
    obtain ⟨k,rfl⟩ : ∃ k, j = l+(k+1) := ⟨j-l-1,by omega⟩
    have hc := (((P.tagged κ).realSpins n).window_spin (η:=η) l (l+(k+1)) z
      (hη.conserves z) (by omega) hj).add_left (f.ends_spin ((P.tagged κ).realSpins n) l (l+(k+1)) l (l+(k+1)) z)
    change Commute _ (Q (spinAt S (n+1)) l (l+(k+1)) z) at hc
    rw [sum_spin] at hc
    have he := congrArg (padL d 0 (n+1) l (k+1)) (h k (by omega) z)
    have hm := (P.matching (o:=l) (k:=k+1) (n:=n+1) hj (Nat.zero_le (k+1)) le_rfl).charge z
    change padL d 0 (n+1) l (k+1) _ = _ at hm
    simp only [Nat.add_zero] at hm
    rw [spinDeriv,map_smul,map_sub,padL_mul hj,padL_mul hj,map_add,windowH_shift η hj,ends_pad f hj,hm,map_smul,map_sub,
      padL_loc hj 0 0 ⟨l,by omega⟩ (by simp),
      padL_loc hj 0 (Fin.last k) ⟨l+k,by omega⟩ (by simp)] at he
    rw [P.tagged_corrected κ l _ hj,spinDeriv]
    generalize windowH η n l (l+(k+1))+f.ends n l (l+(k+1)) = E at hc he ⊢
    rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hc.eq,
      add_sub_add_right_eq_sub,he]
    change _ = (κ:ℂ) • (spinAt S (n+1) l z - spinAt S (n+1) (l+(k+1)-1) z)
    rw [spinAt,spinAt,dite_eq_left (show l < n+1 by omega),
      dite_eq_left (show l+(k+1)-1 < n+1 by omega)]
    rfl

end Pattern
end Kpz.ThermalTransport.FiniteRow
