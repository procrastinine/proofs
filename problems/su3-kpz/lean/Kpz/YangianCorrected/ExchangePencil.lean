import Kpz.YangianCorrected.CoupledRates

/-!
# Formal intertwiners of a linear pencil

The first nonzero coefficient of a difference must commute with the leading
action. The next relation determines its commutator with the order-one action.
-/

noncomputable section
open Matrix Finset PowerSeries Kpz.Yangian
namespace Kpz.Yangian.Corrected.Fundamental.Braid

attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {A : Type} [Ring A] {a b c : A}
variable {T L U V W : Triple A} {P Q : PowerSeries A}

def pencil (a b : A) := C a + X * C b

def Stable (T : Triple A) (P : PowerSeries A) := ∀ i, Commute (C (T i)) P

structure Sends (T L U V : Triple A) (P : PowerSeries A) : Prop where
  unit : coeff 0 P = 1
  stable : Stable T P
  swap : ∀ i, pencil (L i) (U i) * P = P * pencil (L i) (V i)

lemma stable_coeff (h : Stable T P) (n : ℕ) (i : Axis) :
    Commute (coeff n P) (T i) := by
  have e := congrArg (coeff n) (h i).eq
  rw [coeff_C_mul,coeff_mul_C] at e
  exact e.symm

lemma Sends.join (h : Sends T L U V P) (k : Sends T L V W Q) :
    Sends T L U W (P*Q) where
  unit := by simpa only [coeff_zero_eq_constantCoeff,map_mul,one_mul] using
    congrArg₂ (· * ·) h.unit k.unit
  stable i := (h.stable i).mul_right (k.stable i)
  swap i := by rw [← mul_assoc,h.swap,mul_assoc,k.swap,mul_assoc]

lemma pencil_coeff (h : pencil a b * P = P * pencil a c) (n : ℕ) :
    a * coeff (n+1) P - coeff (n+1) P * a = coeff n P * c - b * coeff n P := by
  have he := congrArg (coeff (n+1)) h
  rw [pencil,pencil,add_mul,mul_add,mul_assoc,← mul_assoc P X,← X_mul,mul_assoc X P,
    map_add,map_add,coeff_C_mul,coeff_mul_C,coeff_succ_X_mul,coeff_succ_X_mul,
    coeff_C_mul,coeff_mul_C] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))

lemma pencil_initial {n : ℕ} (h : pencil a b * P = P * pencil a c)
    (hz : ∀ i < n, coeff i P = 0) : Commute (coeff n P) a := by
  cases n with
  | zero =>
    have he := congrArg constantCoeff h
    simp only [pencil,map_add,map_mul,constantCoeff_C,constantCoeff_X,zero_mul,
      add_zero] at he
    change coeff 0 P * a = a * coeff 0 P
    rw [coeff_zero_eq_constantCoeff]
    exact he.symm
  | succ n =>
    have he := pencil_coeff h n
    rw [hz n (Nat.lt_succ_self _),zero_mul,mul_zero,sub_self] at he
    exact (sub_eq_zero.mp he).symm

lemma pencil_next {n : ℕ} (h : pencil a b * P = P * pencil a c)
    (k : pencil a b * Q = Q * pencil a c) (hq : coeff 0 Q = 1)
    (hz : ∀ i < n, coeff i P = 0) :
    let E := coeff (n+1) P - coeff n P * coeff 1 Q
    a*E - E*a = coeff n P * b - b * coeff n P := by
  have he := pencil_coeff h n
  have hf := pencil_coeff k 0
  rw [hq,mul_one,one_mul] at hf
  simp only [mul_sub,sub_mul,← mul_assoc,← (pencil_initial h hz).eq]
  linear_combination (norm := noncomm_ring) he - coeff n P * hf


lemma Sends.difference (h : Sends T L U V P) (k : Sends T L U V Q) (i : Axis) :
    pencil (L i) (U i) * (P-Q) = (P-Q) * pencil (L i) (V i) := by
  rw [mul_sub,h.swap,k.swap,sub_mul]

lemma Sends.augment (h : Sends T L U V P) {S M N : Triple A}
    (hs : Stable S P) (he : Stable M P) (hl : Stable N P) :
    Sends (T+S) (L+M) (U+N) (V+N) P where
  unit := h.unit
  stable i := by rw [Pi.add_apply,map_add]; exact (h.stable i).add_left (hs i)
  swap i := by
    have heq (x : A) :
        pencil ((L+M) i) (x + N i) = pencil (L i) x + pencil (M i) (N i) := by
      simp only [pencil,Pi.add_apply,map_add,mul_add]
      abel
    have hx : Commute (pencil (M i) (N i)) P :=
      (he i).add_left ((show Commute X P from X_mul).mul_left (hl i))
    rw [Pi.add_apply (f:=U),Pi.add_apply (f:=V),heq,heq,mul_add,add_mul,h.swap,hx.eq]

lemma Stable.twists {S : Triple A} (h : Stable T P) (k : Stable S P) :
    Stable (twist T S) P := by
  intro i
  cases i <;> simp only [twist,two_mul,map_add,map_sub,map_mul] <;>
    try apply Commute.add_left
  all_goals
    exact Commute.sub_left ((h _).mul_left (k _)) ((h _).mul_left (k _))

lemma commutes_twists {S : Triple A} {D : A}
    (h : ∀ i, Commute D (T i)) (k : ∀ i, Commute D (S i)) :
    ∀ i, Commute D (twist T S i) := by
  intro i
  cases i <;> simp only [twist,two_mul] <;>
    try apply Commute.add_right
  all_goals
    exact Commute.sub_right ((h _).mul_right (k _)) ((h _).mul_right (k _))

end Kpz.Yangian.Corrected.Fundamental.Braid
