/-
  FlowshopBounds/OrderedRing.lean
  Minimal self-contained LinearOrderedCommRing typeclass (satisfied by ℝ, ℚ, ℤ,
  and every linearly ordered field) plus finite sums over `Fin n`.
  Zero external dependencies (pure Lean 4).
-/

namespace FlowshopBounds

class LinearOrderedCommRing (R : Type) extends Add R, Sub R, Neg R, Mul R, Zero R, One R, LE R, LT R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  add_comm : ∀ a b : R, a + b = b + a
  add_left_neg : ∀ a : R, (-a) + a = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ {a b : R}, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ {a b : R}, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_lt_one : (0 : R) < 1

section RingLemmas

variable {R : Type} [LinearOrderedCommRing R]

open LinearOrderedCommRing

def natCast : Nat → R
  | 0 => 0
  | n + 1 => natCast n + 1

instance : Coe Nat R := ⟨natCast⟩

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [add_comm, add_left_neg]

theorem sub_self_eq_zero (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_right_neg]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_right_neg, add_zero, add_right_neg]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  (lt_iff_le_not_le.mp h).1

theorem not_le_of_lt {a b : R} (h : a < b) : ¬(b ≤ a) :=
  (lt_iff_le_not_le.mp h).2

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (le_trans h2 hca)

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_irrefl (a : R) : ¬(a < a) := by
  intro h
  exact not_le_of_lt h (le_refl a)

theorem le_of_not_lt {a b : R} (h : ¬(b < a)) : a ≤ b := by
  rcases le_total a b with hab | hba
  · exact hab
  · by_cases hab : a ≤ b
    · exact hab
    · exact absurd (lt_iff_le_not_le.mpr ⟨hba, hab⟩) h

theorem lt_or_ge (a b : R) : a < b ∨ b ≤ a := by
  rcases le_total b a with hba | hab
  · exact Or.inr hba
  · by_cases h : b ≤ a
    · exact Or.inr h
    · exact Or.inl (lt_iff_le_not_le.mpr ⟨hab, h⟩)

theorem sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_right_neg, ← sub_eq_add_neg] at h1
    exact h1

theorem sub_pos {a b : R} : 0 < a - b ↔ b < a := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨sub_nonneg.mp h1, ?_⟩
    intro hba
    apply h2
    have := add_le_add_right hba (-b)
    rw [add_right_neg, ← sub_eq_add_neg] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨sub_nonneg.mpr h1, ?_⟩
    intro hle
    apply h2
    have := add_le_add_right hle b
    rw [sub_add_cancel, zero_add] at this
    exact this

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_le_not_le]
  refine ⟨add_le_add_left (le_of_lt h) c, ?_⟩
  intro hle
  have h1 := add_le_add_left hle (-c)
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_left hb a
  rw [add_zero] at h1
  exact lt_trans ha h1

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left hb a
  rw [add_zero] at h1
  exact lt_of_lt_of_le ha h1

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := add_le_add_right h (-a)
  rw [add_right_neg, zero_add] at h1
  exact h1

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases le_total 0 a with ha | ha
  · exact mul_nonneg ha ha
  · have hna := neg_nonneg_of_nonpos ha
    have h := mul_nonneg hna hna
    rw [neg_mul_neg] at h
    exact h

theorem natCast_zero : (natCast 0 : R) = 0 := rfl
theorem natCast_succ (n : Nat) : (natCast (n + 1) : R) = natCast n + 1 := rfl

theorem natCast_add (m n : Nat) : (natCast (m + n) : R) = natCast m + natCast n := by
  induction n with
  | zero => simp [natCast_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast_succ, ih, natCast_succ, add_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : R) = natCast m * natCast n := by
  induction n with
  | zero => simp [natCast_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast_succ, left_distrib, mul_one]

theorem natCast_nonneg (n : Nat) : (0 : R) ≤ natCast n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [natCast_succ]
    exact add_nonneg ih (le_of_lt zero_lt_one)

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : R) < natCast n := by
  cases n with
  | zero => cases hn
  | succ k =>
    rw [natCast_succ]
    exact add_pos_of_nonneg_of_pos (natCast_nonneg k) zero_lt_one

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg, ← mul_sub]
  exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos_nat {n : Nat} {a : R} (hn : 0 < n) (ha : 0 < a) : (0 : R) < natCast n * a := by
  cases n with
  | zero => cases hn
  | succ k =>
    rw [natCast_succ, right_distrib, one_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (natCast_nonneg k) (le_of_lt ha)) ha

theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) : (natCast m : R) ≤ natCast n := by
  have hk : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  rw [hk, natCast_add]
  have := add_le_add_left (natCast_nonneg (R := R) (n - m)) (natCast m)
  rw [add_zero] at this
  exact this

/-! ### Finite sums over `Fin n` -/

def sumFin {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => sumFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)

theorem sumFin_zero (f : Fin 0 → R) : sumFin f = 0 := rfl

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → R) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_add {n : Nat} (f g : Fin n → R) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ k ih =>
    simp only [sumFin_succ]
    rw [ih]
    rw [add_assoc, ← add_assoc (sumFin (fun i : Fin k => g i.castSucc)),
        add_comm (sumFin (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
        add_assoc, add_assoc]

theorem sumFin_sub {n : Nat} (f g : Fin n → R) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => exact (sub_self_eq_zero 0).symm
  | succ k ih =>
    simp only [sumFin_succ]
    rw [ih]
    simp only [sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc (-(sumFin (fun i : Fin k => g i.castSucc))),
        add_comm (-(sumFin (fun i : Fin k => g i.castSucc))) (f (Fin.last k)),
        add_assoc, add_assoc]

theorem sumFin_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ k ih =>
    simp only [sumFin_succ]
    rw [ih, left_distrib]

theorem sumFin_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    simp only [sumFin_succ]
    rw [ih, right_distrib]

theorem sumFin_const {n : Nat} (c : R) :
    sumFin (fun _ : Fin n => c) = natCast n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    simp only [sumFin_succ, natCast_succ]
    rw [ih, right_distrib, one_mul]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [sumFin_succ]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumFin_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [sumFin_succ]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumFin_pos {n : Nat} (hn : 0 < n) {f : Fin n → R} (h : ∀ i, 0 < f i) :
    0 < sumFin f := by
  cases n with
  | zero => cases hn
  | succ k =>
    simp only [sumFin_succ]
    exact add_pos_of_nonneg_of_pos (sumFin_nonneg (fun i => le_of_lt (h i.castSucc))) (h (Fin.last k))

theorem sumFin_succ_front {n : Nat} (f : Fin (n + 1) → R) :
    sumFin f = f 0 + sumFin (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
    simp only [sumFin_succ, sumFin_zero, zero_add, add_zero]
    rfl
  | succ k ih =>
    rw [sumFin_succ, ih (fun i : Fin (k + 1) => f i.castSucc)]
    rw [add_assoc]
    rfl

/-! ### `Int` instance of `LinearOrderedCommRing` -/

instance : LinearOrderedCommRing Int where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  lt_iff_le_not_le := by
    intro a b
    omega
  add_le_add_left := fun h c => Int.add_le_add_left h c
  mul_nonneg := fun ha hb => Int.mul_nonneg ha hb
  zero_lt_one := by decide

end RingLemmas

end FlowshopBounds
