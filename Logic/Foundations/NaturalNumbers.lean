namespace Logic

namespace Foundations

/- Definitions -/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat

def add : Nat → Nat → Nat
  | Nat.zero, n => n
  | Nat.succ m, n => Nat.succ (add m n)

def mul : Nat → Nat → Nat
  | _a, Nat.zero => Nat.zero
  | a, Nat.succ b => add (mul a b) a

/-
  Theorems
-/

/- Zero is a left additive identity -/
theorem zero_add (n : Nat) :
    add Nat.zero n = n :=
  Nat.rec
    (motive := fun n => add Nat.zero n = n)
    (show add Nat.zero Nat.zero = Nat.zero by rfl)
    (fun k _ih =>
      show add Nat.zero (Nat.succ k) = Nat.succ k by rfl)
    n

/- Zero is a right additive identity -/
theorem add_zero (n : Nat) :
    add n Nat.zero = n :=
  Nat.rec
    (motive := fun n => add n Nat.zero = n)
    (show add Nat.zero Nat.zero = Nat.zero by rfl)
    (fun k ih =>
      show add (Nat.succ k) Nat.zero = (Nat.succ k) from
        congrArg Nat.succ ih)
    n

/- Addition with right successor -/
theorem right_succ (a b : Nat) :
    add a b.succ = (add a b).succ :=
  Nat.rec
    (motive := fun a =>
      ∀ b : Nat, add a b.succ = (add a b).succ)
    (fun b =>
      show add Nat.zero b.succ = (add Nat.zero b).succ by rfl)
    (fun k ih b =>
      show add k.succ b.succ = (add k.succ b).succ from
        congrArg Nat.succ (ih b))
    a b

/- Addition with left successor -/
theorem left_succ (a b : Nat) :
    add a.succ b = (add a b).succ := rfl

/- Addition is commutative -/
theorem add_comm (a b : Nat) :
    add a b = add b a :=
  Nat.rec
    (motive := fun a =>
      ∀ b : Nat, add a b = add b a)
    (fun b =>
      Eq.trans (zero_add b) (Eq.symm (add_zero b)))
    (fun k ih b =>
      Eq.trans rfl
        (Eq.trans
          (congrArg Nat.succ (ih b))
          (Eq.symm (right_succ b k))))
    a b

/- Addition is associative -/
theorem add_assoc (a b c : Nat) :
    add (add a b) c = add a (add b c) :=
  Nat.rec
    (motive := fun a =>
      ∀ b c : Nat, add (add a b) c = add a (add b c))
    (fun b c =>
      show add (add Nat.zero b) c = add Nat.zero (add b c) by rfl)
    (fun k ih b c =>
      show add (add k.succ b) c = add k.succ (add b c) from
        congrArg Nat.succ (ih b c))
    a b c

/- Injectivity of the successor function -/
theorem succ_injective (a b : Nat) :
    a.succ = b.succ → a = b :=
  Nat.succ.inj

/- Zero is not a successor -/
theorem zero_is_not_a_succ (n : Nat) :
    Nat.zero ≠ Nat.succ n :=
  fun h => Nat.noConfusion h

/- Equality is preserved by cancelling the same natural number quantity from both sides -/
theorem cancellation_right (a b c : Nat) :
    add a c = add b c → a = b :=
  Nat.rec
    (motive := fun c =>
      ∀ a b : Nat, add a c = add b c → a = b)
    (fun a b h =>
      Eq.trans (Eq.symm (add_zero a))
        (Eq.trans h (add_zero b)))
    (fun k ih a b h =>
      ih a b (Nat.succ.inj (
        Eq.trans (Eq.symm (right_succ a k))
          (Eq.trans (h) (right_succ b k)))))
    c a b

/- Equality is preserved by adding a natural number to the right -/
theorem addition_right (a b c : Nat) :
    a = b → add a c = add b c :=
  congrArg (fun n => add n c)

/- Equality is preserved by adding a natural number to the left -/
theorem addition_left (a b c : Nat) :
    a = b → add c a = add c b :=
  fun h => Eq.trans (add_comm c a)
  (Eq.trans (addition_right a b c h) (add_comm b c))

/-
The other (much easier) way to prove it

theorem addition_left' (a b c : Nat) :
    a = b → add c a = add c b :=
  congrArg (fun n => add c n)
-/

/- Every natural number is either 0 or a successor of one -/
theorem zero_or_succ (n : Nat) :
    n = Nat.zero ∨ ∃ k : Nat, n = k.succ :=
  Nat.rec
    (motive := fun n =>
      n = Nat.zero ∨ ∃ k : Nat, n = k.succ)
    (Or.inl rfl)
    (fun k _ih =>
      Or.inr (Exists.intro k rfl))
    n

/- 0 is the multiplicative annihilator -/
theorem mul_by_zero (n : Nat) :
    mul n Nat.zero = Nat.zero :=
  rfl

/- 1 (succ 0) is the multiplicative identity -/
theorem mul_by_one (n : Nat) :
    mul n Nat.zero.succ = n :=
  rfl

/- Multiplication distributes over addition -/
theorem right_distrib (a b c : Nat) :
    mul a (add b c) = add (mul a b) (mul a c) :=
  Nat.rec
    (motive := fun b =>
      ∀ a c : Nat, mul a (add b c) = add (mul a b) (mul a c))
    (fun a c =>
      show mul a (add Nat.zero c) = add (mul a Nat.zero) (mul a c) by rfl)
    (fun k ih a c => calc
      mul a (add k.succ c)
        = add (mul a (add k c)) a := rfl
      _ = add (add (mul a k) (mul a c)) a := by
        exact addition_right _ _ _ (ih a c)
      _ = add (mul a k) (add (mul a c) a) := by
        exact add_assoc _ _ _
      _ = add (mul a k) (add a (mul a c)) := by
        exact addition_left _ _ _ (add_comm _ _)
      _ = add (add (mul a k) a) (mul a c) := by
        exact Eq.symm (add_assoc _ _ _)
      _ = add (mul a k.succ) (mul a c) := rfl)
    b a c

/-
Original proof without any tactics or structured equality

theorem right_distrib' (a b c : Nat) :
    mul a (add b c) = add (mul a b) (mul a c) :=
  Nat.rec
    (motive := fun b =>
      ∀ a c : Nat, mul a (add b c) = add (mul a b) (mul a c))
    (fun a c =>
      show mul a (add Nat.zero c) = add (mul a Nat.zero) (mul a c) by rfl)
    (fun k ih a c =>
      Eq.trans (addition_right (mul a (add k c)) (add (mul a k) (mul a c)) a (ih a c))
      (Eq.trans (add_assoc (mul a k) (mul a c) a)
      (Eq.trans (addition_left (add (mul a c) a) (add a (mul a c)) (mul a k) (add_comm (mul a c) a))
        (Eq.symm (add_assoc (mul a k) a (mul a c))))))
    b a c
-/

/- Notation -/
notation "Z" => Nat.zero
prefix:max "S" => Nat.succ
infixl:65 "+ₙ" => add
infixl:70 "×ₙ" => mul

end Foundations

end Logic
