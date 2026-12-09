namespace Logic

namespace Foundations

/- Definitions -/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat

def add : Nat → Nat → Nat
  | Nat.zero, n => n
  | Nat.succ m, n => Nat.succ (add m n)

/- Theorems -/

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
theorem cancellation (a b c : Nat) :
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



/- Notation -/
notation "Z" => Nat.zero
prefix:max "S" => Nat.succ
infixl:65 "+ₙ" => add

end Foundations

end Logic
