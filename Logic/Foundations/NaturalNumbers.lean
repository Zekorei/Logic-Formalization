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
    (fun k ih =>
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

end Foundations

end Logic
