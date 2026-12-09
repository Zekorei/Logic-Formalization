-- This module serves as the root of the `Logic` library.
-- Import modules here that should be built as part of the library.
import Logic.Foundations.NaturalNumbers

-- #print Logic.Foundations.Nat.rec
-- #print Logic.Foundations.Nat.noConfusion

#check Logic.Foundations.Nat
#check Logic.Foundations.mul
#print Logic.Foundations.mul

#reduce Z ×ₙ Z
#reduce S Z ×ₙ S Z
#reduce S S Z ×ₙ S S Z
#reduce Logic.Foundations.mul Logic.Foundations.Nat.zero Logic.Foundations.Nat.zero
#reduce Nat.mul (Nat.succ Nat.zero) (Nat.succ Nat.zero)
#reduce Nat.mul (Nat.succ (Nat.succ Nat.zero)) (Nat.succ (Nat.succ Nat.zero))
