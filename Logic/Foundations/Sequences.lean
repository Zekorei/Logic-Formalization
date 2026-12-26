import logic.Foundations.Equality
import Logic.Foundations.NaturalNumbers

namespace Logic

namespace Foundations

/- Definitions -/
inductive Sequence (α : Type) where
  | nil : Sequence α
  | cons : α → Sequence α → Sequence α

def Sequence.single {α : Type} (a : α) : Sequence α :=
  Sequence.cons a Sequence.nil

def len {α : Type} : Sequence α → Nat
  | Sequence.nil => Z
  | Sequence.cons _a s => S (len s)

def index {α : Type}
    (s : Sequence α) (i : Nat)
    (h : lt i (len s)) : α :=
  match s with
  | Sequence.nil => by
      exfalso
      unfold lt at h
      unfold le at h
      obtain ⟨c, hc⟩ := h
      have hs : S (i +ₙ c) = Z := hc
      exact zero_is_not_a_succ (Eq.symm hs)
  | Sequence.cons a tail =>
    match i with
    | Z => a
    | S j => index tail j (by
      dsimp [len] at h
      exact lt_cancel_succ h)

def concat {α : Type} : Sequence α → Sequence α → Sequence α
    | Sequence.nil, t => t
    | Sequence.cons a s, t => Sequence.cons a (concat s t)

def reverse {α : Type} : Sequence α → Sequence α
    | Sequence.nil => Sequence.nil
    | Sequence.cons a s => concat (reverse s) (Sequence.cons a Sequence.nil)

/- Theorems -/

theorem zero_valid_index {α : Type}
    {a : α} {s : Sequence α} :
    Z <ₙ len (Sequence.cons a s) := zero_lt_succ

theorem index_zero {α : Type}
    (a : α) (s : Sequence α) :
    index (Sequence.cons a s) Z zero_valid_index = a := rfl

theorem succ_valid_index {α : Type}
    {a : α} {s : Sequence α} {i : Nat}
    (h : S i <ₙ len (Sequence.cons a s)) :
    i <ₙ len s := lt_cancel_succ h

theorem index_succ {α : Type}
    {a : α} {s : Sequence α} {i : Nat}
    (h : S i <ₙ len (Sequence.cons a s)) :
    index (Sequence.cons a s) (S i) h = index s i (succ_valid_index h) := rfl

theorem len_cons {α : Type} {s : Sequence α} :
    ∀ a, len (Sequence.cons a s) = S (len s) := fun _ => rfl

theorem nil_seq_is_len_zero {α : Type} (s : Sequence α) :
    s = Sequence.nil → len s = Z := congrArg len

theorem len_zero_is_nil_seq {α : Type} (s : Sequence α) :
    len s = Z → s = Sequence.nil := by
  induction s with
  | nil => exact fun _ => rfl
  | cons a xs =>
    intro h
    exfalso
    rw [len] at h
    exact zero_is_not_a_succ (Eq.symm h)

theorem nil_seq_iff_len_zero {α : Type} (s : Sequence α) :
    s = Sequence.nil ↔ len s = Z :=
  ⟨nil_seq_is_len_zero s, len_zero_is_nil_seq s⟩

theorem len_single {α : Type} (a : α) :
    len (Sequence.single a) = S Z := rfl

theorem index_single {α : Type} (a : α) :
    index (Sequence.single a) Z (zero_valid_index) = a := rfl

/- Sequences which agree on every element are equal -/
theorem sequence_ext {α : Type}
    {s t : Sequence α}
    (hlen : len s = len t)
    (hidx : ∀ i : Nat,
      (hs : i <ₙ len s) → (ht : i <ₙ len t) → index s i hs = index t i ht) :
    s = t := by
  revert t
  induction s with
  | nil =>
    intro t hlen _hidx
    exact Eq.symm (len_zero_is_nil_seq t (Eq.symm hlen))
  | cons a xs ih =>
    intro t
    cases t with
    | nil =>
      intro hlen hidx
      exfalso
      unfold len at hlen
      exact zero_is_not_a_succ (Eq.symm hlen)
    | cons b ys =>
      intro hlen hidx
      unfold len at hlen
      have ab : a = b := by
        have g := hidx Z zero_lt_succ zero_lt_succ
        dsimp [index] at g
        exact g
      have xsys : xs = ys := by
        apply ih
        exact succ_inj hlen
        intro i hs ht
        rw [lt_iff_succ] at ht hs
        rw [Eq.symm (len_cons a)] at ht
        rw [Eq.symm (len_cons b)] at hs
        exact hidx S i hs ht
      exact congrArg₂ Sequence.cons ab xsys

theorem singleton_iff_eq {α : Type} {a b : α} :
    Sequence.single a = Sequence.single b ↔ a = b := by
  constructor
  . intro hp
    exact (Sequence.cons.inj hp).left
  . intro hq
    exact congrArg Sequence.single hq

theorem concat_nil_right {α : Type} {s : Sequence α} :
    concat s Sequence.nil = s := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    calc
      concat (Sequence.cons a as) Sequence.nil
        = Sequence.cons a (concat as Sequence.nil) := rfl
      _ = Sequence.cons a as := by rw [ih]

theorem concat_nil_left {α : Type} {s : Sequence α} :
    concat Sequence.nil s = s := rfl

theorem concat_assoc {α : Type} {s t u : Sequence α} :
    concat s (concat t u) = concat (concat s t) u := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    calc
      concat (Sequence.cons a as) (concat t u)
        = Sequence.cons a (concat as (concat t u)) := rfl
      _ = Sequence.cons a (concat (concat as t) u) := by rw [ih]
      _ = concat (Sequence.cons a (concat as t)) u := rfl
      _ = concat (concat (Sequence.cons a as) t) u := rfl

theorem len_concat {α : Type} {s t : Sequence α} :
    len (concat s t) = len s +ₙ len t := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    calc
      len (concat (Sequence.cons a as) t)
        = S (len (concat as t)) := rfl
      _ = S (len as +ₙ len t) := by rw [ih]
      _ = S (len as) +ₙ len t := add_left_succ
      _ = len (Sequence.cons a as) +ₙ len t := by rw [len_cons a]

theorem valid_index_concat_left {α : Type}
    (s t : Sequence α) (i : Nat)
    (h : i <ₙ len s) :
    i <ₙ len (concat s t) := by
  rw [len_concat]
  have hq := lt_add_le h (zero_le (len t))
  rw [add_zero] at hq
  exact hq

theorem index_concat_left {α : Type}
    (s t : Sequence α) (i : Nat)
    (h : i <ₙ len s) :
    index (concat s t) i (valid_index_concat_left s t i h) = index s i h := by
  revert i
  induction s with
  | nil =>
    intro i h
    exfalso
    exact lt_not_zero i h
  | cons a as ih =>
    intro i h
    match i with
      | Z => rfl
      | S n =>
        have h' := lt_add_le h (zero_le (len t))
        rw [Eq.symm len_concat, add_zero] at h'
        dsimp [concat, Sequence.cons] at h'
        calc
          index (concat (Sequence.cons a as) t) S n _
          _ = index (Sequence.cons a (concat as t)) S n _ := by rfl
          _ = index (concat as t) n _ := by
            exact index_succ h'
          _ = index as n (le_succ h) := by
            rw [len_cons a] at h
            have hn : n <ₙ len as := le_succ h
            exact ih n hn
          _ = index (Sequence.cons a as) S n _ := by
            exact (index_succ h).symm

theorem valid_index_concat_right {α : Type}
    (s t : Sequence α) (i : Nat)
    (h : i <ₙ len t) :
    len s +ₙ i <ₙ len (concat s t) := by
  rw [len_concat]
  exact lt_add_left h

theorem index_concat_right {α : Type}
    (s t : Sequence α) (i : Nat)
    (h : i <ₙ len t) :
    index (concat s t) (len s +ₙ i) (valid_index_concat_right s t i h)
      = index t i h := by
  revert i
  induction s with
  | nil =>
    intro i h
    rfl
  | cons a as ih =>
    intro i h
    calc
      index (concat (Sequence.cons a as) t) (len (Sequence.cons a as) +ₙ i) _
    _ = index (Sequence.cons a (concat as t)) (S (len as) +ₙ i) _ := by rfl
    _ = index (concat as t) (len as +ₙ i) _ := by
      have hle : le S (len as) (len (Sequence.cons a as)) := le_refl
      have hlt : lt (S (len as) +ₙ i) (len (Sequence.cons a (concat as t))) := by
        dsimp [len]
        rw [Eq.symm (len_cons a)]
        have hs := le_add_lt hle h
        rw [Eq.symm (len_concat)] at hs
        exact hs
      exact index_succ hlt
    _ = index t i h := ih i h

theorem len_reverse {α : Type} {s : Sequence α} :
    len s = len (reverse s) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    have h : len (Sequence.cons a as) = len (reverse (Sequence.cons a as)) := by
      calc
        len (Sequence.cons a as)
      _ = S (len as) := len_cons a
      _ = S (len (reverse as)) := congrArg (Nat.succ) ih
      _ = len (reverse as) +ₙ S Z := Eq.symm (add_one_is_succ_right _)
      _ = len (reverse as) +ₙ len (Sequence.cons a Sequence.nil) := add_left rfl
      _ = len (concat (reverse as) (Sequence.cons a Sequence.nil)) := Eq.symm len_concat
      _ = len (reverse (Sequence.cons a as)) := rfl
    exact h

theorem reverse_single {α : Type} (a : α) :
    Sequence.single a = reverse (Sequence.single a) := rfl

theorem reverse_concat {α : Type} (s t : Sequence α) :
    reverse (concat s t) = concat (reverse t) (reverse s) := by
  induction s with
  | nil =>
    rw [concat_nil_left]
    dsimp [reverse]
    rw [concat_nil_right]
  | cons a as ih =>
    dsimp [concat]
    dsimp [reverse]
    rw [ih]
    rw [concat_assoc]

theorem reverse_reverse {α : Type} {s : Sequence α} :
    reverse (reverse s) = s := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    dsimp [reverse]
    rw [reverse_concat]
    have h1 : reverse (Sequence.cons a Sequence.nil) = Sequence.single a := reverse_single a
    exact congrArg₂ concat h1 ih

/- Sequences are functions from an initial segment of `Nat` to some type -/
def FunctionSequence (α : Type) :=
  DepPair Nat (fun n => InitialSegment n → α)

def tofunction {α : Type} (s : Sequence α) : FunctionSequence α := sorry

def fromFunction {α : Type} (f : FunctionSequence α) : Sequence α := sorry

-- theorem ofFunction_toFunction

-- theorem toFunction_ofFunction

end Foundations

end Logic
