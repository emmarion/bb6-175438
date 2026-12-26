From L3 Require lin3e492_quick lin3x06_open.
From Coq Require Import List Arith ZArith Lia.
Import ListNotations.
Local Open Scope nat_scope.
Definition openTest (ka:nat) : bool :=
 (lin3x06_open.youngTest ka && (lin3e492_quick.next_test_at ka 25 6 6 && lin3e492_quick.next_test_at ka 33 8 6))%bool.
Lemma open_test_all : forallb openTest (seq 20 11++seq 33 6++seq 40 22++seq 63 4++seq 68 10)=true.
Proof. (match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
Definition anyWidth (j:nat) : Prop := True.
Definition anyCert (ka j:nat) : Prop := True.
