From Coq Require Import List Arith Lia.
From L3 Require Import lin3x21_open.
Import ListNotations.
Local Open Scope nat_scope.
Lemma open_test_lines : forallb (fun i=>openTest (4*i+77)) (seq 0 23)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem open_lines ka : 74<ka<=166 -> ka mod 4=1 -> openTest ka=true.
Proof.
 intros K H. pose proof (Nat.div_mod_eq ka 4) as E. rewrite H in E.
 pose proof (proj1 (forallb_forall _ _) open_test_lines (ka/4-19) ltac:(apply in_seq;lia)) as T. cbv beta in T.
 replace (4*(ka/4-19)+77) with ka in T by lia. exact T.
Qed.
