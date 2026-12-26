From Coq Require Import Arith List ZArith.
From L3 Require lin3xm8_reg lin3xm8_fastgen lin3xn0_reg lin3xn0_fastw.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3xo1_reg.
Local Open Scope nat_scope.
(* lin3xo1_fast: the fast form of allR5, EQUAL to it for all arguments (by hand over lin3xm8_fastgen and lin3xn0_fastw) *)
Definition allR5q (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if lin3xm8_fastgen.q_xm8_reg_twoLeanR n0 z r then true else lin3xn0_fastw.allR4q n0 z t | _ => lin3xn0_fastw.allR4q n0 z t end.
Theorem allR5_eq n0 z t : allR5q n0 z t=allR5 n0 z t.
Proof. unfold allR5q,allR5,lin3xm8_reg.twoLeanOver. destruct t as [r|r|r];rewrite ?lin3xm8_fastgen.q_xm8_reg_twoLeanR_ok,?lin3xn0_fastw.allR4_eq;reflexivity. Qed.
Theorem allR5_by n0 z t : allR5q n0 z t=true -> allR5 n0 z t=true. Proof. rewrite allR5_eq. exact (fun H=>H). Qed.
