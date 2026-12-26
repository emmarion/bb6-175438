From Coq Require Import Arith List ZArith.
From L3 Require lin3xm2_reg lin3xm2_fast lin3xn0_fast.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3xn0_reg.
Local Open Scope nat_scope.
(* lin3xn0_fastw: the fast form of allR4, EQUAL to it for all arguments (by hand over lin3xn0_fast and lin3xm2_fast) *)
Definition allR4q (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if lin3xn0_fast.q_xn0_reg_leanF n0 z r then true else lin3xm2_fast.allR3q n0 z t | _ => lin3xm2_fast.allR3q n0 z t end.
Theorem allR4_eq n0 z t : allR4q n0 z t=allR4 n0 z t.
Proof. unfold allR4q,allR4,leanOver. destruct t as [r|r|r];rewrite ?lin3xn0_fast.q_xn0_reg_leanF_ok,?lin3xm2_fast.allR3_eq;reflexivity. Qed.
Theorem allR4_by n0 z t : allR4q n0 z t=true -> allR4 n0 z t=true. Proof. rewrite allR4_eq. exact (fun H=>H). Qed.
