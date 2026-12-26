From Coq Require Import Arith List ZArith.
From L3 Require lin3xp0_reg lin3xp0_fastgen lin3xo1_reg lin3xo1_fast.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3xp0_reg.
Local Open Scope nat_scope.
(* lin3xp0_fast: the fast form of allR6, EQUAL to it for all arguments (by hand over lin3xp0_fastgen and lin3xo1_fast) *)
Definition allR6q (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if lin3xp0_fastgen.q_xp0_reg_threeWideR n0 z r then true else lin3xo1_fast.allR5q n0 z t | _ => lin3xo1_fast.allR5q n0 z t end.
Theorem allR6_eq n0 z t : allR6q n0 z t=allR6 n0 z t.
Proof. unfold allR6q,allR6,threeOver. destruct t as [r|r|r];rewrite ?lin3xp0_fastgen.q_xp0_reg_threeWideR_ok,?lin3xo1_fast.allR5_eq;reflexivity. Qed.
Theorem allR6_by n0 z t : allR6q n0 z t=true -> allR6 n0 z t=true. Proof. rewrite allR6_eq. exact (fun H=>H). Qed.
