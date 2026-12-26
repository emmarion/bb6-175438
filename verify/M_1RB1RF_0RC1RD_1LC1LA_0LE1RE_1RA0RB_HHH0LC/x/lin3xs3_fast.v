From Coq Require Import Arith List ZArith.
From L3 Require lin3xq3_reg lin3xq9_reg lin3xr3_reg lin3xq3_fastgen lin3xq9_fastgen lin3xr3_fast.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3xs3_reg.
Local Open Scope nat_scope.
(* lin3xs3_fast: the fast form of lin3xs3_reg.allR9, EQUAL to it for all arguments (by hand over lin3xq3_fastgen, lin3xq9_fastgen, lin3xr3_fast) *)
Definition allR9q (n0 z:nat) (t:anyLevel) : bool :=
 match t with
 | Reg r => if lin3xq3_fastgen.q_xq3_reg_kidZ n0 z r then true else if lin3xq9_fastgen.q_xq9_reg_foldWideR n0 z r then true else lin3xr3_fast.allR7q n0 z t
 | _ => lin3xr3_fast.allR7q n0 z t end.
Theorem allR9_eq n0 z t : allR9q n0 z t=allR9 n0 z t.
Proof.
 unfold allR9q,allR9,lin3xq3_reg.zeroOver,lin3xq9_reg.foldOver.
 destruct t as [r|r|r];rewrite ?lin3xq3_fastgen.q_xq3_reg_kidZ_ok,?lin3xq9_fastgen.q_xq9_reg_foldWideR_ok,?lin3xr3_fast.allR7_eq;reflexivity.
Qed.
Theorem allR9_by n0 z t : allR9q n0 z t=true -> allR9 n0 z t=true. Proof. rewrite allR9_eq. exact (fun H=>H). Qed.
