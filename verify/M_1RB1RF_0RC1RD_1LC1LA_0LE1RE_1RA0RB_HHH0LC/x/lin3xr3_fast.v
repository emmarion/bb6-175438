From Coq Require Import Arith List ZArith.
From L3 Require lin3xp0_reg lin3xp1_reg lin3xp7_reg lin3xp1_fastgen lin3xp7_fastgen lin3xp0_fast.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3xr3_reg.
Local Open Scope nat_scope.
(* lin3xr3_fast: the fast form of lin3xr3_reg.allR7, EQUAL to it for all arguments (by hand over lin3xp7_fastgen, lin3xp1_fastgen, lin3xp0_fast) *)
Definition allR7q (n0 z:nat) (t:anyLevel) : bool :=
 match t with
 | Reg r => if lin3xp7_fastgen.q_xp7_reg_highGoneT n0 z r then true else if lin3xp1_fastgen.q_xp1_reg_oneAnyR n0 z r then true else lin3xp0_fast.allR6q n0 z t
 | _ => lin3xp0_fast.allR6q n0 z t end.
Theorem allR7_eq n0 z t : allR7q n0 z t=allR7 n0 z t.
Proof.
 change (allR7 n0 z t) with (lin3xp7_reg.goneOver (lin3xp1_reg.oneAnyOver lin3xp0_reg.allR6) n0 z t). unfold allR7q,lin3xp7_reg.goneOver,lin3xp1_reg.oneAnyOver.
 destruct t as [r|r|r];rewrite ?lin3xp7_fastgen.q_xp7_reg_highGoneT_ok,?lin3xp1_fastgen.q_xp1_reg_oneAnyR_ok,?lin3xp0_fast.allR6_eq;reflexivity.
Qed.
Theorem allR7_by n0 z t : allR7q n0 z t=true -> allR7 n0 z t=true. Proof. rewrite allR7_eq. exact (fun H=>H). Qed.
