(* lin3ya0_z_xn0_fastw: lin3xn0_fastw, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import Arith List ZArith.
From L3 Require lin3xm2_reg lin3ya0_z_xm2_reg lin3xm2_fast lin3ya0_z_xm2_fast lin3xn0_fast lin3ya0_z_xn0_fast.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3ya0_z_xh0_reg lin3xn0_reg lin3ya0_z_xn0_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xn0_fastw.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR4q (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if lin3ya0_z_xn0_fast.q_xn0_reg_leanF n0 z r then true else lin3ya0_z_xm2_fast.allR3q n0 z t | _ => lin3ya0_z_xm2_fast.allR3q n0 z t end.
Theorem allR4_eq n0 z t : allR4q n0 z t=allR4 n0 z t.
Proof. unfold allR4q,allR4,leanOver. destruct t as [r|r|r];rewrite ?lin3ya0_z_xn0_fast.q_xn0_reg_leanF_ok,?lin3ya0_z_xm2_fast.allR3_eq;reflexivity. Qed.
End WidthS.
