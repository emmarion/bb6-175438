(* lin3ya0_z_xo1_fast: lin3xo1_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import Arith List ZArith.
From L3 Require lin3xm8_reg lin3ya0_z_xm8_reg lin3xm8_fastgen lin3ya0_z_xm8_fastgen lin3xn0_reg lin3ya0_z_xn0_reg lin3xn0_fastw lin3ya0_z_xn0_fastw.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3ya0_z_xh0_reg lin3xo1_reg lin3ya0_z_xo1_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xo1_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR5q (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if lin3ya0_z_xm8_fastgen.q_xm8_reg_twoLeanR n0 z r then true else lin3ya0_z_xn0_fastw.allR4q n0 z t | _ => lin3ya0_z_xn0_fastw.allR4q n0 z t end.
Theorem allR5_eq n0 z t : allR5q n0 z t=allR5 n0 z t.
Proof. unfold allR5q,allR5,lin3ya0_z_xm8_reg.twoLeanOver. destruct t as [r|r|r];rewrite ?lin3ya0_z_xm8_fastgen.q_xm8_reg_twoLeanR_ok,?lin3ya0_z_xn0_fastw.allR4_eq;reflexivity. Qed.
End WidthS.
