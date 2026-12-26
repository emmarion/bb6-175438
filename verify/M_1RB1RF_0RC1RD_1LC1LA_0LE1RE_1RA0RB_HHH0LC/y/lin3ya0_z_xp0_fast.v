(* lin3ya0_z_xp0_fast: lin3xp0_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import Arith List ZArith.
From L3 Require lin3xp0_reg lin3ya0_z_xp0_reg lin3xp0_fastgen lin3ya0_z_xp0_fastgen lin3xo1_reg lin3ya0_z_xo1_reg lin3xo1_fast lin3ya0_z_xo1_fast.
From L3 Require Import lin3e221_loop lin3xh0_reg lin3ya0_z_xh0_reg lin3xp0_reg lin3ya0_z_xp0_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xp0_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR6q (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if lin3ya0_z_xp0_fastgen.q_xp0_reg_threeWideR n0 z r then true else lin3ya0_z_xo1_fast.allR5q n0 z t | _ => lin3ya0_z_xo1_fast.allR5q n0 z t end.
Theorem allR6_eq n0 z t : allR6q n0 z t=allR6 n0 z t.
Proof. unfold allR6q,allR6,threeOver. destruct t as [r|r|r];rewrite ?lin3ya0_z_xp0_fastgen.q_xp0_reg_threeWideR_ok,?lin3ya0_z_xo1_fast.allR5_eq;reflexivity. Qed.
End WidthS.
