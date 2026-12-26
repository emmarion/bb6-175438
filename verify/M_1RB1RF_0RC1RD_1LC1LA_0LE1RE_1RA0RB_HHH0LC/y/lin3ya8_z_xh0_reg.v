(* lin3ya8_z_xh0_reg: lin3xh0_reg over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xh0_reg lin3ya0_z_xh0_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Ltac into H := unfold newR,newK;repeat (first [rewrite H;reflexivity|match goal with |- (if ?b then true else _)=true => destruct b;[reflexivity|] end|exact H]).
End WidthS.
