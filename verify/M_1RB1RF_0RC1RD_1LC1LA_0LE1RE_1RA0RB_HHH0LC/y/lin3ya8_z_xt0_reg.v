(* lin3ya8_z_xt0_reg: lin3xt0_reg over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xe2_reg lin3e668_law lin3e671_law lin3e699_guard lin3f27_link lin3xe2_reg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num.
From L3 Require Import lin3xs4_reg lin3ya3_z_xs4_reg lin3ya8_z_xs4_reg lin3xt0_rows lin3ya8_z_xt0_rows.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt0_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation F1 := lin3f27_link.F1.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Definition tailTT (k z:nat) (X U2:Z) (f2:lin3f27_link.front) (rows:list (Z*tkind)) : bool := match rows with nil => false | (U3,k3)::us =>
 let M4:=((U3-9)/4)%Z in let vs:=fillT (S z) M4 us in let M3:=((U2-9)/4)%Z in let f3:=nextT f2 U3 M3 k3 in let tb:=table k X (3+z) in
 (9<=?U2)%Z &&& thirdTT k X U3 M3 k3 (getE k X tb 1) &&& lin3xe2_reg.endT f3 (upFT f3 M4 vs) &&& upTT k X (getE k X tb) 0 M4 vs end.
Lemma upTT_ext k X tb tb' : (forall j,tb j=tb' j) -> forall us i M,upTT k X tb i M us=upTT k X tb' i M us.
Proof. intros E us. induction us as [|[U kd] us IH];intros i M;[reflexivity|]. cbn [upTT]. rewrite E,IH. reflexivity. Qed.
End WidthS.
