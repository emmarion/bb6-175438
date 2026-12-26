From BusyCoq Require BB62 Helper.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_asc lin3e9_ret lin3e25_body lin3r_round lin3c9_glue lin3e9_inv.
Import ListNotations.
Local Open Scope nat_scope.
Definition leaveRows l Bs Us y r :=
 lin3w_wipe.CHr (ls (ls l (btoks Bs)) (btoks Us)) [2;y] [Tp] r.
Lemma exit_rows y l Bs Us r : Fin r ->
 exists Rt R0, mk6 *> r=den Rt 0inf /\
 gapsR [N.of_nat y] ([S0]^^(N.to_nat (2-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (N.of_nat y-2)) *> den Rt 0inf /\
 leaveRows l Bs Us y r=Walk l ([N.of_nat y]++Us++Bs) 2 R0.
Proof.
 intro H.
 assert (B:Fin (mk6 *> r)) by (apply Fin_app;exact H).
 destruct B as (Rt & U). destruct H as (R0 & V).
 exists Rt,R0. split;[exact U|]. split.
 - rewrite <-U,<-V. reflexivity.
 - unfold leaveRows,Walk,lin3w_wipe.CHr. rewrite <-V,!btoks_app,!lin3c9_glue.ls_app.
   change (btoks [N.of_nat y]) with [2;N.to_nat (N.of_nat y)].
   rewrite Nat2N.id. reflexivity.
Qed.
