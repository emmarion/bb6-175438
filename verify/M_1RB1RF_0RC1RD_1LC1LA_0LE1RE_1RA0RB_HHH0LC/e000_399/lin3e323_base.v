From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e11_inv lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e227_relay lin3e221_loop lin3e259_block lin3e257_measured.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition RootInv n N l v A Q b c :=
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 exists xs Rt, length xs=b /\ valid_writes d xs /\ Firstd d r xs /\
 Relay n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l
    (den (trailRuns (gapsOf (dP d) xs) Rt) 0inf) c.
Lemma split_trail a b Rt :
 trailRuns (a++b) Rt=trailRuns a (trailRuns b Rt).
Proof. induction a;[reflexivity|]. cbn [app trailRuns]. rewrite IHa. reflexivity. Qed.
