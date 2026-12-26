From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e230_cost lin3e233_mark lin3e288_reserve lin3e297_saved lin3e371_end lin3e42_fast lin3e508_dist lin3e521_scale lin3e560_gap lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e230_cost lin3e288_reserve lin3e42_fast lin3e213_train.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e508_dist lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e20_zone lin3e521_scale lin3e233_mark lin3e508_dist lin3e297_saved lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e297_saved lin3e560_gap lin3e371_end lin3e521_scale lin3e233_mark lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma short_fit P p :
 spacing P p -> scales3 (S (Pnx P)) (dbHeight P p-2).
Proof. unfold spacing,scales3,dbHeight,endHeight,PEof,Pnx. lia. Qed.
Lemma low_contact P p y a b :
 let q:=S (Pnx P) in let A:=thirdGap P (save P (N.of_nat (y-2)) a b) in
 RegA P -> spacing P p -> strongPrice (dbHeight P p) y ->
 (0<=a<=4^Z.of_nat P)%Z -> (0<=b /\ 4*b<=4^Z.of_nat P)%Z ->
 (0<=A /\ 2*A<p4 q)%Z.
Proof.
 intros q A R S0 [Y U] [L D] [B E].
 destruct (proj1 (db_scale P p S0)) as [H T].
 pose proof (lin3e297_saved.saved_bounds P (N.of_nat (y-2)) a b R L B E) as M.
 fold A in M.
 pose proof (quad_le (P+P+7) (S (dbHeight P p)) ltac:(lia)) as X.
 rewrite p4plus in X. change (p4 7) with 16384%Z in X.
 pose proof (quad_le P (dbHeight P p) ltac:(lia)) as W. rewrite <-p4_eq in D.
 pose proof (quad_le (dbHeight P p+4) q ltac:(unfold q;lia)) as Q.
 rewrite p4plus in Q. change (p4 4) with 256%Z in Q.
 pose proof (four_pos (P+P)). pose proof (four_pos (dbHeight P p)). lia.
Qed.
