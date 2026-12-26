From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e11_inv lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e259_shape lin3e227_relay lin3e221_loop lin3e259_block lin3e283_live lin3e257_measured lin3e323_land lin3e263_age lin3e283_age lin3e283_scheme lin3e323_base.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition leftover d j xs Rt := trailRuns (gapsOf (dP d) (skipn j xs)) Rt.
Definition rest_row P (st:lst) Rt :=
 let '(_,G,x,y):=st in trailRuns [G] (runsA P x (runsB P y Rt)).
Lemma rest_row_ok P st Rt :
 denZ P [lvOf P st] Rt=den (trailRuns (gapsOf P (rsOf st)) (rest_row P st Rt)) 0inf.
Proof.
 destruct st as [[[xs G] x] y]. unfold denZ. cbn [lvOf runsZ rsOf fst].
 rewrite split_trail. reflexivity.
Qed.
Definition Keep n N l v A Q (b:nat->nat) (T:nat->list run->Prop) c :=
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 exists xs Rt, length xs=b Q /\ valid_writes d xs /\ Firstd d r xs /\
 T Q (leftover d (b (Q+1)) xs Rt) /\
 Relay n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l
    (den (trailRuns (gapsOf (dP d) xs) Rt) 0inf) c.
Theorem keep_root n N l Rt v A z Q top c (b:nat->nat) (T0:nat->list run->Prop) :
 let ka:=level n in let d:=lowD ka v in
 b Q=countAt (source z) Q ->
 T0 Q (leftover d (b (Q+1)) (rsOf (hd ([],0%N,None,None) (rows_at [d] z Q (currentR ka A Q) top)))
   (rest_row (dP d) (hd ([],0%N,None,None) (rows_at [d] z Q (currentR ka A Q) top)) Rt)) ->
 DatedInv n N l Rt [d] A z Q top c ->
 Keep n N l v A Q b T0 c.
Proof.
 intros ka d Z0 Tail [X [T [F R]]].
 change (currentR ka A Q) with (currentR (level n) A Q) in Tail. destruct (rows_at [d] z Q (currentR (level n) A Q) top) as [|st t];[contradiction|].
 pose proof (proj2 (proj2 (proj1 X))) as M. rewrite marker_brief in M.
 pose proof (rest_row_ok (dP d) st Rt) as E.
 change (Relay n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l (denZ (dP d) [lvOf (dP d) st] Rt) c) in R.
 rewrite E in R.
 exists (rsOf st),(rest_row (dP d) st Rt). rewrite Z0. refine (conj M (conj _ (conj (proj2 F) (conj Tail R)))).
 destruct (proj1 (proj1 T)) as (U & B & G & P).
 destruct (bottom_ledger ka v ltac:(unfold ka,level;lia)) as (_ & _ & L & _).
 refine (conj U (conj _ (conj G P))).
 eapply Forall_impl;[|exact B]. intros x H. cbv beta in H. exact (conj (proj1 H) (Z.le_trans _ _ _ (proj2 H) L)).
Qed.
