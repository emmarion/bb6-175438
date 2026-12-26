From L3 Require lin3e221_loop lin3e259_block lin3e263_age lin3e283_age lin3e283_scheme lin3e287_test lin3e374_dates lin3e389_date lin3e390_depth lin3e414_grow lin3e419_grow lin3e419_tune.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e283_age lin3e283_scheme lin3e287_test lin3e390_depth lin3e389_date lin3e374_dates lin3e263_age lin3e414_grow lin3e259_block lin3e419_grow lin3e419_tune.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fourMode := Stamp (established 24 2 0) 1 1.
Lemma change_origin irr A Q :
 pairsB irr A (Q+32)=pairsB irr (A+16) Q /\
 indexB irr A (Q+32)=indexB irr (A+16) Q /\
 waitB irr A (Q+32)=waitB irr (A+16) Q.
Proof. unfold pairsB,indexB,waitB,indexAt,waitingAt,pairsAt. lia. Qed.
Lemma move_dates d f g e ss top :
 extended_dates 2 [d;f;g;e] ss highMode 176 top ->
 scheduled [d;f;g;e] ss fourMode 144 top.
Proof.
 intro X. destruct ss as [|s [|t [|u [|v rest]]]];cbn [extended_dates scheduled] in X;try tauto.
 exact X.
Qed.
Local Opaque lin3e41_tow.TInv lin3e227_relay.balanceAt rows_at.
Theorem rebase_four n irr l R w top c :
 let ka:=level n in let D:=payTable ka w in
 extended_both 2 n irr l R (descriptors 2 D++[D 3]) 8 highMode 176 top c ->
 DatedBoth n irr l R (descriptors 3 D) 24 fourMode 144 top c.
Proof.
 intros ka D (ss & X & U).
 destruct (change_origin irr 8 144) as (P & I & W).
 change (144+32) with 176 in P,I,W. rewrite P,I,W in U.
 refine (enter_both n irr l R (ka+5) (ka+6) 3 (row_tail 3 D) ss
   24 fourMode 144 top c (four_ready ka w ltac:(unfold ka,level;lia)) _ U).
 exact (move_dates (D 0) (D 1) (D 2) (D 3) ss top X).
Qed.
