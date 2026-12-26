From L3 Require lin3e257_peak lin3e273_local lin3e390_guard lin3e392_tune lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e390_guard lin3e257_peak lin3e273_local lin3e392_tune.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window_limit cl P h c a b l M t u x i j k r top :
 let d:=mkLd cl P h c a b l M t u x 0 0 0 in
 let d':=mkLd cl P h c a b l M t u x i j k in
 payable d' r top -> (sizeTest d (r,top)<=dM d)%Z.
Proof.
 destruct top as [[[m g] f] q]. intros d d' (H & _).
 exact H.
Qed.
Lemma top_limit ka k r top :
 payable (tuned ka k) r top ->
 (sizeTest (highTable ka 2) (r,top)<=dM (highTable ka 2))%Z.
Proof. intro H. exact (window_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H). Qed.
Local Opaque lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled TInv lin3e227_relay.balanceAt lin3e369_relay.RelayAt lin3e280_gap.rebuild.
