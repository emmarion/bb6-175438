From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3w_episodes.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry lin3e216_room lin3e92_crossz lin3e83_law lin3e12_place lin3s3_ret lin3e92_inv lin3e89_climb lin3e9_unit lin3e9_inv lin3e221_blocks lin3e221_place lin3e223_place lin3e223_token lin3e227_hidden lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem place_hidden ka nn b t X l r Ke W0 r0 :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0 = [S0]^^(N.to_nat (X-2)) *> r ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', lin3w_wipe.CHr (two_more ka b l)
  (Ke ++ btoks (blocks ka (i4K ka b) t)) W0 r0 -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l r c'.
Proof.
 intros K F J A E U HK HW R i w.
 destruct (lower_room _ _ _ _ K E U) as (X0 & W & G).
 pose proof (floor_out _ _ _ _ K F J E) as T.
 destruct (cross_hidden ka nn b t l r (X-2) Ke W0 r0 HK HW R K F J A E ltac:(lia))
    as (Y & S1 & B & D & P). fold i in Y,S1,B,D,P.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 destruct E as (H & _).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia)) as V.
 fold z p in V. fold i in W,G. fold w in W,G.
 assert (Pl:placeB p s (X-2-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. fold p.
   pose proof (KR_K ka K) as M. fold p in M. clear - D V M G X0. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (blocks ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as Run.
 rewrite dts_train in Run by (unfold p,PK;lia).
 split;[exact W|]. exists (walking ka (b+2) (S t) (Placed w) l r).
 split.
 - eapply progress_trans;[exact P|].
   unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
   unfold walkS,trainS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
   replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
      by (clear - B V;lia). exact Run.
 - split;[exact T|]. split;[|reflexivity].
   change (4100<=w).
   pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
   change (4096<=p4 (upperP ka))%Z in O. clear - W O. lia.
Qed.
