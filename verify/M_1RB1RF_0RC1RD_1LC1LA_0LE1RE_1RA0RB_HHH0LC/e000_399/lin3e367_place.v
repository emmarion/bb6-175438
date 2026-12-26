From BusyCoq Require Helper TM.
From L3 Require lin3w_wipe.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry lin3e216_room lin3e83_law lin3s3_ret lin3e92_inv lin3e92_climb lin3e9_inv lin3e220_front lin3e221_blocks lin3e221_place lin3e223_place lin3e223_token lin3e223_lower lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem place_return ka nn b t X l r :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', lin3w_wipe.CHr (ls (two_more ka b l) (btoks (blocks ka (i4K ka b) t))) [2;N.to_nat X] [Tp] r -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l (mk6 *> r) c'.
Proof.
 intros K F J A E U i w.
 destruct (lower_room _ _ _ _ K E U) as (X0 & W & G).
 pose proof (floor_out _ _ _ _ K F J E) as T.
 destruct (enable_down _ _ _ 2 K E ltac:(lia)) as (V & C).
 destruct (first_gap ka nn b K F J V C) as (g & H & D).
 set (X1:=Z.to_N (tok1 ka (i4K ka b))).
 set (Xs:=map Z.to_N (map (tokJ ka (i4K ka b)) (seq 2 t))).
 destruct (decode_blocks _ _ _ K A) as (L & EX & EY).
 fold X1 Xs in L,EX,EY.
 destruct (place_last ka nn b l [] [Tp] r X1 Xs X t g w (remT ka i 2)
    K F J (Forall_nil _) eq_refl L EX EY X0 ltac:(rewrite EX;exact H) D
    (proj1 E) (proj2 E) G) as (Bs & z & Y & Z0 & Run).
 fold (i6K ka b) in Y,Z0,Run. fold i in Y,Z0,Run,W,T.
 pose proof (decode_old ka i t Bs Y) as B. subst Bs.
 assert (Q:z=Z.to_N (tokJ ka i (2+t))) by (clear - Z0;lia). subst z.
 fold w in W. split;[exact W|].
 exists (walking ka (b+2) (S t) (Placed w) l (mk6 *> r)).
 split.
 - assert (Blk:rev (X1::Xs++[X])=X::blocks ka (i4K ka b) t).
   { change (rev ((X1::Xs)++[X])=X::blocks ka (i4K ka b) t).
       rewrite rev_app_distr. reflexivity. }
   rewrite Blk in Run. unfold lin3w_wipe.CHr in Run. rewrite app_nil_l in Run. cbn [btoks flat_map] in Run. rewrite ls_app3 in Run.
   unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
   unfold walkS,trainS. rewrite !Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
   rewrite dts_train in Run by (unfold PK;lia).
   exact Run.
 - split;[exact T|]. split;[|reflexivity].
   change (4100<=w).
   pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
   change (4096<=p4 (upperP ka))%Z in O. clear - W O. lia.
Qed.
