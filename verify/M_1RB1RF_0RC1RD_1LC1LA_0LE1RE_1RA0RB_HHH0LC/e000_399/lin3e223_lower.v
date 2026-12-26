From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d40_hp.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry lin3e216_room lin3e83_law lin3s3_ret lin3e92_inv lin3e92_climb lin3e9_inv lin3e220_front lin3e221_blocks lin3e221_place lin3e223_place lin3e223_token lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition nextRear ka y r :=
 mk6 *> [S0]^^(6*Lp (upperP ka)) *> trainS (upperP ka) (N.of_nat y) r.
Lemma decode_old ka i t Bs :
 map Z.of_N (rev Bs)=values ka i t -> Bs=blocks ka i t.
Proof.
 intro E. unfold blocks. rewrite <-E,map_map.
 replace (map (fun x => Z.to_N (Z.of_N x)) (rev Bs)) with (rev Bs).
 - rewrite rev_involutive. reflexivity.
 - symmetry. rewrite <- (map_id (rev Bs)) at 2. apply map_ext. intro x. apply N2Z.id.
Qed.
Theorem lower_placement ka nn b t X y l r :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', upperWalk ka (two_more ka b l) (blocks ka (i4K ka b) t) X y r -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l (nextRear ka y r) c'.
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
 set (k:=6*Lp (upperP ka)).
 set (R:=trainS (upperP ka) (N.of_nat y) r).
 destruct (place_last ka nn b l [] (repeat Tp (S k)) R X1 Xs X t g w (remT ka i 2)
    K F J (Forall_nil _) eq_refl L EX EY X0 ltac:(rewrite EX;exact H) D
    (proj1 E) (proj2 E) G) as (Bs & z & Y & Z0 & Run).
 fold (i6K ka b) in Y,Z0,Run. fold i in Y,Z0,Run,W,T.
 pose proof (decode_old ka i t Bs Y) as B. subst Bs.
 assert (Q:z=Z.to_N (tokJ ka i (2+t))) by (clear - Z0;lia). subst z.
 fold w in W. split;[exact W|].
 exists (walking ka (b+2) (S t) (Placed w) l (nextRear ka y r)).
 split.
 - unfold upperWalk. fold R.
   assert (Eq:N.to_nat (N.of_nat (6*Lp (upperP ka)+2))=S (S k))
     by (clear - k;unfold k;lia).
   rewrite (walkS_chr _ _ _ _ k Eq).
   replace (X::blocks ka (i4K ka b) t) with (rev (X1::Xs++[X])).
   2:{ change (rev ((X1::Xs)++[X])=X::blocks ka (i4K ka b) t).
       rewrite rev_app_distr. reflexivity. }
   unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
   unfold walkS,trainS,nextRear. rewrite !Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
   rewrite dts_train in Run by (unfold PK;lia).
   rewrite <- (lin3d40_hp.rs_rep (6*Lp (upperP ka)) (trainS (upperP ka) (N.of_nat y) r)).
   exact Run.
 - split;[exact T|]. split;[|reflexivity].
   change (4100<=w).
   pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
   change (4096<=p4 (upperP ka))%Z in O. clear - W O. lia.
Qed.
