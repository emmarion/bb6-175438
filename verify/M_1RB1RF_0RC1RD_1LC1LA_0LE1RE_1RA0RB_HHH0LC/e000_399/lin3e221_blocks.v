From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_resK lin3e115_entry lin3e89_tokj lin3e92_crossz lin3e83_law lin3e115_e2.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition values ka i t := tok1 ka i :: map (tokJ ka i) (seq 2 t).
Definition blocks ka i t := rev (map Z.to_N (values ka i t)).
Definition enables ka i t :=
 valOK ka i (2+t) /\ (capK ka <= tokJ ka i (2+t))%Z.
Definition token_floor ka i t :=
 (6<=tok1 ka i)%Z /\ forall j, 2<=j<=1+t -> (capK ka<=tokJ ka i j)%Z.
Lemma more_block ka i t :
 blocks ka i (S t)=Z.to_N (tokJ ka i (2+t))::blocks ka i t.
Proof.
 unfold blocks. replace (values ka i (S t)) with (values ka i t++[tokJ ka i (2+t)]) by (unfold values; rewrite seq_S,map_app; reflexivity).
 rewrite map_app,rev_app_distr. cbn [map rev app]. reflexivity.
Qed.
Lemma generated_blocks ka i t Bs y :
 map Z.of_N (rev Bs)++[Z.of_N y]=values ka i t ->
 y::Bs=blocks ka i t.
Proof.
 intro D. unfold blocks. rewrite <-D,map_app,map_map.
 replace (map (fun x => Z.to_N (Z.of_N x)) (rev Bs)) with (rev Bs).
 - rewrite rev_app_distr,rev_involutive. cbn [rev map app]. rewrite N2Z.id. reflexivity.
 - symmetry. rewrite <- (map_id (rev Bs)) at 2. apply map_ext. intro x. apply N2Z.id.
Qed.
Lemma decode_blocks ka i t : 3<=ka -> token_floor ka i t ->
 let X:=Z.to_N (tok1 ka i) in
 let Xs:=map Z.to_N (map (tokJ ka i) (seq 2 t)) in
 Forall (fun x=>(2<=x)%N) (X::Xs) /\ Z.of_N X=tok1 ka i /\
 map Z.of_N Xs=map (tokJ ka i) (seq 2 t).
Proof.
 intros K (A & T) X Xs. pose proof (capK_big ka K) as LB.
 assert (L:forall z, In z (map (tokJ ka i) (seq 2 t)) -> (4098<=z)%Z).
 { intros z H. apply in_map_iff in H as (j & <- & I). apply in_seq in I.
   specialize (T j ltac:(lia)). lia. }
 split.
 - constructor;[unfold X;lia|]. apply Forall_forall. intros x H.
   apply in_map_iff in H as (z & <- & H). specialize (L _ H). lia.
 - split;[unfold X;lia|]. unfold Xs. rewrite map_map.
   rewrite <- (map_id (map (tokJ ka i) (seq 2 t))) at 2.
   apply map_ext_in. intros x H. specialize (L _ H). lia.
Qed.
Lemma enable_down ka i t j :
 3<=ka -> enables ka i t -> 2<=j<=2+t ->
 valOK ka i j /\ (capK ka<=tokJ ka i j)%Z.
Proof.
 intros K (V & C) H.
 pose proof (valOK_i ka K i (2+t) ltac:(lia) V).
 pose proof (tokJ_anti ka i j (2+t) ltac:(lia) ltac:(lia) ltac:(lia)).
 split;[unfold valOK in *;lia|lia].
Qed.
Lemma floor_out ka nn b t : 3<=ka -> fitsK ka nn -> b+4<=nn ->
 enables ka (i6K ka b) t -> token_floor ka (i6K ka b) (S t).
Proof.
 intros K F J V. split.
 - pose proof (tok1_ge ka nn K F (b+2) ltac:(lia)). unfold i6K. lia.
 - intros j H. apply (proj2 (enable_down _ _ _ j K V ltac:(lia))).
Qed.
