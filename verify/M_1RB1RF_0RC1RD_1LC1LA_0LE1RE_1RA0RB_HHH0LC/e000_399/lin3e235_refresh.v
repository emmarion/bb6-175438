From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e223_cycle lin3e38_fin lin3e34_tr lin3e27_inv lin3e227_relay lin3e228_capacity lin3e38_up lin3e228_free lin3e229_facts lin3e11_inv lin3e235_gaps.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem refresh_ok ka i t st a :
 let d:=balanceAt ka i t in
 let st':=refresh ka d (rsOf st) a in
 (3<=ka)%nat -> gates ka i t -> checkAt ka (nextEight i) (twoExtra t) ->
 Aligned ka i t st -> fits ka d st ->
 B0of (upperP ka) (M2K ka)<=Z.of_N (a-2) ->
 Aligned ka (nextEight i) (twoExtra t) st' /\
 length (rsOf st')=length (rsOf st) /\ hasSpace st'.
Proof.
 intros d st' K G C [[T _] H] F B.
 pose proof (lvk2_K ka K) as A. fold (upperP ka) in A.
 pose proof (cross_core _ _ _ _ _ _ _ _ _ _ A (rsOf st) d 4096%N T H
   (capSb_ok _ _ _ _ _ F) (N.le_refl _)) as P.
 cbv zeta in P. rewrite <- (newLv_eq _ _ eq_refl) in P.
 destruct P as (_ & V & L & _ & _ & _ & _ & _ & _ & tl & E).
 split.
 - apply (align_next _ _ _ _ K G C).
   + split;[|exact B]. unfold st',refresh. cbn [fst].
     rewrite removelast_firstn_len. apply TrGL_firstn. exact V.
   + unfold st',refresh. cbn [rsOf fst]. rewrite E. apply hd_removelast.
 - split;[|exact I]. unfold st',refresh. cbn [rsOf fst]. rewrite removelast_length,L. lia.
Qed.
