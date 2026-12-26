From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e27_inv lin3e34_tr lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e228_free lin3e236_deposit lin3e238_guard lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e40_lvg lin3e38_lvl lin3e244_cap lin3e245_last lin3e250_gaps lin3e38_up.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem reset3_ok ka d st a :
 let st':=reset3 ka d (rsOf st) a in
 3<=ka -> aligned3 ka d st -> fits3 ka d st -> allows3 ka (scG lam3 (kap3K ka) d) ->
 (B0of (front3 ka) (M3K ka)<=Z.of_N (a-2))%Z ->
 aligned3 ka (scG lam3 (kap3K ka) d) st' /\
 length (rsOf st')=length (rsOf st) /\ hasSpace st'.
Proof.
 intros st' K [[T _] H] F N B.
 pose proof (lvg3_K ka K) as A. change (PL ka 2) with (front3 ka) in A.
 pose proof (crossG_core _ _ _ _ _ _ _ _ _ _ _ A (rsOf st) d 4096%N T H
   F (N.le_refl _)) as P.
 cbv zeta in P. rewrite <- (newLv_eq _ _ eq_refl) in P.
 destruct P as (_ & V & L & _ & _ & _ & _ & _ & _ & tl & E).
 split.
 - apply (align3 _ _ _ N).
   + split;[|exact B]. unfold st',reset3. cbn [fst].
     rewrite removelast_firstn_len. apply TrGL_firstn. exact V.
   + unfold st',reset3. cbn [rsOf fst]. rewrite E. apply hd_removelast.
 - split;[|exact I]. unfold st',reset3. cbn [rsOf fst]. rewrite removelast_length,L. lia.
Qed.
