From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e92_inv lin3e134_tok lin3e134_inst lin3e707_guard lin3e707_cost lin3e707_token lin3e707_train lin3e709_stage.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e709_old lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition atGap k (f:bool) q :=
 if f then snug k K1 0 q 1 else snug k KE 1 q 1.
Theorem final_train k f q s x y z :
 3<=k -> 64<=q -> q+3<=ceiling k ->
 Forall (broad k) [x;y;z] -> rN z=1 -> leaving k f q s ->
 exists d,vtrain s [x;y;z]=Some d /\ atGap k f (q+3-(if f then 1 else 0)) d.
Proof.
 intros K Q C B R L. inversion B as [|? ? X YZ];subst.
 inversion YZ as [|? ? Y ZZ];subst. inversion ZZ as [|? ? Z _];subst.
 destruct f;cbn [leaving atGap] in *.
 - destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold ceiling in C;lia)).
   destruct X as (U & V).
   destruct (safe_unwrap (p4 (PK k)) 1 q s x ltac:(lia) Q L ltac:(lia) V) as (a & E & F).
   change (snug k K1 0 q (4+rN x mod 2) a) in F.
   destruct (broad_train k K1 0 [y] z K ltac:(discriminate) ltac:(auto) Z q _ _ Q
     ltac:(cbn [length];lia) F) as (d & J & T).
   cbn [length] in T. rewrite R in T.
   exists d. replace (q+3-1) with (q+1+1) by lia.
   split;[cbn [vtrain];rewrite E;exact J|exact T].
 - destruct (broad_train k KE 1 [x;y] z K ltac:(discriminate) ltac:(auto) Z q _ _ Q
     ltac:(cbn [length];lia) L) as (d & J & T).
   cbn [length] in T. rewrite R in T.
   exists d. replace (q+3-0) with (q+2+1) by lia. exact (conj J T).
Qed.
Lemma three_res k i n :
 3<=k -> 5<=n -> expOK i (2+n) ->
 Forall (broad k) (three k i n) ->
 exists x y z,three k i n=[x;y;z] /\ rN z=1.
Proof.
 intros K N E B. unfold three in *. cbn [seq map] in *.
 do 3 eexists. split;[reflexivity|].
 set (j:=S (S (n-1))) in *.
 assert (T:broad k (mark k i j)) by (rewrite Forall_forall in B;apply B;now right;right;left).
 destruct T as (D & _). pose proof (large_scale k K).
 pose proof (gap_m4a k i j ltac:(unfold j;lia) ltac:(unfold expZ,expOK,j in *;lia)).
 unfold rN,mark in *. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. assumption.
Qed.
