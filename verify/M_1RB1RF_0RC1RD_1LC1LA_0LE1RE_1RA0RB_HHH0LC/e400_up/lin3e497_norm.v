From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e33_lean lin3e35_hcr lin3e222_guard lin3e222_child lin3e222_values lin3e222_pair lin3e32_scal lin3e224_balance lin3e494_cycle.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma three_direct ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 let j:=(2+t)%nat in let x:=remT ka i j in
 remT ka (i+2) (S j)=fullR ka x /\ remT ka (i+4) (S j)=placeR ka x /\
 remT ka (i+6) (S (S j))=childR ka x.
Proof.
 intros K H j x.
 assert (E:expOK i j) by (unfold j,expOK,valOKh in *;lia).
 assert (A:remT ka (i+2) (S j)=fullR ka x).
 { unfold fullR,x. rewrite <- reOf_val. symmetry. apply (remT_re ka K);[unfold j;lia|exact E]. }
 assert (B:remT ka (i+4) (S j)=placeR ka x).
 { replace (i+4)%nat with (i+2+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold j,expOK in *;lia).
   rewrite A. unfold placeR. reflexivity. }
 split;[exact A|]. split;[exact B|].
 replace (i+6)%nat with (i+4+2)%nat by lia.
 rewrite <- (remT_re ka K) by (unfold j,expOK in *;lia).
 rewrite B,reOf_val. unfold childR. reflexivity.
Qed.
Lemma normalized_direct ka i t :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\
 childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof.
 intros K H j x w.
 destruct (three_direct ka i t ltac:(lia) ltac:(unfold expOK;lia)) as (B & C & D).
 pose proof (placed_gap ka i t K ltac:(lia) ltac:(lia)) as W. unfold cycleGap in W.
 fold j w x in W,B,C,D. rewrite B,C in W.
 unfold childPsi15,childMass3,psiIn,gainM. rewrite W,D.
 split;[reflexivity|]. unfold outputMass,deltaIn,childWidth. rewrite (Z.sub_sub_distr _ (AvK ka*childR ka x+PEK ka)). reflexivity.
Qed.
Lemma shift_direct ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 remT ka (i+8) (2+S (S t))=T4 (crK ka) (remT ka i (2+t)).
Proof.
 intros K V.
 replace (2+t)%nat with (S t+1)%nat by lia.
 replace (2+S (S t))%nat with (S t+3)%nat by lia.
 symmetry. apply (T4_C ka K);[lia|unfold valOKh,expOK in *;lia].
Qed.
