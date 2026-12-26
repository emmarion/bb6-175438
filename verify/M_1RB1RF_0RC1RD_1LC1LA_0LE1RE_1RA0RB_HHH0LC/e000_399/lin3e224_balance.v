From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e38_cyc lin3e35_hcr lin3e222_guard lin3e222_child lin3e222_values lin3e222_pair lin3e223_cycle lin3e38_k2 lin3e32_scal.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upperSlope ka :=
 2*FFK ka*(266863875*AvK ka-1046525) - 1021*AvK ka+4.
Definition upperBase ka x :=
 4+CONK ka+267911425*x+1050633*crK ka.
Definition upperBalance ka x x' :=
 upperBase ka x+upperSlope ka*(x'-x).
Definition fullR ka x := 1021*x+4*crK ka.
Definition placeR ka x := 256*fullR ka x+crK ka.
Definition childR ka x := 1021*placeR ka x+4*crK ka.
Definition deltaIn ka x :=
 AvK ka*childR ka x+PEK ka-
 ((AvK ka+1)*fullR ka x+OGK ka-4-KKv ka+4*placeR ka x-UKKv ka-4).
Definition outputPsi ka x := CDK ka-30*FFK ka*deltaIn ka x.
Definition outputMass ka x :=
 3*((AvK ka+1)*childR ka x+OGK ka-3-deltaIn ka x)+
 2*FFK ka+12*PczK ka+55.
Definition outputGap ka x X :=
 X-2-4-KKv ka+4*x-UKKv ka-4-
 (AvK ka*fullR ka x+PEK ka-psiE0K ka)-cOvK ka-ccUK ka.
Lemma affine_balance ka x y X :
 (3<=ka)%nat ->
 15*(X-6)=outputPsi ka x+5*outputMass ka x ->
 15*upperBalance ka x y=
 15*outputGap ka y X-outputPsi ka y+15*psiO0K ka-15*uEcQK ka.
Proof.
 intros K E. replace (15*outputGap ka y X) with
  (15*(X-6)+15*outputGap ka y 6) by (unfold outputGap;lia).
 rewrite E. unfold upperBalance,upperBase,upperSlope,CONa,outputGap,outputMass,
 outputPsi,deltaIn,childR,placeR,fullR.
 rewrite (FF_Lf ka K). ring.
Qed.
Lemma three_rem ka i t : (3<=ka)%nat -> gates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in
 remT ka (i+2) (S j)=fullR ka x /\ remT ka (i+4) (S j)=placeR ka x /\
 remT ka (i+6) (S (S j))=childR ka x.
Proof.
 intros K ((_ & H & _) & _) j x.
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
Lemma normalized_child ka i t :
 (3<=ka)%nat -> gates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\
 childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof.
 intros K H j x w. destruct (three_rem _ _ _ K H) as (B & C & D).
 destruct H as (_ & (T & _) & U & _).
 pose proof (computed_gap _ _ _ K T U) as W. unfold cycleGap in W.
 fold j w x in W,B,C,D. rewrite B,C in W.
 unfold childPsi15,childMass3,psiIn,gainM. rewrite W,D.
 split;[reflexivity|]. unfold outputMass,deltaIn,childWidth. rewrite (Z.sub_sub_distr _ (AvK ka*childR ka x+PEK ka)). reflexivity.
Qed.
