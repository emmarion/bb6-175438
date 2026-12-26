From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e115_entry lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e220_choice lin3e115_p10 lin3e26_step lin3e28_cert lin3e38_l1c lin3e35_hcr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition childTest ka i j w :=
 AvK ka*remT ka i j+PEK ka-(Z.of_nat w-4)+PE8K ka.
Definition childOK ka i j w :=
 let Y:=childTest ka i j w in
 0<=Y /\ 2*Y<=m5K ka /\
 winC (2*S (PK ka)+2) (ka+4) (ka+4) 0 (Z.to_N Y mod 4^N.of_nat (S (ka+4)))=true.
Definition childWidth ka := (2*PK ka+3)%nat.
Lemma width_eq ka :
 sizeM ka=S (childWidth ka) /\ sizeM ka=(2*S (PK ka)+2)%nat.
Proof. unfold sizeM,PEof,childWidth. lia. Qed.
Lemma child_short ka i j w : (3<=ka)%nat ->
 signedM ka i j w=childTest ka i j w+6*Z.of_nat (PK ka)+12.
Proof.
 intro K. unfold signedM,billM,childTest,lin3e212_merge.debit.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)),(psiE0_K ka K). lia.
Qed.
Definition cycleGap ka i j :=
 (AvK ka+1)*remT ka (i+2) (S j)+OGK ka-4-KKv ka+
   4*remT ka (i+4) (S j)-UKKv ka.
Theorem next_child_test ka i j w :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 bandR ka (i+6) (S (S j))=true ->
 Z.of_nat w=cycleGap ka i j ->
 childOK ka (i+6) (S (S j)) w.
Proof.
 intros K J V C H W. unfold cycleGap in W.
 assert (E:expOK i j) by (unfold expOK,valOKh in *;lia).
 destruct (remT_range ka K i j J E C) as (U & _).
 set (x:=remT ka i j) in *.
 assert (T:0<=x) by lia.
 set (cr:=crK ka).
 assert (A:remT ka (i+2) (S j)=reOf cr x) by (symmetry;apply (remT_re ka K i j J E)).
 assert (B:remT ka (i+4) (S j)=reOf cr (256*x+cr)).
 { replace (i+4)%nat with (i+2+2)%nat by lia. unfold cr,x.
   rewrite (remT_f ka K i j J E). symmetry. apply (remT_re ka K);[exact J|unfold expOK in *;lia]. }
 assert (L:remT ka (i+6) (S (S j))=reOf cr (remT ka (i+4) (S j))).
 { replace (i+6)%nat with (i+4+2)%nat by lia.
   symmetry. apply (remT_re ka K);[lia|unfold expOK in *;lia]. }
 assert (Y:childTest ka (i+6) (S (S j)) w=YzFK ka x).
 { unfold childTest. rewrite W,L,B,A. reflexivity. }
 unfold bandR in H. apply Z.leb_le in H. rewrite L,B in H.
 unfold childOK. cbv zeta. rewrite Y.
 pose proof (Yz0_K ka K x T) as N0.
 split;[exact N0|]. split;[exact (Yz5_K ka K x T H)|].
 rewrite <-Y. unfold childTest. rewrite W,L.
 apply (yz1_win ka K).
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - rewrite <-Y in N0. unfold childTest in N0. rewrite W,L in N0. exact N0.
Qed.
