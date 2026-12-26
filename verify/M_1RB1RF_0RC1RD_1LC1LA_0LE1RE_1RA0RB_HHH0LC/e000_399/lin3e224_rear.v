From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e222_values lin3e222_pair lin3e16_turn lin3e223_place lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma exact_rear ka i t X : (3<=ka)%nat -> gates ka i t ->
 3*p4 (upperP ka)<=Z.of_N X ->
 let g:=cycleRear ka i t (lowerGap ka i t X) in
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K H U g.
 destruct (three_rem _ _ _ K H) as (B & _).
 destruct H as ((E & _) & M & _).
 assert (Q:(S (sizeM ka)<=upperP ka)%nat).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (lower_room _ _ _ _ K E U) as (_ & L & _).
 destruct (ample_guard _ _ _ _ _ K M Q L) as (O & Y).
 destruct (gap_child ka (upperP ka) g K Q Y) as (_ & Z0 & _). rewrite Z0.
 set (W:=lowerGap ka i t X) in *.
 assert (W0:Z.of_nat W=Z.of_N X-2-4-KKv ka+4*remT ka i (2+t)-UKKv ka).
 { rewrite (KR_K ka K),(UK_K ka K). pose proof (compare_p4 1 (upperP ka) ltac:(unfold upperP,Pnx;lia)).
   change (4<=p4 (upperP ka)) in H. unfold W,lowerGap in L |- *. clear - L H. lia. }
 unfold overOK in O. change (signedM ka (i+2) (S (2+t)) W+Z.of_nat (cOv (sizeM ka))<=0) in O.
 assert (V:Z.of_nat g= -signedM ka (i+2) (S (2+t)) W-Z.of_nat (cOv (sizeM ka))).
 { unfold g,cycleRear,residueM,remain. clear - O. lia. }
 rewrite V. unfold signedM,billM,lin3e212_merge.debit. rewrite W0,B.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)).
 unfold outputGap. rewrite (cOvK_4 ka K),(cOvPE_K ka K). lia.
Qed.
Definition carryData ka i t s m :=
 childNumbers ka (i+6) (S (S (2+t))) (produced ka i t) s m.
Lemma carry_data ka i t s m :
 (3<=ka)%nat -> gates ka i t -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K H C x X.
 destruct (normalized_child _ _ _ K H) as (P & M).
 destruct H as (A & B & D & E).
 pose proof (next_test _ _ _ K A B D E) as O.
 destruct (upper_token _ _ _ _ _ _ K O C) as (L & V).
 rewrite P,M in V. split;[exact L|]. split;[exact V|].
 destruct C as (U & T & _). unfold x. rewrite (bOf_psi _ _ U),<-P,<-T.
 unfold above,childWidth. lia.
Qed.
Theorem countdown_balance ka i t j d s m u v :
 (3<=ka)%nat -> gates ka i t -> gates ka j d ->
 carryData ka i t s m -> carryData ka j d u v ->
 Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)).
Proof.
 intros K H J A B.
 destruct (carry_data _ _ _ _ _ K H A) as (L & X & _).
 destruct (carry_data _ _ _ _ _ K J B) as (_ & _ & U).
 pose proof (affine_balance ka _ (remT ka j (2+d)) _ K X) as R.
 unfold newGap,upperReturn. rewrite (exact_rear _ _ _ _ K J L).
 clear - U R. lia.
Qed.
