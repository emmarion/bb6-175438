(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e12_ret e115_to_e362_gate e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry
 e26_to_e485_digits e27_to_xv8_fall e30_to_e40_chk e33_to_e115_p10 e84_to_zq_form e89_to_e701_range m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e703_open.
Import lin3e35_kap lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_full lin3e222_values
 lin3e222_pair lin3e223_cycle lin3e32_scal lin3e224_balance lin3e703_bound.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition baseGates ka i t :=
 mergeOK ka i t /\ mergeOK ka (i+2) (S t) /\ enables ka (i+4) (S t).
Definition carryGates ka i t :=
 baseGates ka i t /\ childOK ka (i+6) (S (S (2+t))) (produced ka i t).
Lemma ordinary_gates ka i t : 3<=ka -> gates ka i t -> carryGates ka i t.
Proof.
 intros K (A & B & C & D). exact (conj (conj A (conj B C)) (next_test _ _ _ K A B C D)).
Qed.
Lemma extended_gates ka i t :
 3<=ka -> baseGates ka i t ->
 (12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (2+S (S t))<=20*4^Z.of_nat (PK ka))%Z ->
 carryGates ka i t.
Proof.
 intros K A D. split;[exact A|].
 destruct A as (((_ & C) & V & _) & (M & _) & H).
 exact (extended_test ka i (2+t) _ K ltac:(lia) V C D (computed_gap ka i t K M H)).
Qed.
Local Open Scope Z_scope.
Lemma base_rem ka i t : (3<=ka)%nat -> baseGates ka i t ->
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
Lemma base_child ka i t :
 (3<=ka)%nat -> baseGates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\
 childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof.
 intros K H j x w. destruct (base_rem _ _ _ K H) as (B & C & D).
 destruct H as (_ & (T & _) & U).
 pose proof (computed_gap _ _ _ K T U) as W. unfold cycleGap in W.
 fold j w x in W,B,C,D. rewrite B,C in W.
 unfold childPsi15,childMass3,psiIn,gainM. rewrite W,D.
 split;[reflexivity|]. unfold outputMass,deltaIn,childWidth. rewrite (Z.sub_sub_distr _ (AvK ka*childR ka x+PEK ka)). reflexivity.
Qed.
End lin3e703_open.

Module lin3e703_balance.
Import lin3e35_cst lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e16_turn lin3e223_place
 lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e224_rear lin3e703_open lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma base_rear ka i t X : (3<=ka)%nat -> baseGates ka i t ->
 3*p4 (upperP ka)<=Z.of_N X ->
 let g:=cycleRear ka i t (lowerGap ka i t X) in
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K H U g.
 destruct (base_rem _ _ _ K H) as (B & _).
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
Lemma base_data ka i t s m :
 (3<=ka)%nat -> carryGates ka i t -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K (H & O) C x X.
 destruct (base_child _ _ _ K H) as (P & M).
 destruct (upper_token _ _ _ _ _ _ K O C) as (L & V).
 rewrite P,M in V. split;[exact L|]. split;[exact V|].
 destruct C as (U & T & _). unfold x. rewrite (bOf_psi _ _ U),<-P,<-T.
 unfold above,childWidth. lia.
Qed.
Theorem carry_balance ka i t j d s m u v :
 (3<=ka)%nat -> carryGates ka i t -> carryGates ka j d ->
 carryData ka i t s m -> carryData ka j d u v ->
 Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)).
Proof.
 intros K H J A B.
 destruct (base_data _ _ _ _ _ K H A) as (L & X & _).
 destruct (base_data _ _ _ _ _ K J B) as (_ & _ & U).
 pose proof (affine_balance ka _ (remT ka j (2+d)) _ K X) as R.
 unfold newGap,upperReturn. rewrite (base_rear _ _ _ _ K (proj1 J) L).
 clear - U R. lia.
Qed.
End lin3e703_balance.
