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
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e16_turn lin3e223_place lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e224_rear lin3e492_prices lin3e492_band lin3e494_step lin3e494_cycle lin3e496_fund lin3e497_norm lin3e134_tok lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma direct_rear ka i t X : (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat ->
 3*p4 (upperP ka)<=Z.of_N X ->
 let g:=cycleRear ka i t (lowerGap ka i t X) in
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K0 H U g. assert (K:(3<=ka)%nat) by lia.
 destruct (three_direct ka i t K ltac:(unfold expOK;lia)) as (B & _).
 pose proof (proj2 (linear_price ka (i+2) (2+S t) K0 ltac:(lia) ltac:(lia)
    ltac:(unfold expZ;lia))) as M.
 assert (Q:(S (sizeM ka)<=upperP ka)%nat).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (lower_from_range ka i t X K0 ltac:(lia) U) as (_ & L & _).
 destruct (ample_band _ _ _ _ _ K M Q L) as (O & Y).
 destruct (gap_child ka (upperP ka) g K Q Y) as (_ & Z0 & _). rewrite Z0.
 set (W:=lowerGap ka i t X) in *.
 assert (W0:Z.of_nat W=Z.of_N X-2-4-KKv ka+4*remT ka i (2+t)-UKKv ka).
 { rewrite (KR_K ka K),(UK_K ka K). pose proof (compare_p4 1 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as H0.
   change (4<=p4 (upperP ka)) in H0. unfold W,lowerGap in L |- *. clear - L H0. lia. }
 unfold overOK in O. change (signedM ka (i+2) (S (2+t)) W+Z.of_nat (cOv (sizeM ka))<=0) in O.
 assert (V:Z.of_nat g= -signedM ka (i+2) (S (2+t)) W-Z.of_nat (cOv (sizeM ka))).
 { unfold g,cycleRear,residueM,remain. clear - O. lia. }
 rewrite V. unfold signedM,billM,lin3e212_merge.debit. rewrite W0,B.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)).
 unfold outputGap. rewrite (cOvK_4 ka K),(cOvPE_K ka K). lia.
Qed.
Lemma direct_data ka i t s m :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K0 H C x X. assert (K:(3<=ka)%nat) by lia.
 destruct (normalized_direct _ _ _ K0 H) as (P & M).
 pose proof (placed_gap ka i t K0 ltac:(lia) ltac:(lia)) as W.
 destruct (cycle_bounds ka i (2+t) _ K0 ltac:(lia) ltac:(unfold expOK;lia) ltac:(lia) W) as (_ & O).
 destruct (upper_from_bound _ _ _ _ _ _ K O C) as (L & V).
 rewrite P,M in V. split;[exact L|]. split;[exact V|].
 destruct C as (U & T & _). unfold x. rewrite (bOf_psi _ _ U),<-P,<-T.
 unfold above,childWidth. lia.
Qed.
Theorem direct_balance ka i t j d s m u v :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> (2*(2+d)+5<=j /\ j+6<=12*ka)%nat ->
 carryData ka i t s m -> carryData ka j d u v ->
 Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)).
Proof.
 intros K H J A B.
 destruct (direct_data _ _ _ _ _ K H A) as (L & X & _).
 destruct (direct_data _ _ _ _ _ K J B) as (_ & _ & U).
 pose proof (affine_balance ka _ (remT ka j (2+d)) _ ltac:(lia) X) as R.
 unfold newGap,upperReturn. rewrite (direct_rear _ _ _ _ K J L).
 clear - U R. lia.
Qed.
