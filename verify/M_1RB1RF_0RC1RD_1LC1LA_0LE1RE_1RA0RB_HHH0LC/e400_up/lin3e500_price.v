From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e225_short lin3e498_band lin3e499_contact lin3e372_price lin3e371_drain lin3e371_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma incoming_band ka d y :
 (3<=ka)%nat -> highBand ka d -> Z.of_nat y<=120*p4 (qHigh ka) ->
 Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka).
Proof.
 intros K (_ & B & _) Y.
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 pose proof (EzR _ R) as A.
 rewrite (KR_R _ R),(UoN_R _ R),(KdC_R _ R) in A.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (A_big _ R) as P.
 pose proof (lvk2_K ka K) as H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 pose proof (compare_p4 (upperP ka) (qHigh ka) ltac:(unfold qHigh;lia)) as Q. rewrite !p4_eq in Q.
 unfold upperMass. cbv zeta. rewrite (KR_R _ R). rewrite p4_eq in Y |- *.
 lia.
Qed.
Theorem train_price ka z b y f :
 (6<=ka)%nat -> smallTrain ka z y f -> highBand ka b ->
 endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y)<=16*p4 (throughD ka z).
Proof.
 intros H (Z0 & Q & Low & Cap & _) Guard.
 assert (K:(3<=ka)%nat) by lia.
 assert (Y:(4<=y)%nat).
 { pose proof (compare_p4 3 z ltac:(lia)) as B. change (64<=p4 z) in B. lia. }
 pose proof (short_band ka z b y K (proj1 Q) Guard Y Cap) as (D & _).
 exact (end_limit _ _ _ _ Z0 Q D (incoming_band ka b y K Guard
    ltac:(pose proof (compare_p4 z (qHigh ka) ltac:(lia));lia))).
Qed.
