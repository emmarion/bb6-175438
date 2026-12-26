From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e228_capacity lin3e224_cross lin3e371_drain lin3e371_contact lin3e371_end lin3e231_size lin3e214_end lin3e213_train lin3e213_contact lin3e225_short lin3e224_guard lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma end_limit q z D B :
 (10<=z)%nat -> (z+5<=q<=2*z)%nat ->
 p4 q<=2*D -> Z.of_nat B<=256*p4 q ->
 endToken q z D B<=16*p4 (endHeight q z).
Proof.
 intros L Scale H M.
 pose proof (base_range q).
 pose proof (compare_p4 (S (S (S z))) q ltac:(lia)) as U. rewrite !fourS in U.
 pose proof (scale_square z L) as X.
 assert (A:1000<=p4 z) by nia.
 assert (Pos:0<=trainOut q z D).
 { unfold trainOut. pose proof (trv_formula z (value q D)). unfold value in *. nia. }
 pose proof (lin3e213_train.mass_formula z).
 assert (K:1000*p4 q<=p4 (z+q)).
 { rewrite p4plus. apply Z.mul_le_mono_nonneg_r;lia. }
 unfold endToken,endHeight,endValue,dvValue. rewrite !fourS. lia.
Qed.
Lemma price_limit ka i t z y f :
 (3<=ka)%nat -> smallTrain ka z y f -> checkAt ka i t ->
 let b:=balanceAt ka i t in
 endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y)<=16*p4 (throughD ka z).
Proof.
 intros K (Z0 & Q & Low & Cap & _) (A & M & E) b.
 pose proof (upper_guard ka i t K A M E) as Guard.
 assert (Y:(4<=y)%nat).
 { pose proof (compare_p4 3 z ltac:(lia)) as B. change (64<=p4 z) in B. lia. }
 pose proof (short_train ka z b y K (proj1 Q) Guard Y Cap) as (D & _).
 exact (end_limit _ _ _ _ Z0 Q D (incoming_limit ka b y K Guard
    ltac:(pose proof (compare_p4 z (qHigh ka) ltac:(lia));lia))).
Qed.
