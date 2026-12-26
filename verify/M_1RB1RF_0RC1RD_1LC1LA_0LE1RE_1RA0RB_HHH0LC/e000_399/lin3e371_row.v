From BusyCoq Require Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e216_room lin3e223_place lin3e224_cross lin3e214_end lin3e213_train lin3e359_return lin3e371_end lin3e227_above lin3e227_start lin3e227_upper lin3e227_room lin3e224_guard lin3e228_capacity lin3e228_free lin3e42_fast lin3e25_body lin3e27_inv lin3e371_drain lin3e34_tr lin3e38_fin lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma upper_space ka z y :
 (3<=ka)%nat -> (10<=z)%nat -> p4 (S (throughD ka z))<=Z.of_nat y ->
 B0of (upperP ka) (M2K ka)<=Z.of_N (N.of_nat (y-2)).
Proof.
 intros K Z0 Y.
 apply large_B0.
 - exact (regA_PL ka 1 K).
 - unfold M2K,upperP. pose proof (Z.div_mod (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)). lia.
 - set (P:=upperP ka).
   assert (Q:(S (S (S (S (S (S (P+P))))))<=S (throughD ka z))%nat).
   { unfold throughD,endHeight,qHigh,P. lia. }
   pose proof (compare_p4 _ _ Q) as H.
   rewrite !fourS,p4plus in H. rewrite fourS in Y.
   pose proof (four_pos P). nia.
Qed.
Local Open Scope nat_scope.
Lemma first_alignment ka z i t v :
 3<=ka -> 10<=z -> checkAt ka i t ->
 (p4 (S (throughD ka z))<=Z.of_nat v)%Z ->
 Aligned ka i t (startL (N.of_nat (v-2))).
Proof.
 intros K L (A & B & C) H.
 destruct (upper_guard _ _ _ K A B C) as (R & Lo & _ & V).
 split;[split;[apply TrGL_nil|exact (upper_space _ _ _ K L H)]|].
 exact (conj R (conj Lo V)).
Qed.
Definition stored e h r Rt := mk6 *> trainE e h r=den Rt 0inf.
Lemma store_train e h r v : Fin r ->
 exists Rt, stored e h r Rt /\
 forall ka, savedRear v (trainE e h r)=denZ (upperP ka) (zStart ka v) Rt.
Proof.
 intro F. assert (H:Fin (mk6 *> trainE e h r)).
 { unfold trainE. apply Fin_app. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. exact F. }
 destruct H as (Rt & E). exists Rt. split;[exact E|]. intro ka.
 change (savedRear v (trainE e h r)=denZ (upperP ka) [([N.of_nat (v-2)],None,None)] Rt).
 rewrite denZ_cons,trailR_one,Nat2N.id. unfold savedRear. rewrite E. reflexivity.
Qed.
