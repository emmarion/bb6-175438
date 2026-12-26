From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_hist lin3e223_place lin3e38_k2 lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
From L3 Require Import lin3e502_date lin3e374_dates lin3e227_relay lin3e495_class lin3e495_res lin3e35_kap lin3e83_law lin3e92_crossz lin3e504_age lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K.
Definition lowPay ka Q w := upper_res ka (20+8*Q) (3+2*Q) w.
Definition lowK ka w := lowPay ka 1 w-lam2*lowPay ka 0 w.
Definition lowAge ka d j w :=
 Nat.iter j (fun r=>muL lam2*r+4*lowK ka w) (lowPay ka d w).
Definition sizeZ ka := 184*((p4 ka-1)/3)+48.
Lemma size_value ka : (3<=ka)%nat -> Z.of_nat (upperP ka)=sizeZ ka.
Proof.
 intro K. unfold sizeZ. rewrite p4_eq. fold (uK ka). rewrite uK_l by lia.
 unfold upperP,Pnx,PK,P0K. lia.
Qed.
Lemma due_mod ka Q w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 due ka Q mod p4 w=lowPay ka Q w.
Proof.
 intros K B. unfold due,remB,balanceAt,lowPay. destruct (dated_indices Q) as (A & F).
 replace (indexB false 2 Q) with (20+8*Q)%nat by lia.
 replace (waitB false 2 Q) with (3+2*Q)%nat by lia.
 apply upper_residue;[lia|exact B|unfold shift_exp;lia].
Qed.
Local Opaque balanceAt.
Lemma k_mod ka w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 kap2K ka mod p4 w=lowK ka w mod p4 w.
Proof.
 intros K B. unfold lowK. rewrite <-!(due_mod ka _ w K B).
 rewrite Zminus_mod_idemp_l,<-Zminus_mod_idemp_r,Zmult_mod_idemp_r,Zminus_mod_idemp_r.
 rewrite (due_step ka 0 K). f_equal. ring.
Qed.
Theorem age_mod ka d j w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 aged ka j (due ka d) mod p4 w=lowAge ka d j w mod p4 w.
Proof.
 intros K B. induction j as [|j IH].
 - change (due ka d mod p4 w=lowPay ka d w mod p4 w).
   rewrite <-(due_mod ka d w K B). rewrite Zmod_mod. reflexivity.
 - change ((muL lam2*aged ka j (due ka d)+4*kap2K ka) mod p4 w=
     (muL lam2*lowAge ka d j w+4*lowK ka w) mod p4 w).
   rewrite Zplus_mod,<- (Zmult_mod_idemp_r (aged ka j (due ka d))),
      <-(Zmult_mod_idemp_r (kap2K ka)),IH,(k_mod ka w K B).
   rewrite !Zmult_mod_idemp_r,<-Zplus_mod. reflexivity.
Qed.
