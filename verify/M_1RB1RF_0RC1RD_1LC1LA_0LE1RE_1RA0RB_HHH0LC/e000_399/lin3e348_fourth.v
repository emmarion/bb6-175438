From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e229_hit lin3e230_cost lin3e42_fast lin3e257_div lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e40_w4 lin3e251_deposit lin3e271_full lin3e274_gap lin3e272_bounds lin3e254_series lin3e254_affine lin3e41_fin lin3e274_fee lin3e275_narrow lin3e348_amount lin3e340_fee lin3e39_inst lin3e9_inv lin3e292_room lin3e292_send lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fee_zero P v :
 RegA P -> Z.of_nat P mod 4=0 -> overhead P v mod 4=0.
Proof.
 intros R M. unfold overhead.
 pose proof (ccUf_eq _ R). rewrite <- (MRf_eq _ R).
 unfold MRf,PEf,psiE0f,ccUf in *. lia.
Qed.
Lemma payment_one ka v :
 let P:=front4 ka in let c:=shift4 ka 1 v in
 (3<=ka)%nat -> series4 ka v 3 ->
 token P (fourth_out ka v) (train_cost P v c) mod 4=1.
Proof.
 intros P c K S0.
 assert (R:RegA P) by exact (regA_PL ka 3 K).
 destruct (fourth_bounds ka v S0) as (B & C & _).
 assert (V:LvD (d4K ka 0 0 0)) by exact (lvg4_K ka K).
 pose proof (train_price _ v c V (proj1 B) C) as U.
 change (Z.of_N (train_cost P v c)=hitCost P v c) in U.
 pose proof (fee_form _ _ _ (fourth_out ka v) _ (proj1 R) U) as F.
 assert (A:Z.of_nat P mod 4=0) by (destruct (PL_mod4 ka 2);unfold P;rewrite front_eq;lia).
 assert (T:forall i,(i<=3)%nat -> shift4 ka i v mod 4=3).
 { intros i I. rewrite <- (mod_mZ_4 (ka+9)), (proj1 (proj1 (S0 i I))). exact (c4h_m4 ka K). }
 assert (M:fourth_out ka v mod 4=3) by (unfold fourth_out;pose proof (T 1%nat ltac:(lia));lia).
 assert (J:v mod 4=3) by exact (T 0%nat ltac:(lia)).
 pose proof (fee_mod _ _ _ _ _ _ _ _ A (charge_mod P R) J M F). lia.
Qed.
Theorem fourth_window ka p v b :
 let P:=front4 ka in let q:=S (Pnx P) in
 let x:=fourth_out ka v in let g:=train_cost P v (shift4 ka 1 v) in
 let G:=Z.to_N (thirdGap P (savedGap P v b)) in
 (3<=ka)%nat -> series4 ka v 3 -> separation q p ->
 (P+P+7<=p /\ p+3<=Pnx P)%nat ->
 p4 p<=3*Z.of_nat b -> Z.of_nat b<=96*p4 p ->
 Z.of_nat b mod 4=0 ->
 choice P x g G=false /\ window4 p q (amount P x g G p-2)%N.
Proof.
 intros P q x g G K S0 J L B A M.
 assert (R:RegA P) by exact (regA_PL ka 3 K).
 destruct (fourth_bounds ka v S0) as ([V X] & _ & _ & D & _).
 destruct (fourth_gap ka p v b K S0 L B A) as [C T].
 unfold short_gap in C,T. fold P in C,T.
 destruct (narrow_fourth ka v K S0) as [H U].
 assert (E:thirdGap P (savedGap P v b) mod 4=0).
 { rewrite (exact_gap P v b R C).
   assert (I:Z.of_nat P mod 4=0) by (destruct (PL_mod4 ka 2);unfold P;rewrite front_eq;lia).
   pose proof (fee_zero _ v R I). lia. }
 exact (short_amount P p x g _ R J (Z.le_trans _ _ _ V X) D H (Z.lt_le_incl _ _ C)
    (conj U T) E (payment_one _ _ K S0)).
Qed.
