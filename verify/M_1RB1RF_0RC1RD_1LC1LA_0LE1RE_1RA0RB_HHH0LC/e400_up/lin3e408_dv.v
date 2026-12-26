From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e203_ret lin3e359_return lin3e25_body lin3e216_room lin3r_rules lin3e233_middle lin3e233_train lin3e368_opening lin3e375_limit lin3e377_date lin3e245_fire lin3e246_phase lin3e380_train lin3e380_budget lin3e381_resume lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e407_ledger lin3e366_drop lin3e366_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma debit_mod f b (x:Z) :
 Z.of_nat f=(Z.of_nat b-x)%Z -> (x mod 4=0)%Z ->
 (Z.of_nat f mod 4=Z.of_nat b mod 4)%Z.
Proof. lia. Qed.
Definition smallDv_tag n b r y tail :=
 (Z.of_nat y<=120*p4 (exitHeight n))%Z /\ (exists f V, tail=end_train (exitHeight n) f r /\
 (p4 (S (exitHeight n))<=Z.of_nat y /\ Z.of_nat b-power (exitHeight n)<=Z.of_nat f<=Z.of_nat b /\
  Z.of_nat f=Z.of_nat b-billD (exitHeight n) V /\ Z.of_nat f mod 4=Z.of_nat b mod 4)%Z).
Lemma charge_le (h b:nat) (x:Z) : (0<=x)%Z -> Z.of_nat h=(Z.of_nat b-x)%Z -> (Z.of_nat h<=Z.of_nat b)%Z.
Proof. lia. Qed.
Lemma bounded_dv_tag n b r src l s m G :
 let q:=fourthSize (level n) in
 branch n=false -> Fin r -> (savedBill n<=Z.of_nat b)%Z ->
 (Z.of_nat (mass (FO q t1) s (N.to_nat m) (N.to_nat G))<=8192*p4 q)%Z ->
 stoppedOdd q (mk6 *> trainE (shape n) b r) src l s m G ->
 exists dst, src -[tm]->* dst /\ paidRows n (smallDv_tag n b r) dst l s m G.
Proof.
 intros q Br FinR Paid BoundM H.
 pose proof H as ((_ & _ & Small & _) & M & _).
 destruct (odd_train _ _ _ _ _ _ _ _ _ (scales_upper n Br) Paid H)
   as (dst & Run & y & W & RepW & Val & (Low & Bound & Bill) & Eq).
 pose proof (proj1 (proj1 (train_return q (shape n-2) _ _ _ b (scales_upper n Br) M RepW Paid))) as Lower.
 assert (Hi:(Z.of_nat y<=120*p4 (exitHeight n))%Z).
 { rewrite Val. apply (mass_limit _ _ _ _ _ _ (scales_upper n Br) M RepW Small).
   eapply Z.le_trans;[|exact BoundM]. apply Nat2Z.inj_le. apply Nat.le_sub_l. }
 exists dst. split;[exact Run|].
 exists y,(end_train (exitHeight n) (nextD (exitHeight n) (valueD (shape n-2) (atOdd q s G)) b) r). split.
 - split;[exact Hi|]. eexists. exists (valueD (shape n-2) (atOdd q s G)). split;[reflexivity|]. refine (conj Low (conj _ (conj Bill _))). split;[exact Bound|exact (charge_le _ _ _ (proj1 Lower) Bill)].
   match type of Bill with context [billD ?z (valueD ?p ?I)] => pose proof (bill_mod z p I) as Zero end.
   exact (debit_mod _ _ _ Bill Zero).
 - split.
   + refine (Z.le_trans _ _ _ (compare_p4 (shape n) (S (exitHeight n)) _) Low).
     unfold exitHeight,upperSizeD,sizeD,z3. lia.
   + split;[|rewrite Br;exact Eq].
     unfold end_train. apply Fin_pow. apply Fin_trainR. apply Fin_app. apply Fin_pow. exact FinR.
Qed.
