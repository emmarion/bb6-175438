(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e224_to_e483_uniform e229_to_e302_slope e231_to_x06_open
 e232_to_e493_land e235_to_e538_residue e246_to_i25_sizes e252_to_e391_range e264_to_e297_weight e272_to_e317_one e272_to_h69_last
 e292_account_to_send e292_to_e348_band e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow e84_to_zq_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e275_narrow.
Import lin3e41_tow lin3e229_hit lin3e230_cost lin3e38_sz lin3e42_fast lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e40_w4
 lin3e251_deposit lin3e271_full lin3e274_gap lin3e272_bounds lin3e272_pass lin3e272_lift lin3e254_series lin3e254_affine lin3e41_fin lin3e274_fee
 lin3e93_sweep.
Lemma narrow_fourth ka v :
 (3<=ka)%nat -> series4 ka v 3 ->
 0<=fourth_Y ka v /\ 4*fourth_Y ka v<=p4 (contactWidth ka).
Proof.
 intros K H. destruct (fourth_bounds ka v H) as (B & C & D & E & _).
 set (c:=shift4 ka 1 v) in *.
 assert (V:LvD (d4K ka 0 0 0)) by exact (lvg4_K ka K).
 pose proof (train_price _ v c V (proj1 B) C) as U.
 change (Z.of_N (train_cost (front4 ka) v c)=hitCost (front4 ka) v c) in U.
 assert (R:RegSz (front4 ka)) by exact (proj1 (regA_PL ka 3 K)).
 unfold fourth_Y,contactWidth. fold c. rewrite U,hit_closed by exact R.
 split;[exact (proj1 (hit_band _ _ _ _ R B C D E))|].
 rewrite p4_eq. unfold hitY. set (P:=front4 ka) in *.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) E). nia.
Qed.
Definition short_gap ka v b := thirdGap (front4 ka) (savedGap (front4 ka) v b).
Lemma fourth_gap ka t v b :
 (3<=ka)%nat -> series4 ka v 3 ->
 (front4 ka+front4 ka+7<=t /\ t+3<=Pnx (front4 ka))%nat ->
 p4 t<=3*Z.of_nat b -> Z.of_nat b<=96*p4 t ->
 0<short_gap ka v b /\ 2*short_gap ka v b<p4 (S (Pnx (front4 ka))).
Proof.
 intros K H [L U] B A. unfold short_gap.
 assert (R:RegA (front4 ka)) by exact (regA_PL ka 3 K).
 pose proof (saved_fourth ka t v b K L B H).
 pose proof (four_pos t).
 pose proof (exact_gap _ v b R ltac:(lia)).
 pose proof (overhead_pos _ _ R (proj1 (proj1 (fourth_bounds ka v H)))).
 pose proof (compare_p4 _ _ U) as D. rewrite p4plus in D. change (p4 3) with 64 in D.
 rewrite fourS. lia.
Qed.
End lin3e275_narrow.

Module lin3e348_amount.
Import lin3e213_train lin3e216_room lin3e229_hit lin3e230_cost lin3e227_upper lin3e38_sz lin3e42_fast lin3e20_zone lin3e257_div lin3e292_room
 lin3e292_price lin3e292_send lin3e276_stop lin3e297_threshold lin3e348_band lin3e348_mod lin3e297_weight lin3e299_loose lin3e93_sweep.
Definition window4 p q G :=
 267*p4 (p+q)<=Z.of_N G<=460*p4 (p+q) /\ Z.of_N G mod 4=1.
Theorem short_amount P p x g gf :
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 RegA P -> separation q p -> 0<=x -> 4*x<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 0<=thirdGap P gf ->
 short_input P x g gf ->
 thirdGap P gf mod 4=0 -> token P x g mod 4=1 ->
 choice P x g G=false /\ window4 p q (amount P x g G p-2)%N.
Proof.
 intros q G R S0 X U H L [A B] M T.
 assert (E:Z.of_N G=thirdGap P gf) by (unfold G;rewrite Z2N.id;lia).
 rewrite <- E in M,B.
 pose proof (proj2 (read_four P x g G M)) as O.
 pose proof (weight_four _ _ _ _ R X M T) as W.
 pose proof (narrow_read P x g G R H A B) as N0.
 pose proof (weight_limit P x g G R U H B) as J.
 pose proof (short_band _ _ _ _ S0 N0 J) as V.
 pose proof (short_mod q p (reading P x g G) (weight P x g G)) as C.
 assert (D:4<=p4 (p+q)) by (exact (compare_p4 1 (p+q) ltac:(destruct S0;(clear - H0 H1 q;lia)))).
 split;[exact O|].
 unfold amount,returned. fold q. unfold choice in O. rewrite O.
 unfold window4. lia.
Qed.
Theorem offer_bounds P p G u :
 let q:=S (Pnx P) in
 RegSz (Pnx P) -> separation q p -> window4 p q G ->
 Z.of_N G-9*p4 q<=u<=Z.of_N G+p4 P ->
 256*p4 (p+q)<=u-tollL (Pnx P)<=512*p4 (p+q).
Proof.
 intros q R S0 [H _] B.
 pose proof (toll_room _ R) as T. fold q in T.
 pose proof (proj2 (costs_positive _ R)).
 pose proof (compare_p4 (S q) (p+q) ltac:(destruct S0;lia)) as V.
 rewrite fourS in V.
 pose proof (compare_p4 P q ltac:(unfold q,Pnx;lia)).
 pose proof (four_pos q). clear - B H H0 H1 T V q;lia.
Qed.
End lin3e348_amount.

Module lin3e348_fourth.
Import lin3e41_tow lin3e229_hit lin3e230_cost lin3e42_fast lin3e257_div lin3e20_zone lin3e40_w4 lin3e251_deposit lin3e271_full lin3e274_gap
 lin3e272_bounds lin3e254_series lin3e254_affine lin3e41_fin lin3e274_fee lin3e275_narrow lin3e348_amount lin3e340_fee lin3e39_inst lin3e9_inv
 lin3e292_room lin3e292_send lin3e93_sweep.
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
   pose proof (fee_zero _ v R I). clear - C H0 M P;lia. }
 exact (short_amount P p x g _ R J (Z.le_trans _ _ _ V X) D H (Z.lt_le_incl _ _ C)
    (conj U T) E (payment_one _ _ K S0)).
Qed.
End lin3e348_fourth.
