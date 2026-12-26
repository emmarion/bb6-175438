From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop lin3e251_deposit lin3e371_end lin3e368_opening lin3e380_budget lin3e384_deficit lin3e386_fund lin3e216_room lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_jump lin3e214_end lin3e391_top lin3e391_range lin3e382_fund lin3e382_instances lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma return_spacing n :
 let P:=front4 (level n) in let e:=returnSize n in
 branch n=false ->
 (2*P+7<=e /\ e+3<=Pnx P /\ e+missing (level n)=Pnx P+3)%nat.
Proof.
 intros P e Br. pose proof (regular_deficit n Br) as E. unfold installBound in E.
 pose proof (proj1 (regular_price n)) as L.
 assert (A:(5<=P)%nat) by (unfold P,front4,Pnx;lia).
 assert (Eq:e=(exitHeight n+2*P+5)%nat) by (unfold e,returnSize,endHeight,highQ,P,PEof;lia).
 fold P in E,L.
 assert (M:(6<=missing (level n))%nat) by (unfold missing;lia).
 unfold Pnx. lia.
Qed.
Definition gap_band P e G :=
 2*p4 e<=G<=48*p4 e /\ 2*G<p4 (S (Pnx P)).
Lemma budget_band d e r y :
 let P:=dP d in
 LvD d -> RegA P -> (2*P+7<=e /\ e+3<=Pnx P)%nat ->
 p4 (S e)<=Z.of_nat y<=16*p4 e ->
 top_budget d r (empty_fields y) 4 ->
 gap_band P e (gap_at P (snd (jumpR d r (empty_fields y) 3))).
Proof.
 intros P D R [Low High] Y H.
 destruct (first_pair d r y 4 D ltac:(lia) H) as (A & B & C & F).
 unfold P. rewrite gap_three. fold P.
 pose proof (upper_at d y _ _ D R B C) as Cap. cbv zeta in Cap. fold P in Cap.
 pose proof (compare_p4 (P+P+7) e ltac:(lia)) as U. rewrite !p4plus in U.
 change (p4 7) with 16384 in U.
 pose proof (compare_p4 (e+3) (Pnx P) High) as L. rewrite p4plus in L.
 change (p4 3) with 64 in L.
 pose proof (compare_p4 P e ltac:(lia)).
 pose proof (four_pos P).
 assert (E:2*(2+3072*(p4 P*p4 P))<=Z.of_nat y) by (rewrite fourS in Y;nia).
 pose proof (lower_at P y _ _ R E A F) as Min. unfold gap_band. rewrite fourS in Y |- *. lia.
Qed.
