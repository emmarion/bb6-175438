From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_loop lin3e227_relay lin3e227_upper lin3e223_cycle.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e221_loop lin3e228_capacity lin3e369_depth lin3e369_relay lin3e368_origin lin3e224_cross lin3e137_cnt lin3e371_drain lin3e213_train lin3e225_short lin3e224_guard lin3e371_row lin3e371_lift lin3e203_ret lin3e216_room lin3e25_body lin3e372_price lin3e227_start lin3e223_lower lin3e213_contact lin3e214_end lin3e359_return lin3e371_contact lin3e371_end lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma same_dv q a p d f h :
 Z.of_nat h=(Z.of_nat f-debtR q (endValue a p d))%Z ->
 (Z.of_nat h mod 4=Z.of_nat f mod 4)%Z.
Proof. unfold debtR,endValue,dvValue. rewrite p4S'. lia. Qed.
Definition train_entry_tag n irr k i t l z f r src :=
 let ka:=level n in let e:=throughD ka z in
 exists v h Rt dst, (p4 (S e)<=Z.of_nat v<=16*p4 e /\ Z.of_nat f-power e<=Z.of_nat h<=Z.of_nat f /\ Z.of_nat h mod 4=Z.of_nat f mod 4)%Z /\
 stored e h r Rt /\ src -[tm]->+ dst /\
 forall a b w tail, TowerBoth n irr k i t l Rt (root ka a b w::tail) [startL (N.of_nat (v-2))] dst.
Theorem priced_train_tag n irr k i t l z y f r c :
 let ka:=level n in
 Fin r -> smallTrain ka z y f -> window ka i t 2 -> 2*fourMore k<=cntA (S n) irr ->
 RelayAt n irr k i t l (nextRear ka y (mk6 *> end_train z f r)) c ->
 train_entry_tag n irr (fourMore k) (nextEight i) (twoExtra t) l z f r c.
Proof.
 intros ka R Short W J H.
 pose proof H as (I0 & _ & L & _ & A & _).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_both _ _ _ _ _ _ I0 L W) as F.
 pose proof (window_checks ka i t 2 K W) as C.
 pose proof (C 0 ltac:(lia)) as (_ & M & E). rewrite !Nat.add_0_r in M,E.
 assert (C1:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia. exact (C 1 ltac:(lia)). }
 assert (G:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { unfold nextEight,twoExtra. replace (i+8+8) with (i+8*2) by lia.
   replace (S (S (S (S t)))) with (t+2*2) by lia. exact (proj1 (C 2 ltac:(lia))). }
 destruct (train_short _ _ _ _ _ _ _ _ _ _ _ Short M E H)
    as (u & x & v & h & Data & (Low & Cost & EqV & Bill) & P).
 set (e:=throughD ka z).
 assert (V0:3<=v).
 { pose proof (compare_p4 1 (S e) ltac:(lia)) as B. change (4<=p4 (S e))%Z in B.
   change (p4 (S e)<=Z.of_nat v)%Z in Low. lia. }
 destruct (lift_token n irr k _ (nextEight i) (twoExtra t) l (trainE e h r) u x v I0
   ltac:(unfold relayIndex in L;unfold nextEight;lia) J F (le_n _) A G Data V0)
   as (dst & Q & Next).
 destruct (store_train e h r v R) as (Rt & Stored & Eq). rewrite (Eq ka) in Next.
 pose proof (first_alignment _ z _ _ _ K (proj1 Short) C1 Low) as Al.
 assert (Cap:(Z.of_nat v<=16*p4 e)%Z).
 { rewrite EqV. apply (price_limit ka i t z y f K Short).
   exact (conj (proj1 (proj2 (proj2 (proj2 H)))) (conj M E)). }
 assert (Paid:(Z.of_nat h<=Z.of_nat f)%Z).
 { pose proof Short as (Z0 & Q0 & Low0 & Cap0 & _).
   pose proof (upper_guard ka i t K (proj1 (proj2 (proj2 (proj2 H)))) M E) as Guard.
   assert (Y:4<=y).
   { pose proof (compare_p4 3 z ltac:(lia)) as B. change (64<=p4 z)%Z in B. lia. }
   pose proof (short_train ka z (balanceAt ka i t) y K (proj1 Q0) Guard Y Cap0) as (_ & D).
   pose proof (base_range (qHigh ka)) as Base.
   pose proof (lin3e214_end.upper (qHigh ka) z (upperDebt ka (balanceAt ka i t) y) ltac:(lia)
      ltac:(clear - Base D;unfold value;lia)) as U.
   pose proof (four_pos (z+qHigh ka)) as ZZ. pose proof (four_pos (S (throughD ka z))) as EE.
   clear - Bill U ZZ EE.
   unfold debtR,endValue,dvValue in Bill. unfold ka in *. lia. }
 exists v,h,Rt,dst. split;[exact (conj (conj Low Cap) (conj (conj Cost Paid) (same_dv _ _ _ _ _ _ Bill)))|]. split;[exact Stored|].
 split;[exact (progress_trans _ _ _ _ P Q)|].
 intros a b w tail. unfold TowerBoth. fold ka.
 assert (Z0:zoneT (root ka a b w::tail) [startL (N.of_nat (v-2))] []=zStart ka v)
   by (destruct tail;reflexivity).
 rewrite Z0. exact (conj (conj (proj1 Al) (conj Logic.I Logic.I)) (conj Al Next)).
Qed.
