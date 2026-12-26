From BusyCoq Require TM.
From L3 Require Import lin3e40_w4 lin3e383_extend lin3e382_date lin3e382_refusal.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e255_clock lin3e221_loop lin3e38_up lin3e369_depth lin3e20_zone lin3e228_two lin3e34_tr lin3e216_room lin3e213_train lin3r_rules lin3e372_split lin3e368_opening lin3e42_fast lin3e374_dates lin3e236_fresh lin3e236_deposit lin3e297_threshold lin3e257_budget lin3e241_size lin3e256_join lin3e244_cap lin3e243_affine lin3e243_range lin3e378_visit lin3e245_fire lin3e38_lvk lin3e378_refusal lin3e380_budget lin3e250_gaps lin3e381_forms lin3e251_loaded lin3e251_action lin3e251_deposit lin3e251_offer lin3e253_space.
Import ListNotations.
From L3 Require Import lin3e383_gap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tested47 n r (Q:nat -> Prop) (P:nat -> side -> Prop) e chunks idx wait :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 32 in let i:=indexB irr 8 32 in let t:=waitB irr 8 32 in
 exists y tail R l xs h b ts w src,
 let z:=fill3 ka r 5 xs y in let d:=shift3 ka 8 r in
 let st:=reset3 ka d (rsOf z) b in let Rt:=stored4 ka h R in
 Q h /\ P y tail /\ tailRows irr tail=den R 0inf /\ series3 ka r 19 /\
 aligned3 ka (shift3 ka 5 r) (freshL xs y) /\
 length xs=2 /\ length ts=22 /\ length (rsOf st)=4 /\
 (p4 e<=3*Z.of_nat h)%Z /\ issued4 ka d z b h /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 c0 -[tm]->+ src /\
 paired n irr k i t l Rt ts w (shift3 ka 9 r) st src /\
 DatedBoth n irr l Rt (specs ka 3) 8 placedMode 32 (brief st) src /\
 boundary n irr k i t l Rt 15 [freshL ts w;st] src /\
 exists x a dst, bothPresent x /\ digit a=3 /\ refused (specs ka 3) ka idx wait [x;a] /\
 src -[tm]->+ dst /\ c0 -[tm]->+ dst /\
 TowerBoth n irr (chunks/2) idx wait l Rt (specs ka 3) [x;a] dst.
Theorem test_gap n r (Q:nat->Prop) (P:nat->side->Prop) e chunks idx wait :
 let ka:=level n in
 (forall y tail h,
    P y tail -> (p4 e<=3*Z.of_nat h)%Z ->
    (Z.of_nat h<=Z.of_nat y+32*p4 (front3 ka))%Z -> Q h) ->
 at47 n r P e chunks idx wait -> tested47 n r Q P e chunks idx wait.
Proof.
 intros ka Test (y & tail & R & l & xs & h & b & ts & w & src &
    Pay & Rear & F & Al & Len & M & Size & Paid & Iss & Rest).
 pose proof (placed_ceiling ka r 5 xs y 19 _ b h ltac:(unfold ka,level;lia)
    F ltac:(rewrite Len;lia) Al Iss) as Cap.
 exists y,tail,R,l,xs. exists h,b,ts,w,src.
 split;[exact (Test _ _ _ Pay Paid Cap)|].
 split;[exact Pay|]. split;[exact Rear|]. split;[exact F|]. split;[exact Al|].
 split;[exact Len|]. split;[exact M|]. split;[exact Size|]. split;[exact Paid|].
 exact (conj Iss Rest).
Qed.
Definition belowRow ka e h :=
 (Z.of_nat h<=152*p4 e /\ Z.of_nat h<MRof (front4 ka) (M4K ka))%Z /\
 ~pre4 ka (waiting4 ka h).
Lemma below_threshold n y h :
 let ka:=level n in let e:=exitHeight n in
 S e<=front4 ka+front4 ka ->
 (Z.of_nat y<=120*p4 e)%Z ->
 (Z.of_nat h<=Z.of_nat y+32*p4 (front3 ka))%Z ->
 belowRow ka e h.
Proof.
 intros ka e Scale Y Cap.
 destruct (too_short n h y Scale Y Cap) as (H & Bad).
 split;[|exact Bad]. split;[exact H|].
 assert (B:(0<=M4K ka)%Z).
 { unfold M4K. apply Z.div_pos;[|lia].
   change (PL ka 3) with (front4 ka).
   assert (A:5<=front4 ka) by (unfold front4,Pnx;lia).
   pose proof (lin3e38_lvk.p4_lin (front4 ka) A). lia. }
 pose proof (merge_floor (front4 ka) (M4K ka) (regA_PL ka 3 ltac:(unfold ka,level;lia)) B).
 pose proof (compare_p4 _ _ Scale) as U. rewrite fourS in U. pose proof (four_pos e).
 fold ka e in H. lia.
Qed.
