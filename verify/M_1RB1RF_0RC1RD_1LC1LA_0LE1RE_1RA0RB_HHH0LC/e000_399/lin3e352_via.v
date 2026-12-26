From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e202_blank lin3e202_five lin3e216_room lin3e221_start lin3e227_five lin3e227_relay lin3e229_test lin3e230_fire lin3e236_deposit lin3e236_push lin3e236_turns lin3e237_affine lin3e237_amount lin3e238_cross lin3e238_guard lin3e239_band lin3e240_size lin3e241_size lin3e242_down lin3e242_loop lin3e242_step lin3e243_five lin3e243_range lin3e243_rear lin3e246_credit lin3e248_rest lin3e351_via lin3e352_sum lin3e93_sweep lin3e98_frz0.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e202_five lin3e241_size lin3e242_down lin3e227_relay lin3e230_fire lin3e236_turns lin3e236_deposit lin3e236_push lin3e216_room lin3e229_test lin3e237_amount lin3e237_affine lin3e238_guard lin3e239_band lin3e238_cross lin3e221_start lin3e202_blank lin3e227_five lin3e248_rest lin3e240_size lin3e98_frz0 lin3e242_step lin3e242_loop lin3e243_rear lin3e243_range lin3e243_five lin3e246_credit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e228_loop.Loop lin3e228_free.Aligned balanceAt passesU third.
Local Opaque lin3e234_scale.even3 lin3e235_resume.keep3 depositSize lin3e236_back.issued triple lin3e236_back.stored3 lin3e236_push.after3 lin3e236_fresh.freshL.
Local Opaque ready4 lin3e228_two.twoTurns lin3e229_facts.fits lin3e229_facts.highLast.
Local Opaque lin3e238_merge.at4 allows3 budget3 synced balance3 even4.
Local Opaque lin3e239_point.stopped4 fell4.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned balanceAt passesU third lin3e236_push.after3 lin3e236_fresh.freshL ready4 allows3 budget3 synced balance3 even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned balanceAt passesU third lin3e236_push.after3 lin3e236_fresh.freshL ready4 allows3 budget3 synced balance3 even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones.
Local Opaque lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e246_phase.stoppedOdd.
From L3 Require Import lin3e351_via lin3e352_sum lin3e93_sweep.
Local Open Scope nat_scope.
Definition At120 L src rs a g b h dst :=
 let rs':=lin3e236_push.after3 5 49 10 rs (N.to_nat a) in let y:=N.to_nat b in
 let r:=budget3 5 (last rs 0%Z) in
 List.length rs=2 /\ List.length rs'=4 /\
 ((32*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\
 (p4 (third 5)<=2*Z.of_N (b-2))%Z /\ (p4 (depositSize 1)<=3*Z.of_nat h)%Z /\
 (2*Z.of_nat h<=p4 (even4 5))%Z /\
 ready4 5 49 10 rs (N.to_nat a) /\
 synced 5 (last rs' 0%Z) (Z.of_nat (y-2)) /\ allows3 5 r /\
 ready4 5 81 18 rs' y /\
 passesU 5 3 (balanceAt 5 105 24) (triple 5 81 18 rs' y) /\
 fell4 1 count5 48 81 18 L rs' y h r g lin3e202_blank.beyond dst /\ src -[L3]->+ dst.
Local Transparent odd4.
Lemma paid_room n g : (32*p4 (odd4 n)<=Z.of_nat g)%Z -> Nfz (depositSize n)<=g.
Proof.
 intro H. pose proof (rear_cost _ (proj1 (fourth_scale n))).
 pose proof (compare_p4 (depositSize n) (odd4 n) ltac:(unfold odd4;lia)). lia.
Qed.
Local Opaque odd4.
Theorem via128 L src rs a g b h c :
 At120 L src rs a g b h c ->
 exists r y g' Rt dst, At128 L src r y g' Rt dst /\
 ((Z.of_nat y+Z.of_nat g') mod 4=(Z.of_nat h+Z.of_nat g-Z.of_nat (Nfz (depositSize 1))) mod 4)%Z.
Proof.
 intros (Len & X & (G & Cap) & B & V &
   U & H & Sync & F & Ready & Pass & M & P).
 set (r:=budget3 5 (last rs 0%Z)) in *.
 set (rs1:=lin3e236_push.after3 5 49 10 rs (N.to_nat a)) in *.
 pose proof (returned_upper 1 r h F U) as UB.
 destruct (resume4 1 count5 48 81 18 L rs1 (N.to_nat b) h r g lin3e202_blank.beyond c 2 3
   ltac:(clear;change (7<=120);lia) eq_refl room128 window120
   ltac:(clear - X;intro Q;rewrite Q in X;discriminate) Ready Pass finite_end Sync M)
   as (D & a' & y & g' & R & dst & A & (C & Y) & (Sm & G') & E & J & Z0 & Run & Loop0).
 set (rs0:=lin3e236_push.after3 5 81 18 rs1 (N.to_nat b)).
 assert (T:List.length rs0=6) by exact (eq_trans D (f_equal S (f_equal S X))).
 destruct (expose3 1 y g' lin3e202_blank.beyond finite_end) as (Rt & Rear & Q).
 exists r,y,g',Rt,dst. split.
 2:{ pose proof (sum_price 5 _ r h g (debt4 5 r h) ltac:(clear;lia) row_five F (paid_room 1 g G)) as S.
     rewrite C,Sm. exact S. }
 split;[exact (guards64 _ _ Len H)|].
 split;[split;[exact Y|rewrite C;exact UB]|].
 split;[exact (conj G' (Nat.le_trans _ _ _ (rest_spend 1 r h g g' F U Sm) Cap))|]. split;[exact Rear|]. split;[|exact (progress_trans _ _ _ _ P Run)].
 exists rs0,a'. split;[exact T|]. split;[exact (six_nonempty _ T)|].
 split;[exact A|]. split;[exact J|]. split;[exact Z0|].
 exact (fresh_suffix 1 count5 64 113 26 L rs0 (N.to_nat a') dst R _ (eq_trans (eq_sym E) Q) Loop0).
Qed.
