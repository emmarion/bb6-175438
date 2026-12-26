From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e202_blank lin3e202_five lin3e221_start lin3e227_five lin3e227_relay lin3e229_test lin3e229_window lin3e230_fire lin3e233_train lin3e236_deposit lin3e236_fresh lin3e236_push lin3e236_turns lin3e237_affine lin3e237_amount lin3e238_cross lin3e238_guard lin3e241_size lin3e242_down lin3e242_loop lin3e242_step lin3e242_supply lin3e243_affine lin3e243_cycle lin3e243_five lin3e243_place lin3e243_range lin3e243_rear lin3e245_fire lin3e245_window lin3e246_credit lin3e246_five lin3e246_stop lin3e247_contact lin3e247_train lin3e248_guard lin3e248_rest lin3e328_opening lin3e329_second lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e202_five lin3e241_size lin3e242_supply lin3e242_down lin3e227_relay lin3e230_fire lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e236_push lin3e229_test lin3e237_amount lin3e237_affine lin3e238_guard lin3e238_cross lin3e221_start lin3e202_blank lin3e227_five lin3e229_window lin3e248_rest lin3e242_step lin3e242_loop lin3e243_affine lin3e243_rear lin3e243_place lin3e243_cycle lin3e243_range lin3e243_five lin3e246_credit lin3e233_train lin3e245_fire.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e93_sweep lin3e246_stop lin3e247_train lin3e246_five lin3e247_contact lin3e248_guard lin3e245_window lin3e328_opening lin3e329_second.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e228_loop.Loop lin3e228_free.Aligned balanceAt passesU third.
Local Opaque lin3e234_scale.even3 lin3e235_resume.keep3 depositSize lin3e236_back.issued triple lin3e236_back.stored3 lin3e236_push.after3 freshL.
Local Opaque ready4 lin3e228_two.twoTurns lin3e229_facts.fits lin3e229_facts.highLast lin3e227_first.placedL.
Local Opaque lin3e238_merge.at4 allows3 budget3 synced balance3 even4.
Local Opaque lin3e239_point.stopped4 fell4.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned balanceAt passesU third lin3e236_push.after3 freshL ready4 allows3 budget3 synced balance3 even4 count5 odd4 pre3 post3 ThirdLoop.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned balanceAt passesU third lin3e236_push.after3 freshL ready4 allows3 budget3 synced balance3 even4 count5 odd4 pre3 post3 ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones.
Local Opaque fourthSize FourthState lin3e246_phase.stoppedOdd.
Section Bottom.
Variables (src:Q*tape) (L:side).
Hypothesis Inlet : open_at 1 (N.to_nat rear) lin3e202_blank.beyond src L.
Theorem with_interval_fall120 :
 exists rs a g b h dst,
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
Proof.
 destruct ((with_interval_contact src L Inlet) (S (odd4 1)) (Nat.le_trans _ _ _ (odd_later 1) (Nat.le_succ_diag_r _)) deep_room) as (rs & a & g & b & h & c & Len & X & (G0 & Cap) & B & V &
   U & H & Sync & F & Ready & Pass & M & P).
 pose proof (enough4 1 g G0) as G.
 destruct (fall4 1 count5 48 81 18 L _ _ h _ g lin3e202_blank.beyond c G M) as (dst & T & A).
 exists rs,a. exists g,b,h,dst. cbv zeta.
 split;[exact Len|]. split;[exact X|]. split;[exact (conj G Cap)|].
 split;[exact B|]. split;[exact V|]. split;[exact U|]. split;[exact H|]. split;[exact Sync|].
 exact (conj F (conj Ready (conj Pass (conj A (progress_trans _ _ _ _ P T))))).
Qed.
Theorem with_interval128 :
 exists r y g Rt c,
 series3 5 r 32 /\ (p4 (odd4 1)<=Z.of_nat y<=10*p4 (odd4 1))%Z /\
 ((16*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\ far3 1 g lin3e202_blank.beyond=den Rt 0inf /\
 ThirdLoop 1 count5 64 113 26 6 L Rt (shift3 5 1 r) (zone3 5 (freshL [] y)) c /\
 src -[L3]->+ c.
Proof.
 destruct with_interval_fall120 as (rs & a & g & b & h & c & Len & X & (G & Cap) & B & V &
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
 exists r,y,g',Rt,dst. split;[exact (guards64 _ _ Len H)|].
 split;[split;[exact Y|rewrite C;exact UB]|].
 split;[exact (conj G' (Nat.le_trans _ _ _ (rest_spend 1 r h g g' F U Sm) Cap))|]. split;[exact Rear|]. split;[|exact (progress_trans _ _ _ _ P Run)].
 exists rs0,a'. split;[exact T|]. split;[exact (six_nonempty _ T)|].
 split;[exact A|]. split;[exact J|]. split;[exact Z0|].
 exact (fresh_suffix 1 count5 64 113 26 L rs0 (N.to_nat a') dst R _ (eq_trans (eq_sym E) Q) Loop0).
Qed.
Theorem with_level_five_train248 :
 exists r y g dst,
 series3 5 r 32 /\ (p4 (odd4 1)<=Z.of_nat y<=10*p4 (odd4 1))%Z /\
 (2*p4 (span4 1)<=Z.of_nat g<=p4 (z3 (fourthSize 5) (span4 1)))%Z /\
 FourthState 5 count5 112 209 50 12 L r y 3
   (edge5 (fourthSize 5) (span4 1) g lin3e202_blank.beyond dst) /\
 src -[L3]->+ dst.
Proof.
 destruct with_interval128 as (r & y & g & Rt & c & F & Y & (G & Cap) & E & Start & P).
 destruct (climb_contact 1 count5 64 113 26 6 L Rt r 32 y c 2 3 3 four_lifts front_lifts
    (Nat.le_trans 248 256 count5 ltac:(clear;lia) room256)
    window128_long (le_n _) ltac:(clear;lia) ltac:(clear;lia) F Y Start) as (dst & Run & T).
 rewrite <- E in T.
 pose proof (fifth_space g G Cap) as Gap.
 destruct (train_contact 1 count5 112 209 50 12 L r y 3 g lin3e202_blank.beyond dst Gap T) as (end5 & S5 & Final).
 exists r,y,g,end5. split;[exact F|]. split;[exact Y|]. split;[exact Gap|].
 exact (conj Final (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ P Run) S5)).
Qed.
End Bottom.
