From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e202_blank lin3e202_five lin3e221_start lin3e227_five lin3e236_fresh lin3e236_push lin3e237_amount lin3e241_size lin3e242_loop lin3e242_step lin3e243_affine lin3e243_cycle lin3e243_five lin3e243_place lin3e243_range lin3e243_rear lin3e246_credit lin3e248_fall lin3e248_rest lin3e93_sweep.
From L3 Require Import lin3e248_fall lin3e248_rest lin3e202_five.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e236_push lin3e241_size.
Import ListNotations.
From L3 Require Import lin3e242_step lin3e242_loop lin3e243_affine lin3e243_rear lin3e243_place lin3e243_cycle lin3e243_range lin3e243_five lin3e246_credit lin3e221_start lin3e227_five lin3e202_blank lin3e237_amount lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third after3 freshL lin3e236_turns.ready4 lin3e238_guard.allows3 budget3 lin3e237_affine.synced balance3 lin3e238_cross.even4 count5 odd4 pre3 post3 ThirdLoop.
Theorem interval128 :
 exists L r y g Rt c,
 series3 5 r 32 /\ (p4 (odd4 1)<=Z.of_nat y<=10*p4 (odd4 1))%Z /\
 ((16*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\ far3 1 g beyond=den Rt 0inf /\
 ThirdLoop 1 count5 64 113 26 6 L Rt (shift3 5 1 r) (zone3 5 (freshL [] y)) c /\
 c0 -[L3]->+ c.
Proof.
 destruct interval_fall120 as (L & rs & a & g & b & h & c & Len & X & (G & Cap) & B & V &
   U & H & Sync & F & Ready & Pass & M & P).
 set (r:=budget3 5 (last rs 0%Z)) in *.
 set (rs1:=after3 5 49 10 rs (N.to_nat a)) in *.
 pose proof (returned_upper 1 r h F U) as UB.
 destruct (resume4 1 count5 48 81 18 L rs1 (N.to_nat b) h r g beyond c 2 3
   ltac:(clear;change (7<=120);lia) eq_refl room128 window120
   ltac:(clear - X;intro Q;rewrite Q in X;discriminate) Ready Pass finite_end Sync M)
   as (D & a' & y & g' & R & dst & A & (C & Y) & (Sm & G') & E & J & Z0 & Run & Loop0).
 set (rs0:=after3 5 81 18 rs1 (N.to_nat b)).
 assert (T:List.length rs0=6) by exact (eq_trans D (f_equal S (f_equal S X))).
 destruct (expose3 1 y g' beyond finite_end) as (Rt & Rear & Q).
 exists L,r,y,g',Rt,dst. split;[exact (guards64 _ _ Len H)|].
 split;[split;[exact Y|rewrite C;exact UB]|].
 split;[exact (conj G' (Nat.le_trans _ _ _ (rest_spend 1 r h g g' F U Sm) Cap))|]. split;[exact Rear|]. split;[|exact (progress_trans _ _ _ _ P Run)].
 exists rs0,a'. split;[exact T|]. split;[exact (six_nonempty _ T)|].
 split;[exact A|]. split;[exact J|]. split;[exact Z0|].
 exact (fresh_suffix 1 count5 64 113 26 L rs0 (N.to_nat a') dst R _ (eq_trans (eq_sym E) Q) Loop0).
Qed.
