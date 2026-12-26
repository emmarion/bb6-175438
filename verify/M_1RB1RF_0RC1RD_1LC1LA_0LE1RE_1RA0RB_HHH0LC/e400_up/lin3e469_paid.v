From L3 Require lin3e221_loop lin3e245_window lin3e258_scale lin3e267_class lin3e267_law lin3e272_lift lin3e346_reset lin3e368_opening lin3e372_entry lin3e386_fund lin3e388_link lin3e390_depth lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e421_budget lin3e427_room lin3e429_six lin3e42_fast lin3e468_res lin3e469_budget lin3e469_same.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e368_opening lin3e386_fund lin3e258_scale lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e267_law lin3e272_lift lin3e409_rows lin3e267_class lin3e419_tune lin3e420_clock lin3e420_room lin3e421_budget lin3e427_room lin3e429_six.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e346_reset.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at outputB lin3e227_relay.balanceAt lin3e316_place.behind TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e468_res lin3e469_budget lin3e469_same.
Local Open Scope nat_scope.
Local Opaque lin3e391_column.column_input lin3e391_top.top_input lin3e257_jump.jumpR Reserve.
Theorem earlier_reserve n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 loose_request n p w chunks idx wait ->
 forall a b, Reserve (dP (D 3)) (date592 ka irr D a b).
Proof.
 intros ka irr D N Test M Gate (C & I & V & First & l & R & v & u & src & dst &
     Offer & Train & Start & Path & Fits & Wide & Gap & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (ds:=descriptors 3 D).
 set (h:=height (threeD ka 3) (returnSize n) p).
 destruct bare_clock as (Clock & _ & Cover).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 destruct (visit_budget 3 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 336 src 95 255 12200%Z _ ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call591 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia)
   (bare_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 assert (Class:fixedClass (D 3)) by
   exact (proj2 (proj2 (proj2 (ch45_K ka (ka+9) (ka+10) w (ka+11) (ka+12) 3 K)))).
 intros a b. rewrite (same592 _ _ _ _ _ u v).
 refine (reset_paid (D 3) _ _ _ _ L (regA_PL ka 4 K) (fourth_res ka w K)
    Class _ Pay Eq). reflexivity.
Qed.
