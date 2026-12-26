From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e550_first lin3e570_row lin3e617_path lin3e626_kind lin3e636_base lin3e638_origin lin3e640_stop lin3e738_exact lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e550_first lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e636_base.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e638_origin.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits clockState.
From L3 Require Import lin3e640_stop lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e584_row.profile.
Local Opaque atTen lastPrices.
From L3 Require Import lin3e738_exact.
Theorem initial_exact n D d r s p rho b c x :
 let k:=level n in let P:=dP d in let A:=clockState n D P (rowIn d r) in
 7<=k -> firstPrice k x -> clockAt D 10<=x -> due D 10 ->
 RegA P -> RegA (Pnx P) -> lastPrices d r 3 ->
 postShort n D d r s p rho b c ->
 exists v R dst w,payBand p (S (Pnx P)) v /\
 suffix (nextKind s rho) (nextSize s p (S (Pnx P)) rho)=den R 0inf /\
 c -[tm]->+ dst /\ A R 10 w dst /\ atTen d r 3 v w /\ exactTen d r 3 w.
Proof.
 intros k P A K X L U G RC F (Size & Digit & R & v & t & Tail & Pay & Empty & Start).
 pose proof (proj1 Size) as St.
 pose proof (proj1 (clock_visits n D P (rowIn d r) 10 x K X L U)) as Flat.
 destruct (saved_block d r 3 p R v t c A G RC ltac:(lia) eq_refl (proj1 (proj2 St))
    (proj1 (proj2 (proj2 St))) Pay F Empty Flat Start) as (dst & w & Move & End & Out).
 exists v,R,dst,w. exact (conj Pay (conj Tail (conj Move (conj End Out)))).
Qed.
