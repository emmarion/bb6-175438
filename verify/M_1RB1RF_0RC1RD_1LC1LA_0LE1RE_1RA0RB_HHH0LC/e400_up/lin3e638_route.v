From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e537_cross lin3e550_first lin3e570_row lin3e584_plan lin3e584_row lin3e617_path lin3e626_kind lin3e634_seed lin3e635_stream lin3e636_base lin3e636_ports lin3e637_credit lin3e637_depth lin3e637_iterate lin3e638_launch lin3e638_origin lin3r_rules.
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
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e584_row lin3e584_plan lin3e550_first lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e635_stream lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e637_credit.
Local Open Scope nat_scope.
Local Opaque earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund parent_age.
Local Open Scope nat_scope.
Local Transparent parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e637_depth lin3e637_iterate lin3e636_base.
Local Open Scope nat_scope.
Local Opaque profile altitude amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e638_origin.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize parent_age shiftedDate.
Local Opaque visits readyChild shifted lin3e637_law.pairedKind lin3e637_law.pairedSize postShort clockState horizon.
From L3 Require Import lin3e638_launch.
Local Open Scope nat_scope.
Local Transparent profile.
Local Opaque deepState deepDate finalPrice fundedRows.
Definition canReach k D b m :=
 let d:=profile k 1 in let r:=amount k 1 in let u:=next_input d r 3 in
 let j:=parent_age 3 (horizon b m) in
 b<k /\ 1<=m /\ (exists x,firstPrice k x /\ clockAt D j<=x) /\ due D j /\
 through_age d r 3 (horizon b m) /\ loneAdmission (profile k 2) u /\
 fundedRows (profile k) 2 u b m.
Definition depthResult n D b m s p c :=
 let k:=level n in let d:=profile k 1 in let r:=amount k 1 in let u:=next_input d r 3 in
 let f:=profile k (2+b) in let a:=finalPrice (profile k) 2 u b in
 let B:=deepState (profile k) 2 u b (phaseStart n D d r) in
 let Q:=deepDate b (shiftedDate (visitDate D) 3) in
 (forall j,Q j+5+512=256*(4^(S b)*(j+4))) /\
 visits n (5+b) Q (dP f) (rowIn f a) m B /\
 exists s' p' Rt w dst,pathWidth (profile k) 1 (S b) s p s' p' /\
 suffix s' p'=den Rt 0inf /\ readyChild f a s' p' (k-1-b) w /\
 c -[tm]->+ dst /\ B Rt 1 w dst.
Theorem post_depth n D s p rho c b m :
 let k:=level n in
 7<=k -> length D=3 ->
 postShort n D (profile k 1) (amount k 1) s p rho (k-1) c ->
 canReach k D b m -> depthResult n D b m s p c.
Proof.
 intros k K Len H (I & M & (x & X & Limit) & Due & F & Price & More).
 set (d:=profile k 1). set (r:=amount k 1). set (u:=next_input d r 3).
 assert (G:RegA (dP d)) by exact (regA_PL k 5 ltac:(lia)).
 assert (RC:RegA (Pnx (dP d))) by exact (regA_PL k 6 ltac:(lia)).
 destruct (launch_child n D d r s p rho (k-1) c (profile k 2) (horizon b m) x
    K X Limit Due (horizon_min _ _ M) F G (profile_next k 1) RC Price H)
   as (V & R & t & mid & E & Start & Path & A).
 rewrite Len in V.
 replace (k-1) with (b+(k-1-b)) in Start by lia.
 destruct (depth_run n (profile k) 2 u b m 5 (shiftedDate (visitDate D) 3)
    (phaseStart n D d r) _ _ (k-1-b) R t mid M More V Start E A)
   as (End & s' & p' & Rt & w & dst & Steps & Tail & Z0 & Run & _ & Last).
 split;[intro j;exact (contact_date D b j Len)|]. split;[exact End|].
 exists s',p',Rt,w,dst. destruct H as (_ & Digit & _).
 exact (conj (width_both (profile k) 1 b s p rho _ _ Digit Steps) (conj Tail
   (conj Z0 (conj (progress_evstep_trans _ _ _ _ Path Run) Last)))).
Qed.
