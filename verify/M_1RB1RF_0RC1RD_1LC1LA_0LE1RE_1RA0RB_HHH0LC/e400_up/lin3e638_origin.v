From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e570_lift lin3e570_row lin3e584_plan lin3e584_row lin3e605_dispatch lin3e615_edit lin3e617_path lin3e619_join lin3e622_guard lin3e623_request lin3e626_kind lin3e629_move lin3e630_paid lin3e631_base lin3e631_shape lin3e636_base lin3e638_slots lin3r_rules.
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
From L3 Require Import lin3e626_kind lin3e615_edit lin3e20_zone lin3e41_tow lin3e42_fast lin3e584_row lin3e584_plan lin3b2_rle lin3e631_shape.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e570_lift.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall paidRows evenReady.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e630_paid.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize evenReady.
Local Opaque widthBudget payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e623_request lin3e619_join lin3e605_dispatch lin3e622_guard lin3e631_base lin3e629_move lin3e636_base.
Local Open Scope nat_scope.
Local Opaque profile altitude amount firstSend newClock lin3e583_four.initialBill.
From L3 Require Import lin3e638_slots.
Local Open Scope nat_scope.
Local Transparent profile newClock.
Local Opaque nextKind nextSize.
Definition postShort n D d r s p rho b c :=
 let P:=dP d in let q:=S (Pnx P) in
 widthBudget s p q (S b) /\ rho<4 /\
 exists R v t,suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q v /\ emptySlots d r 3 (N.of_nat v) t [] /\
 clockState n D P (rowIn d r) R 3 t c.
Theorem real_start n bare j gd rho c :
 let k:=level n in let e:=altitude k 1 in let s:=nextKind (Swept bare) rho in
 let p:=nextSize (Swept bare) j e rho in
 7<=k -> inRange k bare j gd -> secondRequest n bare j rho c ->
 exists D digit dst,length D=3 /\ due D 3 /\ c -[tm]->+ dst /\
 postShort n D (profile k 1) (amount k 1) s p digit (k-1) dst.
Proof.
 intros k e s p K A (R & v & D & w & E & B & L & Due & W & O & N & T).
 rewrite swept_transition in E.
 destruct (active_horizon _ D K L) as (x & X & Y).
 set (d:=profile k 1). set (P:=dP d).
 pose proof (initial_budget k bare j gd rho K A) as Size.
 change (widthBudget s p (S (Pnx P)) k) in Size.
 assert (G:RegA P) by exact (regA_PL k 5 ltac:(lia)).
 destruct (next_visit n D P (newClock k) 2 w s p e c R x K X Y G (proj1 Size) E W N)
   as (digit & a & Rt & u & dst & Dig & Low & Date & Tail & _ & Pay & Run & End).
 exists D,digit,dst. refine (conj L (conj Due (conj Run _))).
 unfold postShort. replace (S (k-1)) with k by lia. split;[exact Size|]. split;[exact Low|].
 exists Rt,u,(paidRows u w). split;[exact Tail|]. split;[exact Pay|]. split;[|exact End].
 destruct (next_guards k bare j gd v K A B) as (Armed & _).
 pose proof (armed_present d (amount k 1) (firstSend k v) (newPrice k) Armed) as Z0.
 exact (after_payment d (amount k 1) 3 _ w u p G (proj1 (proj1 (proj1 (proj2 (proj2 Armed)))))
    eq_refl Z0 O T Pay).
Qed.
