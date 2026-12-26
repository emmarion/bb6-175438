From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e41_tow lin3e42_fast lin3e51_wakef lin3e525_tick lin3e570_slots lin3e572_start lin3e594_prefix lin3e626_kind lin3e628_ratio lin3e640_stop lin3e725_tag lin3e734_prices lin3e735_read lin3e735_train lin3e737_size lin3e738_exact lin3e739_lower lin3e739_pay lin3e93_sweep lin3f23_bottom lin3f27_link lin3f31_pair lin3f50_ten lin3h100_zone lin3i13_word.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_slots lin3e626_kind lin3e640_stop.
Import ListNotations.
From Coq Require Import String.
From L3 Require Import lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e696_law.rootCase.
From L3 Require Import lin3e105_skel lin3e51_wakef lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e696_law.rootCase.
Definition topFacts P (gs:list N) (yy g:N) : Prop :=
 Datatypes.length gs=5 /\ Forall (lin3h100_zone.between P (2*P+6)) gs /\
 lin3h100_zone.between P (2*P+6) yy /\ rN yy=1 /\
 bchk (2*P+3) g=true /\ lin3h100_zone.between P (Pnx P) (g-bneed (2*P+3)) /\ rN (g-bneed (2*P+3))=3.
Theorem top_pin d r s p v w :
 let P:=dP d in let C:=Pnx P in
 RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 128<=P ->
 lin3e628_ratio.stableSize s p (S C) -> payBand p (S C) v ->
 lin3e640_stop.atTen d r 3 v w -> lin3e738_exact.exactTen d r 3 w -> lin3e640_stop.lastPrices d r 3 ->
 w=(List.app (lin3e594_prefix.passGaps d r 10 5) [lin3e525_tick.sixGap P],
    Some (lin3e570_slots.feeAt d r 7),
    Some (lin3e570_slots.savedAt d r 7 (lin3e570_slots.keptAt d r 3)))
   ::lin3e572_start.singleton C (lin3e570_slots.sentAt d r 3 (N.of_nat v)) /\
 topFacts P (lin3e594_prefix.passGaps d r 10 5) (lin3e570_slots.feeAt d r 7)
   (lin3e570_slots.savedAt d r 7 (lin3e570_slots.keptAt d r 3)) /\
 lin3e739_pay.looseBand C (Z.to_N (lin3e570_slots.sentAt d r 3 (N.of_nat v)-lin3e227_upper.tollL C)).
Proof.
 intros P C R A M L St Band Ten Ex LP.
 pose proof (lin3f50_ten.ten_window d r A M LP) as Pay.
 pose proof (proj1 (proj2 A)) as M4. fold P in M4.
 destruct (lin3e734_prices.from_previous d r 3 R M4 Pay) as ((FA & FR) & Pb & Rb).
 change (3+4) with 7 in FA,FR,Pb,Rb.
 pose proof (lin3e737_size.small_charge P _ _ R M4 (Pay 8 ltac:(lia)) (Pay 9 ltac:(lia))) as SC.
 assert (Tg:lin3e725_tag.pricesFit d r 10 5).
 { refine (lin3e735_train.original_prices d r 10 A ltac:(lia) (lin3e735_read.marker_room d R M) _).
   destruct LP as [_ V]. exact (V 9 ltac:(lia)). }
 destruct Tg as [Len Tg].
 split;[exact (lin3f50_ten.ten_form d r v w Ten Ex)|]. split.
 - pose proof (lin3f31_pair.p4_le P (2*P+6) ltac:(lia)) as Mo.
   pose proof (lin3f27_link.p4_nonneg (2*P+6)) as N0.
   split;[exact Len|]. split.
   { refine (Forall_impl _ _ Tg). intros a [[X Y] _]. fold P in X,Y. unfold lin3h100_zone.between. lia. }
   split;[fold P in FA;change (Z.of_N (lin3e570_slots.feeAt d r 7)<=p4 (2*P+6))%Z in SC;unfold lin3h100_zone.between;lia|].
   split;[exact FR|].
   destruct (lin3f23_bottom.merged_word P _ 0 R L Pb Rb ltac:(lia)) as (Bc & [_ Up] & Rn).
   pose proof (lin3i13_word.word_low P _ R L Pb Rb) as Lw.
   split;[exact Bc|]. split;[split;[exact Lw|exact Up]|exact Rn].
 - destruct Ten as (_ & _ & _ & Nar & _).
   exact (lin3e739_lower.paid_loose d r 3 v p R (proj1 (proj2 St)) Band (proj1 LP) Nar).
Qed.
