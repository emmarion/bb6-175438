From L3 Require lin3e20_zone lin3e223_place lin3e257_budget lin3e259_index lin3e34_tr lin3e505_clock lin3e512_turn lin3e525_tick lin3e544_head lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_clock lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_root lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3h17_e595_range lin3h18_cycle lin3h90_tick lin3x03_u_h81_tick lin3x03_u_h90_tick.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e259_index lin3e223_place lin3e20_zone lin3e544_head lin3e505_clock.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e544_head.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr lin3e20_zone lin3e505_clock.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due.
From L3 Require Import lin3h15_e504_class lin3h15_e525_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_depth lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e259_index lin3h15_e505_clock lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3h17_e595_range.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h18_cycle.
Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation rowReady := (@lin3h18_cycle.rowReady LINE_).
Local Notation solid := lin3e544_head.solid.
Fixpoint quietRow ka Q v (t:nat) : fields :=
 match t with 0 => v | S j => quietRow ka (S Q) (@advance LINE_ ka Q v) j end.
Lemma quiet_last ka : forall t Q v, quietRow ka Q v (S t)=@advance LINE_ ka (Q+t) (quietRow ka Q v t).
Proof.
 induction t as [|t IH];intros Q v.
 - cbn [quietRow]. rewrite Nat.add_0_r. reflexivity.
 - change (quietRow ka Q v (S (S t))) with (quietRow ka (S Q) (@advance LINE_ ka Q v) (S t)). rewrite IH.
   replace (S Q+t) with (Q+S t) by lia. reflexivity.
Qed.
Lemma quiet_one ka D G t (z:list lev) : t<3 ->
 call ka (2*(D+2)+t) (quietRow ka (2*(D+2)) (startRow (D+2) G) t) z z.
Proof.
 intro T. destruct t as [|[|[|t]]];[| | |exfalso;lia];rewrite ?Nat.add_0_r;reflexivity.
Qed.
Theorem quiet_bill ka D G (z':list lev) t :
 7<=ka -> ka+7<=spanT D -> t<=3 -> (forall Q,Q<2*(D+2)+t -> rootLimit ka Q) -> rowReady ka D G ->
 let Q:=2*(D+2)+t in let v0:=startRow (D+2) (refund ka D) in let v:=quietRow ka (2*(D+2)) v0 t in
 match lastRow ka D G with
 | (m,_,Some g,_) => lvOf (upperP ka) (afterCarry (upperP ka) (due ka (2*D+3)) (writes ka (2*D+3) m) g)::z'
     =line ka (2*(D+2)) v0 z'
 | _ => False end /\
 bills ka (2*(D+2)) t (line ka (2*(D+2)) v0 z') (line ka Q v z') /\
 ordinary Q v /\ fundsAt ka Q v /\ solid (upperP ka) (writes ka Q (markerAt 2 Q)).
Proof.
 intros K S0 T3 Hl (F & O & B). cbv zeta. assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by (apply Hl;lia).
 destruct (regular_gate ka D G K S0 (at_four ka D K6 H3) F) as (_ & h & Pay).
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 pose proof O as Os. rewrite last_shape in O,B. rewrite last_shape.
 destruct (@lin3x03_u_h81_tick.split_tick LINE_ ka (2*D+3) _ _ _ _ z' K6 I H3 O B
   ltac:(exists h,h,3;rewrite far_save;exact Pay)) as (B1 & Up).
 rewrite <-last_shape in Up,B1. rewrite restart_fields in Up,B1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in Up,B1,O1 by lia. replace (S (S D)) with (D+2) in Up,B1,O1 by lia.
 split;[cbv beta iota;replace (S (S D)) with (D+2) by lia;exact Up|].
 set (v0:=startRow (D+2) (refund ka D)) in *.
 assert (S1:forall Q v,rootLimit ka Q -> ordinary Q v -> solid (upperP ka) (writes ka (S Q) (markerAt 2 (S Q)))).
 { intros Q [[[m5 G5] a5] b5] H O2.
   apply (lin3h90_tick.solid_less ka (S Q) (S m5));[|exact (lin3x03_u_h90_tick.next_solid ka Q m5 G5 a5 b5 K6 I H O2)].
   pose proof (proj2 O2) as X. change (m5=markerAt 2 Q) in X. rewrite X. unfold markerAt.
   pose proof (Nat.Div0.div_le_mono (S Q+1) (Q+1+2) 2 ltac:(lia)).
   replace (Q+1+2) with (1*2+(Q+1)) in * by lia. rewrite Nat.div_add_l in * by lia. lia. }
 assert (G0:forall t,t<=3 -> (forall Q,Q<2*(D+2)+t -> rootLimit ka Q) ->
   bills ka (2*(D+2)) t (line ka (2*(D+2)) v0 z') (line ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t) z') /\
   ordinary (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t) /\ fundsAt ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t)).
 { clear t T3 Hl. induction t as [|t IH];intros T3 Hl.
   - rewrite Nat.add_0_r. exact (conj eq_refl (conj O1 B1)).
   - destruct (IH ltac:(lia) (fun Q HQ=>Hl Q ltac:(lia))) as (A1 & A2 & A3).
     destruct (lin3x03_u_h90_tick.last_tick ka (2*(D+2)+t) _ z' z' K6 I (Hl (2*(D+2)+t) ltac:(lia)) A2 A3
       (quiet_one ka D (refund ka D) t z' ltac:(lia))) as (C1 & C2 & C3).
     rewrite quiet_last. replace (2*(D+2)+S t) with (S (2*(D+2)+t)) by lia.
     split;[|exact (conj C1 C2)].
     revert A1 C3. generalize (line ka (2*(D+2)) v0 z'). generalize (line ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t) z').
     generalize (line ka (S (2*(D+2)+t)) (@advance LINE_ ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t)) z').
     clear. generalize (2*(D+2)). revert t. induction t as [|t IH];intros Q x y z A (w & R & E).
     + change (z=y) in A. change (w=x) in E. rewrite Nat.add_0_r in R. exists w. rewrite A. exact (conj R E).
     + cbn [bills] in A. destruct A as (u & R1 & A). exists u. split;[exact R1|].
       apply (IH (S Q) x y u A). replace (S Q+t) with (Q+S t) by lia. exists w. exact (conj R E). }
 destruct (G0 t T3 Hl) as (A1 & A2 & A3).
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|].
 destruct t as [|t].
 - rewrite Nat.add_0_r. replace (2*(D+2)) with (S (2*D+3)) by lia. exact (S1 _ _ H3 Os).
 - replace (2*(D+2)+S t) with (S (2*(D+2)+t)) by lia.
   destruct (G0 t ltac:(lia) (fun Q HQ=>Hl Q ltac:(lia))) as (_ & B2 & _).
   exact (S1 _ _ (Hl (2*(D+2)+t) ltac:(lia)) B2).
Qed.
End Line.
