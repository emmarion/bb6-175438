(* lin3yb1_edge2 (stage lin3yb1), written by work/lin3yb1/gen_edge2.py: THE SLOT BEHIND THE LINE'S ROOT C = 4m+15 UP TO 15 A <= 352 X.  It holds one gap, the root's token (lin3xf3_root.thirdRow).
   edge_slot : the gap is 3 mod 4 and X <= gap <= 64 * 4^(Pnx P) (lin3xv7_slot.edge_token).   edge_read : the pass reads it, front FE, growth 1 (lin3xv7_slot.read_gap).   No level, no step bound. *)
From L3 Require lin3ex6_open lin3ex6_mid lin3ex6_tie lin3x21_open.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_div lin3e257_measured lin3e259_index lin3e267_class lin3e288_reserve lin3e34_tr lin3e35_kap lin3e41_fin lin3e41_tow lin3e42_fast lin3e512_turn lin3e514_deficit lin3e525_tick lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e725_tag lin3e735_plain lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_link lin3h15_e504_hist lin3h15_e505_pay lin3h16_e507_seq lin3h17_e512_turn lin3h17_e546_gate lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h51_adm lin3h70_root lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3h99_price lin3i42_link lin3i43_root lin3v13_link lin3v13_scan lin3x07_lend lin3x08_ready lin3x93_wide lin3xf3_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e42_fast lin3e525_tick lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Notation p4 := lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Transparent lin3e675_zero.fitsRow.
From L3 Require lin3xv7_slot lin3xf3_guard lin3yb1_mread lin3yb1_edge1.
Definition edgeGap (n m:nat) : N := @lin3h17_e512_turn.refund true (level n) (2*m+4+2).
Lemma edge_row n m : lin3xf3_root.thirdRow n m=(S (S (2*m+4+2)),edgeGap n m,None,None). Proof. reflexivity. Qed.
Theorem edge_slot n m : 7<=level n -> (forall Q,Q<2*(2*m+4+2)+3 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (0<=@lin3h15_e505_pay.exitPay true (level n) (2*(2*m+4+2)+3) (S (S (2*m+4+2))))%Z ->
 (15*(12*Z.of_nat (upperP (level n))+16+4*@lin3h15_e505_pay.exitPay true (level n) (2*(2*m+4+2)+3) (S (S (2*m+4+2))))<=352*4^Z.of_nat (upperP (level n)))%Z ->
 lin3e105_skel.rN (edgeGap n m)=3 /\ (lin3e93_sweep.p4 (upperP (level n))<=Z.of_N (edgeGap n m)<=64*lin3e93_sweep.p4 (Pnx (upperP (level n))))%Z.
Proof.
 intros K Lim X0 W. set (ka:=level n) in *. set (up:=upperP ka) in *. set (D:=2*m+4+2) in *. set (xC:=@lin3h15_e505_pay.exitPay true ka (2*D+3) (S (S D))) in *.
 assert (R:lin3e42_fast.RegA up) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (P4:up mod 4=0) by (apply Nat.mod_divide;[discriminate|];exists (PK ka+2);unfold up,upperP,Pnx;clear;lia).
 assert (M1:lin3e259_index.markerAt 2 (2*D+1)=S D) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 0);clear;lia).
 assert (M2:lin3e259_index.markerAt 2 (2*D+2)=S D) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);clear;lia).
 pose proof (lin3h99_price.early_gen ka (2*D+1) K ltac:(clear;lia) (Lim (2*D+1) ltac:(clear;lia))) as B1. rewrite M1 in B1.
 pose proof (lin3h99_price.early_gen ka (2*D+2) K ltac:(clear;lia) (Lim (2*D+2) ltac:(clear;lia))) as B2. rewrite M2 in B2.
 assert (Dg:(xC mod 4=3)%Z).
 { assert (Px:_=xC) by exact (lin3xf3_root.third_price n m K). rewrite <-Px. apply (lin3e725_tag.plain_digit _ _ _ _ (lin3xf3_guard.pl0 n K)). clear. lia. }
 pose proof (lin3xv7_slot.edge_token up _ _ xC R P4 B1 B2 X0 Dg W) as Tk. cbv zeta in Tk. destruct Tk as (Bd & V3).
 assert (E:edgeGap n m=Z.to_N (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2)).
 { unfold edgeGap. change (@lin3h17_e512_turn.refund true (level n) (2*m+4+2)) with (Z.to_N (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D))-2)%N. generalize (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)). clear. intro t. symmetry. apply (Z2N.inj_sub t 2). discriminate. }
 assert (Bd':(lin3e93_sweep.p4 up<=lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2<=64*lin3e93_sweep.p4 (Pnx up))%Z) by exact Bd.
 assert (V3':((lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2) mod 4=3)%Z) by exact V3. clear Bd V3.
 pose proof (lin3f27_link.p4_nonneg up) as N0. rewrite E. split;[|rewrite Z2N.id by lia;exact Bd'].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite Z2N.id by lia. exact V3'.
Qed.
Theorem edge_read P G : 512<=P -> lin3e105_skel.rN G=3 -> (lin3e93_sweep.p4 P<=Z.of_N G<=64*lin3e93_sweep.p4 (Pnx P))%Z -> lin3yb1_mread.readAt P (fun X=>lin3e20_zone.trailRuns [G] X) lin3f27_link.FE 1.
Proof. intros L G3 Gb y s Y Lim H. exact (lin3xv7_slot.read_gap P G y s L G3 Gb Y Lim H). Qed.
