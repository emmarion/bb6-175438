
From L3 Require lin3e20_zone lin3e213_train lin3e221_loop lin3e267_class lin3e288_reserve lin3e34_tr lin3e41_cyc lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e537_cross lin3e93_sweep lin3ex6u_c_h42_rect lin3h28_place lin3h32_line lin3h36_four lin3h40_route lin3h51_adm lin3h69_last lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e41_cyc lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e537_cross lin3e41_fin lin3e213_train lin3e288_reserve lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e537_cross lin3h36_four lin3h51_adm lin3h40_route.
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
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
From L3 Require Import lin3h69_last.
Local Open Scope Z_scope.
Theorem last_placed e W (x:nat->Z) (t:nat) (gg:N) :
 let P:=dP e in
 lin3x17_row.rowRect e W x 2 1 -> (5<=P)%nat -> lin3e537_cross.loneAdmission e (x 0%nat) ->
 (P+P+7<=t /\ t+3<=Pnx P)%nat -> p4 t<=3*Z.of_N gg -> Z.of_N gg<=96*p4 t ->
 lin3h40_route.carriesR e [] (lin3e41_cyc.plS P (x 1%nat) [] (lin3e41_cyc.ownS P (x 0%nat) [])
   (Some (lin3e41_cyc.gBS P (x 0%nat) [] gg))) [] (x 2%nat).
Proof.
 intros P R P5 LA Wn Lo Hi.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 destruct (lin3e537_cross.lone_range e _ LA) as (Rg & X0 & X4). fold P in X4.
 set (G:=Z.to_N (4096*(p4 P*p4 P))).
 assert (Ri:lin3e288_reserve.rich P G).
 { unfold lin3e288_reserve.rich,G. pose proof (lin3e213_train.four_pos P). rewrite Z2N.id by nia. lia. }
 pose proof (Hin 0%nat ltac:(lia)) as M0. pose proof (Hin 1%nat ltac:(lia)) as M1.
 rewrite <-(lin3h32_line.cf_zero (dlam e) 0) in M0. rewrite <-(lin3h32_line.cf_zero (dlam e) 1) in M1.
 destruct (lin3ex6u_c_h42_rect.rect_carry e W x 2 1 1 [x 1%nat] G 0 (x 0%nat) (x 1%nat) 0 0 1 0 R
   (conj M1 I) ltac:(cbn;lia) ltac:(lia) ltac:(cbn;lia) Ri M0 M1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) (lin3h32_line.cf_order (dlam e) 0 0 2 1 Hl ltac:(lia) ltac:(lia))) as (Fu & _ & Hit & _).
 fold P in Fu,Hit.
 destruct (lin3h28_place.row_exit_gap P t (x 0%nat) (N.to_nat gg) HR X0 X4 Wn ltac:(rewrite N_nat_Z;exact Lo)
   ltac:(rewrite N_nat_Z;exact Hi)) as (Th & Sh).
 rewrite pl_form,saved_form.
 apply (lin3h40_route.carriesR_last e).
 - exact (route_swap _ _ _ _ _ _ Fu (Z.lt_le_incl _ _ Th)).
 - exact P5.
 - exact (conj Hit Sh).
Qed.
