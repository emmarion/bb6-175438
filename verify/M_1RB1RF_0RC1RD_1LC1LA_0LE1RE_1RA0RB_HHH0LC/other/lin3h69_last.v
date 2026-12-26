From L3 Require lin3e20_zone lin3e213_train lin3e221_loop lin3e230_cost lin3e271_full lin3e274_gap lin3e288_reserve lin3e41_cyc lin3e41_tow lin3e514_deficit lin3e525_tick lin3e537_cross lin3e93_sweep lin3h28_place lin3h32_line lin3h40_route lin3h42_rect.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e41_cyc lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e537_cross lin3e213_train lin3e288_reserve lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e537_cross lin3h42_rect lin3h40_route.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P5 := (Pnx (Pnx up9)).
Local Open Scope Z_scope.
Lemma pl_form C y1 y2 (sv:N) :
 lin3e41_cyc.plS C y2 [] (lin3e41_cyc.ownS C y1 []) (Some sv)=
 ([y2],lin3e525_tick.sixGap C,Some (lin3e271_full.train_cost C y1 y2),Some sv).
Proof. reflexivity. Qed.
Lemma saved_form C y1 (g:N) : lin3e41_cyc.gBS C y1 [] g=lin3e274_gap.savedGap C y1 (N.to_nat g).
Proof. unfold lin3e41_cyc.gBS,lin3e274_gap.savedGap. rewrite N_nat_Z. reflexivity. Qed.
Lemma route_swap d r rs g gf gf' : lin3h40_route.fullRoute d r rs g gf -> 0<=lin3e230_cost.thirdGap (dP d) gf' ->
 lin3h40_route.fullRoute d r rs g gf'.
Proof.
 intros (S0 & H & (Ro & _ & T1 & T2)) Th. exact (conj S0 (conj H (conj Ro (conj Th (conj T1 T2))))).
Qed.
Theorem last_placed e W (x:nat->Z) (t:nat) (gg:N) :
 let P:=dP e in
 lin3h42_rect.rowRect e W x 2 1 -> (5<=P)%nat -> lin3e537_cross.loneAdmission e (x 0%nat) ->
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
 destruct (lin3h42_rect.rect_carry e W x 2 1 1 [x 1%nat] G 0 (x 0%nat) (x 1%nat) 0 0 1 0 R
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
