From L3 Require lin3e227_upper lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3ex6_next lin3ex6u_c_i40_rows lin3ex6u_c_x12_step lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_band lin3h32_line lin3h36_four lin3h51_adm lin3h68_price lin3h70_third lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3x12_line lin3x17_row lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_band lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3h51_adm.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Section Tower.
Variables (k:nat) (Uf Kf:nat->nat).
Local Notation x0 := (childClock (e4 k 0) (childClock (d3K k 17 17 0) (am k 0) 0%nat)).
Local Notation inv := (lin3ex6u_c_i40_rows.priceInv k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k) x0 (fun i=>Uf (S i)) (fun i=>Kf (S i)) (fun _=>1)).
Definition fits (j:nat) : Prop :=
 (Kf j<=Uf j)%nat /\ (Kf (S j)<=Uf (S j))%nat /\ (16<=Uf j)%nat /\ (12+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat.
Theorem line_four : (9<=k<=k)%nat -> rowRect (e4 k 0) (W4 k (lin3h30_ladder.coefAt 4 1)) (childClock (d3K k 17 17 0) (am k 0)) (Uf 0) (Kf 0) ->
 fits 0 -> lin3x12_line.cornL k 1 (Uf 1) (Kf 1) -> inv 0%nat.
Proof.
 intros K R (H1 & H2 & H3 & H4 & H5) C.
 pose proof (lin3x12_line.corn_line k 1 _ _ (TBL k) ltac:(clear - K;lia) (lin3x12_line.line_three k ltac:(clear - K;lia)) C) as T.
 rewrite <-unit_three in T.
 destruct (lin3ex6u_c_x12_step.four_testX k 0 0 0 0 (lin3h30_ladder.coefAt 4 1) _ (Uf 0) (Kf 0) (Uf 1) (Kf 1) 1
   K R H1 (Z.lt_le_incl _ _ (coef_pos 4 1)) (lin3x34_cap.deep_unit 4 1 ltac:(lia) ltac:(lia)) (Z.le_refl 1) H2 T H3 H4 H5) as (R4 & C4).
 split;[exact R4|exact C4].
Qed.
Theorem line_next j : (9<=k<=k)%nat -> (j<=190+k)%nat -> inv j -> fits (S j) -> lin3x12_line.cornL k (S (S j)) (Uf (S (S j))) (Kf (S (S j))) -> inv (S j).
Proof.
 intros K9 J (R & _) (HKU & HK1 & H16 & HU & HK) C.
 assert (K6:(6<=k)%nat) by (clear - K9;lia). assert (K7:(7<=k)%nat) by (clear - K9;lia). destruct (row_shape k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as (c & h & a & b & w & Es).
 pose proof (row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as El.
 pose proof (lin3ex6_next.carried_chain k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k) K6 (lin3ex6_next.carried_first k 0 K6) (S j)) as D1.
 rewrite Nat.add_succ_r in D1. cbn [lin3i27_rect.WT] in D1.
 pose proof (lin3x12_line.corn_line k (S (S j)) _ _ (WG k j) K7 (lin3x12_line.line_mass k j K7) C) as T.
 rewrite (lin3e41_fin.lamT_S (S (S (S j)))),<-El in T.
 rewrite <-(row_size k j) in T.
 pose proof (lin3ex6u_c_x12_step.next_testX k (2+j) c h a b w 0 0 0 (WG k j)
   (XT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x0 j) (Uf (S j)) (Kf (S j)) (Uf (S (S j))) (Kf (S (S j))) 1) as N.
 cbv zeta in N. rewrite <-Es in N.
 change (towerD k (S (2+j)) 0 0 0) with (rowG k (S j)) in N.
 exact (N K6 ltac:(clear - J;lia) R HKU (Z.le_refl 1) HK1 T D1 H16 HU HK).
Qed.
Theorem line_tower J : (9<=k<=k)%nat -> (J<=191+k)%nat ->
 rowRect (e4 k 0) (W4 k (lin3h30_ladder.coefAt 4 1)) (childClock (d3K k 17 17 0) (am k 0)) (Uf 0) (Kf 0) ->
 (forall j, (j<=J)%nat -> fits j) -> (forall j, (j<=J)%nat -> lin3x12_line.cornL k (S j) (Uf (S j)) (Kf (S j))) ->
 forall j, (j<=J)%nat -> inv j.
Proof.
 intros K HJ R F C. induction j as [|j IH];intro H.
 - exact (line_four K R (F 0%nat H) (C 0%nat H)).
 - exact (line_next j K ltac:(clear - H HJ;lia) (IH ltac:(clear - H;lia)) (F (S j) H) (C (S j) H)).
Qed.
End Tower.
