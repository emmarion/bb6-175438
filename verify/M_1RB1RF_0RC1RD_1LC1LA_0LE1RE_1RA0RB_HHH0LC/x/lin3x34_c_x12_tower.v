From L3 Require lin3e270_range lin3e302_pure lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e570_ready lin3e581_range lin3e9_inv lin3h22_values lin3h30_ladder lin3h32_band lin3h32_line lin3h36_four lin3h51_adm lin3h70_third lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3x12_line lin3x15_dig lin3x17_dig lin3x17_row lin3x21_dig lin3x34_c_i40_rows lin3x34_c_x12_step.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e9_inv lin3e302_pure lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3h32_band lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e270_range lin3h36_four lin3h51_adm lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Section Tower.
Variables (k:nat) (Uf Kf:nat->nat).
Local Notation x0 := (childClock (e4 k 0) (childClock (d3K k 17 17 0) (am k 0) 0%nat)).
Local Notation inv := (lin3x34_c_i40_rows.priceInv k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k) x0 (fun i=>Uf (S i)) (fun i=>Kf (S i)) (fun _=>1)).
Definition fits (j:nat) : Prop :=
 (Kf j<=Uf j)%nat /\ (Kf (S j)<=Uf (S j))%nat /\ (16<=Uf j)%nat /\ (12+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat.
Theorem line_four : (9<=k<=166)%nat -> rowRect (e4 k 0) (W4 k (lin3h30_ladder.coefAt 4 1)) (childClock (d3K k 17 17 0) (am k 0)) (Uf 0) (Kf 0) ->
 fits 0 -> lin3x12_line.cornL k 1 (Uf 1) (Kf 1) -> inv 0%nat.
Proof.
 intros K R (H1 & H2 & H3 & H4 & H5) C.
 pose proof (lin3x12_line.corn_line k 1 _ _ (TBL k) ltac:(clear - K;lia) (lin3x12_line.line_three k ltac:(clear - K;lia)) C) as T.
 rewrite <-unit_three in T.
 destruct (lin3x34_c_x12_step.four_testX k 0 0 0 0 (lin3h30_ladder.coefAt 4 1) _ (Uf 0) (Kf 0) (Uf 1) (Kf 1) 1
   K R H1 (Z.lt_le_incl _ _ (coef_pos 4 1)) (lin3x15_dig.coef_deep 4 1 ltac:(lia)) (Z.le_refl 1) H2 T H3 H4 H5) as (R4 & C4).
 split;[exact R4|exact C4].
Qed.
Theorem line_next j : (9<=k<=166)%nat -> (j<=190)%nat -> inv j -> fits (S j) -> lin3x12_line.cornL k (S (S j)) (Uf (S (S j))) (Kf (S (S j))) -> inv (S j).
Proof.
 intros K9 J (R & _) (HKU & HK1 & H16 & HU & HK) C.
 assert (K6:(6<=k)%nat) by (clear - K9;lia). assert (K7:(7<=k)%nat) by (clear - K9;lia). destruct (row_shape k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as (c & h & a & b & w & Es).
 pose proof (row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as El.
 assert (D2:(mZ (lin3e581_range.childH k (S (2+j))) | 15*WG k j)).
 { apply (lin3x21_dig.row_digits k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k) j). apply lin3x17_dig.unit_long;[exact K6|]. unfold lin3e581_range.childH,lin3e270_range.span. clear - K9. lia. }
 assert (D1:(mZ (lin3e270_range.span k (S (2+j))) | 15*WG k j)).
 { apply (Z.divide_trans _ (mZ (lin3e581_range.childH k (S (2+j)))));[|exact D2]. apply mZ_div. unfold lin3e581_range.childH. clear. lia. }
 pose proof (lin3x12_line.corn_line k (S (S j)) _ _ (WG k j) K7 (lin3x12_line.line_mass k j K7) C) as T.
 rewrite (lin3e41_fin.lamT_S (S (S (S j)))),<-El in T.
 rewrite <-(row_size k j) in T.
 pose proof (lin3x34_c_x12_step.next_testX k (2+j) c h a b w 0 0 0 (WG k j)
   (XT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x0 j) (Uf (S j)) (Kf (S j)) (Uf (S (S j))) (Kf (S (S j))) 1) as N.
 cbv zeta in N. rewrite <-Es in N.
 change (towerD k (S (2+j)) 0 0 0) with (rowG k (S j)) in N.
 exact (N K6 ltac:(clear - J;lia) R HKU (Z.le_refl 1) HK1 T D1 D2 H16 HU HK).
Qed.
Theorem line_tower J : (9<=k<=166)%nat -> (J<=191)%nat ->
 rowRect (e4 k 0) (W4 k (lin3h30_ladder.coefAt 4 1)) (childClock (d3K k 17 17 0) (am k 0)) (Uf 0) (Kf 0) ->
 (forall j, (j<=J)%nat -> fits j) -> (forall j, (j<=J)%nat -> lin3x12_line.cornL k (S j) (Uf (S j)) (Kf (S j))) ->
 forall j, (j<=J)%nat -> inv j.
Proof.
 intros K HJ R F C. induction j as [|j IH];intro H.
 - exact (line_four K R (F 0%nat H) (C 0%nat H)).
 - exact (line_next j K ltac:(clear - H HJ;lia) (IH ltac:(clear - H;lia)) (F (S j) H) (C (S j) H)).
Qed.
End Tower.
