From L3 Require lin3e221_loop lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e549_bounds lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e83_law lin3h16_e511_scale lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h42_rect lin3h68_price lin3h70_link lin3h70_third lin3h77_price lin3h77_rows lin3i27_grow lin3i27_rect lin3i31_cert lin3i31_slack lin3i31_tower lin3i40_inst lin3i40_rows lin3i40_toll lin3w08_nums lin3w08_root lin3w08_tower lin3w08_turn.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3e27_geo lin3h16_e511_scale lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h32_rows lin3h36_four lin3h42_rect lin3i27_grow lin3i27_rect lin3i31_cert lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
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
Local Notation ka := (level 13).
Local Notation e2 := (d3K (level 13) 17 17 0).
Local Notation d2 := (d3K (level 13) 25 25 0).
Local Notation ds := (dscG (level 13)).
Local Open Scope nat_scope.
Local Notation h17 := (4096*52+2386).
Local Notation g6 := (4*h17+18).
Local Notation g5 := (4*g6+99).
Local Notation g4 := (4*g5+1455).
Local Notation g3 := (4*g4+(4096*5+2627)).
Local Notation g2x := (4*g3+(4096*90+1711)).
Local Notation t8 := (4096*13+594).
Local Notation t9 := (4096*3+1170).
Local Notation U2 := (7+4*S g2x).
Local Notation K2 := (3+2*S g2x).
Definition Hf (j:nat) : nat :=
 match j with 0 => g3 | 1 => g4 | 2 => g5 | 3 => g6 | 4 => h17 | 5 => t8 | 6 => t9 | 7 => 3362 | 8 => 838 | 9 => 207 | _ => 49 end.
Definition qf (j:nat) : nat := match j with 0 => 0 | 1 => 0 | 2 => 3 | 3 => 0 | 4 => 3 | 10 => 2 | _ => 1 end.
Definition Uf (j:nat) : nat := 8+4*Hf (S j)+qf (S j).
Definition Kf (j:nat) : nat := 5+2*Hf (S j).
Definition sf (j:nat) : nat := match j with 0 => 2887 | 1 => 181 | 2 => 13 | _ => 1 end.
Local Open Scope Z_scope.
Local Opaque lin3h22_values.amountAt lamT Z.pow.
Lemma K17 : (9<=ka<=17)%nat.
Proof. unfold level. lia. Qed.
Lemma K7 : (7<=ka)%nat.
Proof. unfold level. lia. Qed.
Lemma ka_val : Z.of_nat ka=17. Proof. reflexivity. Qed.
Lemma pK17 : pK ka=131712330407.
Proof. exact lin3w08_turn.scale17. Qed.
Lemma test_two17 : priceTest lam3 (threshold ka 1) (lam3^Z.of_nat U2*BL ka) K2.
Proof.
 apply (two_test ka U2 K2 131712329659 K7);[lia|lia|rewrite pK17,ka_val;lia|].
 rewrite lam3_T,(lin3w08_nums.gain_is 1 U2 K2 442088155 442088156);[exact (Z.lt_le_incl _ _ lin3w08_nums.corner_two)|clear;lia|clear;lia].
Qed.
Theorem rect_two17 : rowRect e2 (W2 ka) (fun u=>am ka u) U2 K2.
Proof.
 apply (two_rectU ka 25 U2 K2 K17 ltac:(clear;lia) seventeen_cert);[|clear;lia|exact test_two17].
 intros u Hu. apply lin3w08_root.limit17. unfold lin3e549_bounds.callDate. pose proof lin3w08_root.m17_val as M. clear - Hu M. lia.
Qed.
Local Notation U3 := (8+4*g3+0)%nat.
Local Notation K3 := (5+2*g3)%nat.
Lemma test_three17 : priceTest (lamT 2) (threshold ka 2) (lamT 2^Z.of_nat U3*TBL ka) K3.
Proof.
 apply (three_test ka U3 K3 131712327491 K7);[clear;lia|clear;lia|rewrite pK17,ka_val;clear;lia|].
 rewrite (lin3w08_nums.gain_is 2 U3 K3 110336867 110336865);[exact (Z.lt_le_incl _ _ lin3w08_nums.corner_three)|clear;lia|clear;lia].
Qed.
Theorem rect_three17 : rowRect (e4 ka 0) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock e2 (am ka 0)) U3 K3.
Proof.
 apply (three_clockP ka 0 U2 K2 U3 K3 K17 lifts_seventeen rect_two17);[clear;lia|clear;lia|clear;lia|exact test_three17].
Qed.
Lemma slack_alg a b s K1 : 40+2*Z.of_nat K1<=2*Z.of_nat s-1+a -> (1<=s)%nat -> 0<=a -> 2^a<=b ->
 2^40*1*4^Z.of_nat K1<=2^(2*Z.of_nat s-1)*b.
Proof.
 intros H S A B. rewrite Z.mul_1_r. change 4 with (2^2). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - S;lia).
 apply (Z.le_trans _ (2^(2*Z.of_nat s-1)*2^a)).
 - rewrite <-Z.pow_add_r by (clear - S A;lia). apply Z.pow_le_mono_r;[reflexivity|exact H].
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;clear;lia|exact B].
Qed.
Lemma lam_big i : 2^595<=lamT (S (S i)).
Proof.
 induction i as [|i IH];[exact lin3w08_nums.lam_2_low|].
 apply (Z.le_trans _ (2^(4*595)));[apply Z.pow_le_mono_r;clear;lia|].
 exact (lam_up (S (S i)) 595 ltac:(clear;lia) IH).
Qed.
Lemma spare_ok s i : (s<=4096*12)%nat -> 3*Z.of_nat s<=2*lamT (S (S i)).
Proof.
 intro H. pose proof (lam_big i) as L.
 assert (A:2^20<=2^595) by (apply Z.pow_le_mono_r;clear;lia). change (2^20) with 1048576 in A.
 pose proof (Z.le_trans _ _ _ A L) as B. clear - H B. lia.
Qed.
Local Notation x3 := (childClock e2 (am ka 0)).
Local Notation inv := (priceInv ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   (W5 ka) (childClock (e4 ka 0) (x3 0%nat)) Uf Kf (fun _=>1)).
Lemma step_from j a (d:positive) : (j<=9)%nat ->
 Z.of_nat (Uf j-(12+4*Uf (S j)))=Zpos d -> 2^a<=lamT (S (S (S j)))^Zpos d -> 0<=a ->
 (Kf j<=Uf j)%nat -> (Kf (S j)<=Uf (S j))%nat -> (16<=Uf j)%nat -> (12+4*Uf (S j)<=Uf j)%nat ->
 (1<=sf j)%nat -> Kf j=(6+2*Uf (S j)+sf j)%nat -> 40+2*Z.of_nat (Kf (S j))<=2*Z.of_nat (sf j)-1+a ->
 lin3w08_tower.spareStep Uf Kf sf j.
Proof.
 intros J E P A H1 H2 H3 H4 H5 H6 H7. unfold lin3w08_tower.spareStep.
 split;[exact H1|]. split;[exact H2|]. split;[exact H3|]. split;[exact H4|]. split;[exact H5|]. split;[exact H6|].
 split.
 - apply (spare_ok (sf j) (S j)). clear. unfold sf. do 3 (destruct j as [|j];[lia|]). lia.
 - rewrite E. exact (slack_alg a _ _ _ H7 H5 A P).
Qed.
Lemma corner17 : 1*(cfL (lamT 2) U3 K3*W4 ka (lin3h30_ladder.coefAt 4 1))<=2*lamT 2*4^Z.of_nat (dP (e4 ka 0)).
Proof.
 pose proof (lin3h77_price.three_corner ka _ U3 K3 ltac:(clear;unfold level;lia) ltac:(clear;lia) test_three17) as C3.
 rewrite <-unit_three in C3. exact C3.
Qed.
Local Notation s3 := (4096*11+1141)%nat.
Lemma a1 : (K3<=U3)%nat. Proof. clear. lia. Qed.
Lemma a2 : (1<=s3)%nat. Proof. clear. lia. Qed.
Lemma a3 : K3=(6+2*Uf 0+s3)%nat. Proof. clear. unfold Uf,Hf,qf. lia. Qed.
Lemma a4 : (Kf 0<=Uf 0)%nat. Proof. clear. unfold Uf,Kf,Hf,qf. lia. Qed.
Lemma a5 : (16<=U3)%nat. Proof. clear. lia. Qed.
Lemma a6 : (12+4*Uf 0<=U3)%nat. Proof. clear. unfold Uf,Hf,qf. lia. Qed.
Lemma a7 : 2^40*1*4^Z.of_nat (Kf 0)<=2^(2*Z.of_nat s3-1)*lamT 2^Z.of_nat (U3-(12+4*Uf 0)).
Proof.
 assert (E:Z.of_nat (U3-(12+4*Uf 0))=92392) by (clear;unfold Uf,Hf,qf;lia). rewrite E.
 refine (slack_alg 55053117 _ s3 (Kf 0) _ a2 _ lin3w08_nums.slack_3);[|clear;lia]. clear. unfold Kf,Hf. lia.
Qed.
Lemma a8 : 3*Z.of_nat s3<=2*lamT 2.
Proof. apply (spare_ok s3 0). clear. lia. Qed.
Theorem row_four17 : inv 0.
Proof.
 exact (lin3w08_tower.four_spare ka x3 U3 K3 (Uf 0) (Kf 0) s3 K17 rect_three17 a1 corner17 a2 a3 a8 a4 a5 a6 a7).
Qed.
Lemma steps17 j : (j<9)%nat -> lin3w08_tower.spareStep Uf Kf sf j.
Proof.
 intro J.
 destruct j as [|j].
 { apply (step_from 0 13780408 5772);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_4|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 destruct j as [|j].
 { apply (step_from 1 3468041 363);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_5|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 destruct j as [|j].
 { apply (step_from 2 917263 24);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_6|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 destruct j as [|j].
 { apply (step_from 3 215420 3);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_7|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 destruct j as [|j].
 { apply (step_from 4 53884 1);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_8|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 destruct j as [|j].
 { apply (step_from 5 13500 1);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_9|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 destruct j as [|j].
 { apply (step_from 6 3404 1);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_10|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 destruct j as [|j].
 { apply (step_from 7 880 1);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_11|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 destruct j as [|j].
 { apply (step_from 8 248 1);[clear;lia|clear;unfold Uf,Hf,qf;lia|exact lin3w08_nums.slack_12|clear;lia|..];clear;unfold Uf,Kf,Hf,qf,sf;lia. }
 exfalso. clear - J. lia.
Qed.
Theorem rects_tower17 j : (j<=9)%nat -> inv j.
Proof.
 induction j as [|j IH];intro J;[exact row_four17|].
 exact (lin3w08_tower.spare_next ka _ Uf Kf sf j K17 ltac:(clear - J;lia) (IH ltac:(clear - J;lia)) (steps17 j ltac:(clear - J;lia))).
Qed.
Theorem rect_two17d : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) U2 K2.
Proof. exact (lin3i40_inst.rect_kc ka 17 17 0 25 25 0 _ _ _ _ rect_two17). Qed.
Theorem rects17 j : (j<=10)%nat -> exists W U K,
 rowRect (ds j) W (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR 13 d2 ds j)) U K /\
 (8+4*Hf j+qf j<=U)%nat /\ (5+2*Hf j<=K)%nat.
Proof.
 intro Hj. destruct j as [|i].
 - exists (W4 ka (lin3h30_ladder.coefAt 4 1)),U3,K3. split;[exact (lin3i40_inst.rect_low3 13 25 25 0 _ _ _ rect_three17)|split;apply le_n].
 - exists (WG ka i),(Uf i),(Kf i).
   split;[exact (rect_lowW 13 25 25 0 Uf Kf i (rects_tower17 i ltac:(clear - Hj;lia)))|split;apply le_n].
Qed.
Theorem bound_next k j G g : 0<=WG k j -> 0<=g ->
 16*(lamT (S (S (S j)))*4^Z.of_nat (PL k (S (S (S (S j))))))<=G*WG k j ->
 G<=16*g*lamT (S (S (S j)))^7*lamT (S (S (S (S j))))*muL (lamT (S (S (S j)))) ->
 16*(lamT (S (S (S (S j))))*4^Z.of_nat (PL k (S (S (S (S (S j)))))))<=g*WG k (S j).
Proof.
 intros W0 G0 H1 H2. pose proof (lin3e40_w4.lamT_ge (S (S (S j)))) as L.
 change (WG k (S j)) with (factor (dP (rowG k j)) (dlam (rowG k j))*(cfL (dlam (rowG k j)) 4 1*WG k j)).
 rewrite (row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j),(row_size k j).
 rewrite (lin3e41_fin.lamT_S (S (S (S j)))) in H2 |- *.
 exact (step_toll (PL k (S (S (S (S j))))) (lamT (S (S (S j)))) (WG k j) G g L W0 G0 H1 H2).
Qed.
Lemma wg_nn j : (j<=9)%nat -> 0<=WG ka j.
Proof. intro J. destruct (rects_tower17 j J) as [(_ & _ & _ & _ & W0 & _) _]. exact W0. Qed.
Lemma gnn i u : 0<=gainAt (lamT i) u (u/2).
Proof. apply gain_nn. pose proof (lin3e40_w4.lamT_ge i). lia. Qed.
Local Notation u2 := (thirdDate (S g2x)).
Local Notation uf j := (thirdDate (Hf j)+qf j)%nat.
Lemma gain_at i (u n:nat) a b : (u/2=n)%nat -> Z.of_nat n=a -> Z.of_nat (u-n)=b -> gainAt (lamT i) u (u/2)=muL (lamT i)^a*lamT i^b*1.
Proof. intros E A B. rewrite E. exact (lin3w08_nums.gain_is i u n a b A B). Qed.
Lemma g2_low : 2^131712329956<=gainAt (lamT 1) u2 (u2/2).
Proof.
 rewrite (gain_at 1 u2 (4+2*S g2x) 442088156 442088157 (half_of u2 (4+2*S g2x) ltac:(clear;unfold thirdDate;lia)) ltac:(clear;lia) ltac:(clear;unfold thirdDate;lia)).
 exact lin3w08_nums.toll_two_n.
Qed.
Lemma price_two17 : 16*row_scale ka 1<=gainAt lam3 u2 (u2/2)*BL ka.
Proof.
 apply (toll_two ka u2 131712329956 K7);[clear;lia|rewrite pK17,ka_val;clear;lia|].
 rewrite lam3_T. exact g2_low.
Qed.
Lemma g3_low : 2^131712328084<=gainAt (lamT 2) (uf 0) (uf 0/2).
Proof.
 rewrite (gain_at 2 (uf 0) (4+2*Hf 0) 110336866 110336867 (half_of (uf 0) (4+2*Hf 0) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact lin3w08_nums.toll_3_low.
Qed.
Lemma g3_up : gainAt (lamT 2) (uf 0) (uf 0/2)<=2^131712328085.
Proof.
 rewrite (gain_at 2 (uf 0) (4+2*Hf 0) 110336866 110336867 (half_of (uf 0) (4+2*Hf 0) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact (Z.lt_le_incl _ _ lin3w08_nums.toll_3_up).
Qed.
Lemma g4_low : 2^131712322536<=gainAt (lamT 3) (uf 1) (uf 1/2).
Proof.
 rewrite (gain_at 3 (uf 1) (4+2*Hf 1) 27572666 27572667 (half_of (uf 1) (4+2*Hf 1) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact lin3w08_nums.toll_4_low.
Qed.
Lemma g4_up : gainAt (lamT 3) (uf 1) (uf 1/2)<=2^131712322537.
Proof.
 rewrite (gain_at 3 (uf 1) (4+2*Hf 1) 27572666 27572667 (half_of (uf 1) (4+2*Hf 1) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact (Z.lt_le_incl _ _ lin3w08_nums.toll_4_up).
Qed.
Lemma g5_low : 2^131712299748<=gainAt (lamT 4) (uf 2) (uf 2/2).
Proof.
 rewrite (gain_at 4 (uf 2) (6+2*Hf 2) 6892444 6892444 (half_of (uf 2) (6+2*Hf 2) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact lin3w08_nums.toll_5_low.
Qed.
Lemma g5_up : gainAt (lamT 4) (uf 2) (uf 2/2)<=2^131712299749.
Proof.
 rewrite (gain_at 4 (uf 2) (6+2*Hf 2) 6892444 6892444 (half_of (uf 2) (6+2*Hf 2) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact (Z.lt_le_incl _ _ lin3w08_nums.toll_5_up).
Qed.
Lemma g6_low : 2^131712191478<=gainAt (lamT 5) (uf 3) (uf 3/2).
Proof.
 rewrite (gain_at 5 (uf 3) (4+2*Hf 3) 1723064 1723065 (half_of (uf 3) (4+2*Hf 3) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact lin3w08_nums.toll_6_low.
Qed.
Lemma g6_up : gainAt (lamT 5) (uf 3) (uf 3/2)<=2^131712191479.
Proof.
 rewrite (gain_at 5 (uf 3) (4+2*Hf 3) 1723064 1723065 (half_of (uf 3) (4+2*Hf 3) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact (Z.lt_le_incl _ _ lin3w08_nums.toll_6_up).
Qed.
Lemma g7_low : 2^131711791732<=gainAt (lamT 6) (uf 4) (uf 4/2).
Proof.
 rewrite (gain_at 6 (uf 4) (6+2*Hf 4) 430762 430762 (half_of (uf 4) (6+2*Hf 4) ltac:(clear;unfold thirdDate,Hf,qf;lia)) ltac:(clear;unfold Hf;lia) ltac:(clear;unfold thirdDate,Hf,qf;lia)).
 exact lin3w08_nums.toll_7_low.
Qed.
Lemma price_3 : 16*row_scale ka 2<=gainAt (lamT 2) (uf 0) (uf 0/2)*TBL ka.
Proof. apply (toll_three ka (uf 0) 131712328084 K7);[clear;lia|rewrite pK17,ka_val;clear;lia|exact g3_low]. Qed.
Lemma price_4 : 16*(lamT 3*4^Z.of_nat (PL ka 4))<=gainAt (lamT 3) (uf 1) (uf 1/2)*WG ka 0.
Proof.
 apply (bound_four ka (gainAt (lamT 2) (uf 0) (uf 0/2)) _ K7 (gnn 3 _) price_3).
 apply (rel_alg _ _ _ _ _ 131712328085 131712322536 595);[clear;lia|clear;lia|exact g3_up|exact g4_low|exact lin3w08_nums.lam_2_low
   |exact (lam_up 2 595 ltac:(clear;lia) lin3w08_nums.lam_2_low)|exact (mu_ge _ (lin3e40_w4.lamT_ge 2))|clear;lia].
Qed.
Lemma price_5 : 16*(lamT 4*4^Z.of_nat (PL ka 5))<=gainAt (lamT 4) (uf 2) (uf 2/2)*WG ka 1.
Proof.
 apply (bound_next ka 0 (gainAt (lamT 3) (uf 1) (uf 1/2)) _ (wg_nn 0 ltac:(clear;lia)) (gnn 4 _) price_4).
 apply (rel_alg _ _ _ _ _ 131712322537 131712299748 2387);[clear;lia|clear;lia|exact g4_up|exact g5_low|exact lin3w08_nums.lam_3_low
   |exact (lam_up 3 2387 ltac:(clear;lia) lin3w08_nums.lam_3_low)|exact (mu_ge _ (lin3e40_w4.lamT_ge 3))|clear;lia].
Qed.
Lemma price_6 : 16*(lamT 5*4^Z.of_nat (PL ka 6))<=gainAt (lamT 5) (uf 3) (uf 3/2)*WG ka 2.
Proof.
 apply (bound_next ka 1 (gainAt (lamT 4) (uf 2) (uf 2/2)) _ (wg_nn 1 ltac:(clear;lia)) (gnn 5 _) price_5).
 apply (rel_alg _ _ _ _ _ 131712299749 131712191478 9553);[clear;lia|clear;lia|exact g5_up|exact g6_low|exact lin3w08_nums.lam_4_low
   |exact (lam_up 4 9553 ltac:(clear;lia) lin3w08_nums.lam_4_low)|exact (mu_ge _ (lin3e40_w4.lamT_ge 4))|clear;lia].
Qed.
Lemma price_7 : 16*(lamT 6*4^Z.of_nat (PL ka 7))<=gainAt (lamT 6) (uf 4) (uf 4/2)*WG ka 3.
Proof.
 apply (bound_next ka 2 (gainAt (lamT 5) (uf 3) (uf 3/2)) _ (wg_nn 2 ltac:(clear;lia)) (gnn 6 _) price_6).
 apply (rel_alg _ _ _ _ _ 131712191479 131711791732 38219);[clear;lia|clear;lia|exact g6_up|exact g7_low|exact lin3w08_nums.lam_5_low
   |exact (lam_up 5 38219 ltac:(clear;lia) lin3w08_nums.lam_5_low)|exact (mu_ge _ (lin3e40_w4.lamT_ge 5))|clear;lia].
Qed.
Lemma base_two17 : vL lam3 (kap3K ka) (am ka 0)=BL ka.
Proof.
 assert (S2:(ka+7<=@lin3h16_e511_scale.spanT true 2)%nat) by (change (@lin3h16_e511_scale.spanT true 2) with 34%nat;unfold level;clear;lia).
 rewrite (lin3h70_link.amount_price true ka 0 K7 S2).
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
 - apply lin3w08_root.limit17. unfold lin3e549_bounds.callDate. clear. lia.
Qed.
Theorem toll_two17 : tollL (dP d2)<=rowPrice d2 (am ka 0) u2.
Proof. exact (tollrow2 ka 25 25 0 (am ka 0) u2 K7 base_two17 price_two17). Qed.
Lemma tower_toll17 i : (i<=3)%nat ->
 16*(lamT (S (S (S i)))*4^Z.of_nat (PL ka (S (S (S (S i))))))<=gainAt (lamT (S (S (S i)))) (uf (S i)) (uf (S i)/2)*WG ka i ->
 tollL (dP (ds (S i)))<=rowPrice (ds (S i)) (lin3i27_grow.baseT 13 d2 ds (S i)) (uf (S i)).
Proof.
 intros I P. apply (tollrowT ka i _ (uf (S i)) (WG ka i) K7);[|exact P].
 pose proof (base_mass _ _ _ _ _ (rect_lowW 13 25 25 0 Uf Kf i (rects_tower17 i ltac:(clear - I;lia)))) as M.
 rewrite <-(lin3i27_grow.baseT_low 13 d2 ds (S i)) in M. exact M.
Qed.
Theorem tolls17 j : (j<=4)%nat ->
 tollL (dP (ds j))<=rowPrice (ds j) (lin3i27_grow.baseT 13 d2 ds j) (uf j).
Proof.
 intro J. destruct j as [|j].
 - apply (tollrow3 ka 0 _ (uf 0) K7);[|exact price_3].
   pose proof (base_mass _ _ _ _ _ (lin3i40_inst.rect_low3 13 25 25 0 _ _ _ rect_three17)) as M.
   rewrite <-(lin3i27_grow.baseT_low 13 d2 ds 0) in M. cbn [dscG] in M.
   rewrite (lin3h77_rows.el4 ka 0),(lin3h77_rows.ek4 ka 0),unit_three in M. exact M.
 - apply tower_toll17;[clear - J;lia|].
   destruct j as [|j];[exact price_4|]. destruct j as [|j];[exact price_5|]. destruct j as [|j];[exact price_6|].
   destruct j as [|j];[exact price_7|]. exfalso. clear - J. lia.
Qed.
