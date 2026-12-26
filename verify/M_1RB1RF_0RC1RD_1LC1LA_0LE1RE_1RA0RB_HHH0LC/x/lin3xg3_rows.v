(* lin3xg3_rows (written by work/lin3xg3/gen_rows.py): twin of lin3xf2_rows with row three guarded at half of its last date: its size test asks marker U/2 (was 5+2h) *)
From L3 Require lin3e221_loop lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e549_bounds lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_c_h70_link lin3ex6u_c_i40_inst lin3ex6u_c_i40_toll lin3ex6u_c_x12_tower lin3ex6u_c_x12_v_i40_rows lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h68_price lin3h70_third lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll lin3i43_rows lin3w11_mass lin3x12_line lin3x15_pay lin3x17_row lin3x21_safe.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h32_rows lin3h36_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll.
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
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation massR := lin3w11_mass.massR.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Opaque lin3h22_values.amountAt lamT Z.pow lin3e83_law.pK.
From L3 Require Import lin3ex6u_y01h_rows.
From L3 Require Import lin3xe5_rows.
From L3 Require Import lin3xf2_rows.
From L3 Require lin3w07_sharp lin3w11_mass lin3e40_w4.
Local Open Scope nat_scope.
(* the markers row j's size table must reach: row three to half of its last date, the rows above as before *)
Definition Kt (Hf qf:nat->nat) (j:nat) : nat := match j with O => Uf Hf qf 0/2 | S _ => Kf Hf j end.
Lemma kt_ge Hf qf j : match j with O => True | S _ => qf j<=3 end -> Uf Hf qf j<=2*Kt Hf qf j+1.
Proof.
 destruct j as [|j];intro H;unfold Kt.
 - pose proof (Nat.div_mod_eq (Uf Hf qf 0) 2) as A. pose proof (Nat.mod_upper_bound (Uf Hf qf 0) 2 ltac:(discriminate)) as B. revert A B. generalize (Uf Hf qf 0) (Uf Hf qf 0/2) (Uf Hf qf 0 mod 2). clear. intros. lia.
 - unfold Uf,Kf. clear - H. lia.
Qed.
Definition rowNums3 (ka M m h2x q2 c:nat) (Hf qf:nat->nat) : Prop :=
 lin3x21_safe.tightL ka 0 (U2 h2x q2) (K2 h2x) /\ lin3x21_safe.tightL ka 1 (Uf Hf qf 0) (Kt Hf qf 0) /\
 (forall j,j<M -> lin3x12_line.cornL ka (S j) (Uf Hf qf (S j)) (Kf Hf (S j))) /\
 cutNum1 ka 0 (dt2 h2x q2) m /\ (forall j,j<=c -> cutNum1 ka (S j) (dt Hf qf j) (Mf h2x Hf j-1)).
Lemma kt_le Hf qf : qf 0<=3 -> Uf Hf qf 0/2<=Kf Hf 0.
Proof. intro H. unfold Uf,Kf. apply Nat.lt_succ_r. apply Nat.Div0.div_lt_upper_bound. clear - H. lia. Qed.
(* the old numbers are enough *)
Lemma tight_half ka Hf qf : 7<=ka -> qf 0<=3 -> lin3x21_safe.tightL ka 1 (Uf Hf qf 0) (Kf Hf 0) -> lin3x21_safe.tightL ka 1 (Uf Hf qf 0) (Kt Hf qf 0).
Proof.
 intros K Q. unfold lin3x21_safe.tightL,Kt. intro B.
 refine (Z.le_trans _ _ _ _ B). apply Z.mul_le_mono_nonneg_l;[discriminate|].
 apply Z.mul_le_mono_nonneg_r;[exact (lin3w11_mass.KU_nn ka 1 ltac:(clear - K;lia) (lin3w07_sharp.base_big ka K))|].
 apply lin3e555_order.gain_order;[pose proof (lin3e40_w4.lamT_ge 2) as L;clear - L;lia|..].
 - apply Nat.Div0.div_le_upper_bound. clear. lia.
 - unfold Kf,Uf. clear. lia.
 - apply le_n.
 - exact (kt_le Hf qf Q).
Qed.
Theorem nums_weak ka M m h2x q2 c Hf qf : 7<=ka -> qf 0<=3 -> rowNums1 ka M m h2x q2 c Hf qf -> rowNums3 ka M m h2x q2 c Hf qf.
Proof. intros K Q (A & B & C). exact (conj A (conj (tight_half ka Hf qf K Q B) C)). Qed.
Local Open Scope Z_scope.
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Uj := (Uf Hf qf).
Local Notation Kj := (Kt Hf qf).
Local Notation dj := (dt Hf qf).
Local Notation Mj := (Mf h2x Hf).
Local Notation Uu := (U2 h2x q2).
Local Notation Kk := (K2 h2x).
Local Notation du := (dt2 h2x q2).
Hypothesis K : (9<=ka<=ka)%nat.
Hypothesis EM : (ka=M+6)%nat.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : rowChainM M m h2x q2 c Hf qf.
Hypothesis Nm : rowNums3 ka M m h2x q2 c Hf qf.
Lemma K7 : (7<=ka)%nat. Proof. clear - K. lia. Qed.
Lemma kuj j : (Kj j<=Uj j)%nat.
Proof. destruct j as [|j];[apply Nat.Div0.div_le_upper_bound;clear;lia|]. unfold Kt,Kf,Uf. clear. lia. Qed.
Lemma half_u : (Uj 0<=2*Kj 0+1)%nat. Proof. exact (kt_ge Hf qf 0 I). Qed.
Lemma kuu : (Kk<=Uu)%nat. Proof. unfold K2,U2. clear. lia. Qed.
Lemma fits_all j : (j<=M-1)%nat -> lin3ex6u_c_x12_tower.fits Uj Kj j.
Proof.
 intro J. destruct Ch as (_ & C & Cm & _). specialize (C (S j) ltac:(clear - J Cm;lia)). cbn [Mf] in C. unfold dt,thirdDate in C.
 destruct j as [|j].
 { pose proof half_u as Hu. pose proof (kuj 0) as Hk. unfold lin3ex6u_c_x12_tower.fits. change (Kj 1) with (5+2*Hf 1)%nat. revert Hu Hk. generalize (Kj 0). unfold Uf. revert C.
   generalize (Hf 0) (Hf 1) (qf 0) (qf 1). clear. intros. lia. }
 unfold lin3ex6u_c_x12_tower.fits,Uf,Kt,Kf. revert C. generalize (Hf (S j)) (Hf (S (S j))) (qf (S j)) (qf (S (S j))). clear. intros. lia.
Qed.
Lemma test_two : priceTest lam3 (threshold ka 1) (lam3^Z.of_nat Uu*BL ka) Kk.
Proof.
 rewrite lam3_T. exact (lin3x21_safe.tight_line ka 0 Uu Kk (BL ka) K7 kuu (lin3x12_line.line_two ka K7) (proj1 Nm)).
Qed.
Theorem rect_two : rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) Uu Kk.
Proof.
 apply (lin3ex6u_c_x12_v_i40_rows.two_rectU ka 80 Uu Kk K I I);[|exact kuu|exact test_two].
 intros u Hu. apply Lim. unfold lin3e549_bounds.callDate. pose proof (proj1 Ch) as D. unfold dt2,thirdDate in D. unfold U2 in Hu. clear - Hu D. lia.
Qed.
Lemma test_three : priceTest (lamT 2) (threshold ka 2) (lamT 2^Z.of_nat (Uj 0)*TBL ka) (Kj 0).
Proof. exact (lin3x21_safe.tight_line ka 1 (Uj 0) (Kj 0) (TBL ka) K7 (kuj 0) (lin3x12_line.line_three ka K7) (proj1 (proj2 Nm))). Qed.
Theorem rect_three : rowRect (e4 ka 0) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (Uj 0) (Kj 0).
Proof.
 pose proof (proj2 (proj2 (proj2 Ch))) as D. unfold dt,thirdDate in D.
 apply (lin3ex6u_c_x12_v_i40_rows.three_clockP ka 0 Uu Kk (Uj 0) (Kj 0) K Lf rect_two);
  [unfold Uf,U2;clear - D;lia|unfold Uf,K2;clear - D;lia|exact (kuj 0)|exact test_three].
Qed.
Lemma corn_all j : (j<=M-1)%nat -> lin3x12_line.cornL ka (S j) (Uj (S j)) (Kj (S j)).
Proof. intro J. apply (proj1 (proj2 (proj2 Nm))). pose proof (proj1 (proj2 (proj2 Ch))) as Cm. clear - J Cm. lia. Qed.
Definition tower_all := lin3ex6u_c_x12_tower.line_tower ka Uj Kj (M-1) K ltac:(clear - K EM;lia) rect_three fits_all corn_all.
Theorem rects j : (j<=M)%nat -> rowRect (ds j) (rowW ka j) (xs j) (Uj j) (Kj j).
Proof.
 intro J. destruct j as [|i].
 - unfold rowW. rewrite <-unit_three. exact (lin3ex6u_c_i40_inst.rect_low3 n 80 80 0 _ _ _ rect_three).
 - exact (lin3ex6u_c_i40_toll.rect_lowW n 80 80 0 (fun i=>Uj (S i)) (fun i=>Kj (S i)) i (tower_all i ltac:(clear - J;lia))).
Qed.
Theorem rect_twod : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) Uu Kk.
Proof. exact (lin3ex6u_c_i40_inst.rect_kc ka 17 17 0 80 80 0 _ _ _ _ rect_two). Qed.
Lemma coords j : dlam (ds j)=lamT (S (S j)) /\ dkap (ds j)=kapT ka (S (S j)) /\ dP (ds j)=PL ka (S (S (S j))).
Proof. destruct j as [|i];[exact (lin3i43_rows.coordS0 ka)|exact (lin3i43_rows.coordSS ka i)]. Qed.
Lemma row_mass j : 16336*rowW ka j=massR ka (S j).
Proof. destruct j as [|i];[exact (lin3x12_line.line_three ka K7)|exact (lin3x12_line.line_mass ka i K7)]. Qed.
Lemma row_base j : (j<=M)%nat -> vL (lamT (S (S j))) (kapT ka (S (S j))) (bT j)=rowW ka j.
Proof.
 intro J. pose proof (lin3ex6u_c_i40_toll.base_mass _ _ _ _ _ (rects j J)) as B. destruct (coords j) as (El & Ek & _). rewrite El,Ek in B.
 rewrite (lin3i27_grow.baseT_low n d2 ds j). exact B.
Qed.
Lemma base_two : vL lam3 (kap3K ka) (am ka 0)=BL ka.
Proof.
 assert (S2:(lin3x15_pay.anyDate ka 2)%nat) by exact I.
 rewrite (lin3ex6u_c_h70_link.amount_price true ka 0 K7 S2).
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
 - apply Lim. unfold lin3e549_bounds.callDate. clear. lia.
Qed.
Lemma cut_num j : (j<=c)%nat -> cutNum1 ka (S j) (dj j) (Mj j-1).
Proof. exact (proj2 (proj2 (proj2 (proj2 Nm))) j). Qed.
Lemma cut_low j : (j<=c)%nat -> (j<=M)%nat.
Proof. pose proof (proj1 (proj2 (proj2 Ch))) as Cm. clear - Cm. lia. Qed.
Theorem firsts1 j : (j<=c)%nat -> exists jT,(jT+1<=dj j/2)%nat /\ 16*(lamT (S (S j))*4^Z.of_nat (PL ka (S (S (S j)))))<=gainAt (lamT (S (S j))) (dj j) jT*rowW ka j.
Proof.
 intro J. destruct (proj1 (proj2 (cut_num j J))) as (jT & A & B). exists jT. split;[exact A|]. exact (lin3x12_line.high_line ka (S j) _ _ _ K7 (row_mass j) B).
Qed.
Theorem tolls j : (j<=c)%nat -> tollL (dP (ds j))<=rowPrice (ds j) (bT j) (dj j).
Proof.
 intro J. pose proof (lin3x12_line.high_line ka (S j) _ _ _ K7 (row_mass j) (proj1 (cut_num j J))) as H.
 pose proof (row_base j (cut_low j J)) as B. destruct (coords j) as (El & Ek & Ep).
 destruct j as [|i].
 - exact (tollrow3 ka 0 _ (dj 0) K7 B H).
 - rewrite <-El,<-Ek in B. exact (tollrowT ka i _ (dj (S i)) (WG ka i) K7 B H).
Qed.
Lemma num_two : cutNum1 ka 0 du m. Proof. exact (proj1 (proj2 (proj2 (proj2 Nm)))). Qed.
Theorem first_two1 : exists jT,(jT+1<=du/2)%nat /\ 16*(lamT 1*4^Z.of_nat (PL ka 2))<=gainAt (lamT 1) du jT*BL ka.
Proof.
 destruct (proj1 (proj2 num_two)) as (jT & A & B). exists jT. split;[exact A|]. exact (lin3x12_line.high_line ka 0 _ _ _ K7 (lin3x12_line.line_two ka K7) B).
Qed.
Theorem toll_two : tollL (dP d2)<=rowPrice d2 (am ka 0) du.
Proof.
 apply (tollrow2 ka 80 80 0 (am ka 0) du K7 base_two).
 pose proof (lin3x12_line.high_line ka 0 du (du/2) _ K7 (lin3x12_line.line_two ka K7) (proj1 num_two)) as H.
 unfold lin3e305_room.row_scale. rewrite lam3_T. exact H.
Qed.
Theorem unders j : (j<=c)%nat -> valueAt (ds j) (bT j) (Mj j-1) 0<=APz (dP (ds j)).
Proof.
 intro J. pose proof (rects j (cut_low j J)) as (D & _). destruct (coords j) as (El & Ek & Ep).
 exact (lin3x12_line.zero_line ka (S j) (ds j) _ _ (rowW ka j) K7 D El Ek Ep (row_base j (cut_low j J)) (row_mass j) (proj2 (proj2 (cut_num j J)))).
Qed.
Theorem under_two : valueAt d2 (am ka 0) m 0<=APz (dP d2).
Proof.
 pose proof rect_twod as (D & _). destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 pose proof base_two as B. rewrite lam3_T,(kap3K_T ka) in B.
 exact (lin3x12_line.zero_line ka 0 d2 _ _ (BL ka) K7 D El Ek Ep B (lin3x12_line.line_two ka K7) (proj2 (proj2 num_two))).
Qed.
End Rows.
