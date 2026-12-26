(* lin3xt3_lrows (written by work/lin3xt3/gen_line.py): lin3xf4_rows where EVERY row above the tie may be unpaid at a first date 1, 2 or 3 mod 4 (e2: row two, e j: row j+3) *)
From L3 Require lin3xb7_cap lin3xt3_lcap lin3xt3_lcut.

From L3 Require lin3xf4_cap lin3e772_index.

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
(* one row, table index i (0 = row two), first date u, unpaid there and paid at S u.  Date 2 mod 4 (q=1): under the 352 edge, and for i>=2 under the 112 edge (the class of the price is known for rows two and three only) *)
Definition dueNum (ka i u q m:nat) : Prop :=
 lin3x12_line.highL ka i (S u) (S u/2) /\ (exists jT,(jT+1<=S u/2)%nat /\ lin3x12_line.highL ka i (S u) jT) /\ lin3x12_line.zeroL ka i m /\
 ((q=1%nat /\ lin3xf4_cap.underG ka i u (u/2) /\ ((i<=1)%nat \/ lin3xt3_lcap.lowG ka i u (u/2))) \/ ((q=0%nat \/ q=2%nat) /\ lin3xb7_cap.capG 3 ka i u (u/2))) /\ (S u<m)%nat.
Definition stateNum (e:bool) (ka i u q m:nat) : Prop := if e then dueNum ka i u q m else cutNum1 ka i u m.
Lemma state_cut e ka i u q m : stateNum e ka i u q m -> cutNum1 ka i (lin3xt3_lcut.dateOf e u) m.
Proof. destruct e;[|exact (fun H=>H)]. intros (A & B & C & _). exact (conj A (conj B C)). Qed.
Definition rowNumsV (ka M m h2x q2 c:nat) (Hf qf:nat->nat) (e2:bool) (e:nat->bool) : Prop :=
 lin3x21_safe.tightL ka 0 (U2 h2x q2) (K2 h2x) /\ lin3x21_safe.tightL ka 1 (Uf Hf qf 0) (Kf Hf 0) /\
 (forall j,(j<M)%nat -> lin3x12_line.cornL ka (S j) (Uf Hf qf (S j)) (Kf Hf (S j))) /\
 stateNum e2 ka 0 (dt2 h2x q2) q2 m /\ (forall j,(j<=c)%nat -> stateNum (e j) ka (S j) (dt Hf qf j) (qf j) (Mf h2x Hf j-1)).
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat) (e2:bool) (e:nat->bool).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Uj := (Uf Hf qf).
Local Notation Kj := (Kf Hf).
Local Notation dj := (dt Hf qf).
Local Notation Mj := (Mf h2x Hf).
Local Notation Uu := (U2 h2x q2).
Local Notation Kk := (K2 h2x).
Local Notation du := (dt2 h2x q2).
Local Notation wj j := (lin3xt3_lcut.dateOf (e j) (dj j)).
Local Notation wu := (lin3xt3_lcut.dateOf e2 du).
Hypothesis K : (9<=ka<=ka)%nat.
Hypothesis EM : (ka=M+6)%nat.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : rowChain M m h2x q2 c Hf qf.
Hypothesis Nm : rowNumsV ka M m h2x q2 c Hf qf e2 e.
Lemma K7 : (7<=ka)%nat. Proof. clear - K. lia. Qed.
Lemma kuj j : (Kj j<=Uj j)%nat. Proof. unfold Kf,Uf. clear. lia. Qed.
Lemma kuu : (Kk<=Uu)%nat. Proof. unfold K2,U2. clear. lia. Qed.
Lemma fits_all j : (j<=M-1)%nat -> lin3ex6u_c_x12_tower.fits Uj Kj j.
Proof.
 intro J. destruct Ch as (_ & _ & C & _ & Cm). specialize (C j ltac:(clear - J Cm;lia)). unfold dt,thirdDate in C.
 unfold lin3ex6u_c_x12_tower.fits,Uf,Kf. revert C. generalize (Hf j) (Hf (S j)) (qf j) (qf (S j)). clear. intros. lia.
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
 pose proof (proj1 (proj2 Ch)) as D. unfold dt,thirdDate in D.
 apply (lin3ex6u_c_x12_v_i40_rows.three_clockP ka 0 Uu Kk (Uj 0) (Kj 0) K Lf rect_two);[..|exact test_three];
  unfold Uf,Kf,U2,K2;clear - D;lia.
Qed.
Lemma corn_all j : (j<=M-1)%nat -> lin3x12_line.cornL ka (S j) (Uj (S j)) (Kj (S j)).
Proof. intro J. apply (proj1 (proj2 (proj2 Nm))). pose proof (proj2 (proj2 (proj2 (proj2 Ch)))) as Cm. clear - J Cm. lia. Qed.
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
Lemma cut_num j : (j<=c)%nat -> cutNum1 ka (S j) (wj j) (Mj j-1).
Proof. intro J. exact (state_cut _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 Nm))) j J)). Qed.
Lemma cut_low j : (j<=c)%nat -> (j<=M)%nat.
Proof. pose proof (proj2 (proj2 (proj2 (proj2 Ch)))) as Cm. clear - Cm. lia. Qed.
Theorem firsts1 j : (j<=c)%nat -> exists jT,(jT+1<=wj j/2)%nat /\ 16*(lamT (S (S j))*4^Z.of_nat (PL ka (S (S (S j)))))<=gainAt (lamT (S (S j))) (wj j) jT*rowW ka j.
Proof.
 intro J. destruct (proj1 (proj2 (cut_num j J))) as (jT & A & B). exists jT. split;[exact A|]. exact (lin3x12_line.high_line ka (S j) _ _ _ K7 (row_mass j) B).
Qed.
Theorem tolls j : (j<=c)%nat -> tollL (dP (ds j))<=rowPrice (ds j) (bT j) (wj j).
Proof.
 intro J. pose proof (lin3x12_line.high_line ka (S j) _ _ _ K7 (row_mass j) (proj1 (cut_num j J))) as H.
 pose proof (row_base j (cut_low j J)) as B. destruct (coords j) as (El & Ek & Ep).
 destruct j as [|i].
 - exact (tollrow3 ka 0 _ (wj 0) K7 B H).
 - rewrite <-El,<-Ek in B. exact (tollrowT ka i _ (wj (S i)) (WG ka i) K7 B H).
Qed.
Lemma num_two : cutNum1 ka 0 wu m. Proof. exact (state_cut _ _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 Nm))))). Qed.
Theorem first_two1 : exists jT,(jT+1<=wu/2)%nat /\ 16*(lamT 1*4^Z.of_nat (PL ka 2))<=gainAt (lamT 1) wu jT*BL ka.
Proof.
 destruct (proj1 (proj2 num_two)) as (jT & A & B). exists jT. split;[exact A|]. exact (lin3x12_line.high_line ka 0 _ _ _ K7 (lin3x12_line.line_two ka K7) B).
Qed.
Theorem toll_two : tollL (dP d2)<=rowPrice d2 (am ka 0) wu.
Proof.
 apply (tollrow2 ka 80 80 0 (am ka 0) wu K7 base_two).
 pose proof (lin3x12_line.high_line ka 0 wu (wu/2) _ K7 (lin3x12_line.line_two ka K7) (proj1 num_two)) as H.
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
(* WHAT AN UNPAID ROW HAS AT ITS FIRST DATE: any row index i, any row descriptor with the coordinates of row i *)
Definition dueKind (i:nat) (d:ldat) (r:Z) (u q:nat) : Prop :=
 ((q=1%nat /\ 15*lin3e772_index.chargeAt (dP d) (rowPrice d r u)<=352*4^Z.of_nat (dP d) /\ rowPrice d r u<=APz (dP d) /\ rowPrice d r u<tollL (dP d) /\ ((i<=1)%nat \/ 15*lin3e772_index.chargeAt (dP d) (rowPrice d r u)<=112*4^Z.of_nat (dP d)))
  \/ ((q=0%nat \/ q=2%nat) /\ rowPrice d r u<=APz (dP d))).
Definition dueFacts (i:nat) (d:ldat) (r:Z) (u q m:nat) : Prop := (S u<m)%nat /\ dueKind i d r u q.
Lemma due_any i d r u q m0 W : LvD d -> dlam d=lamT (S i) -> dkap d=kapT ka (S i) -> dP d=PL ka (S (S i)) -> vL (lamT (S i)) (kapT ka (S i)) r=W -> 16336*W=massR ka i ->
 dueNum ka i u q m0 -> dueFacts i d r u q m0.
Proof.
 intros D El Ek Ep B Ma (_ & _ & _ & H & Lt). split;[exact Lt|]. assert (Hu:(u/2<=u)%nat) by (clear;apply Nat.Div0.div_le_upper_bound;lia).
 destruct H as [(Q & U & X)|(Q & U)];[left|right].
 - destruct (lin3xf4_cap.under_line ka i d r u (u/2)%nat W K7 D El Ek Ep Hu B Ma U) as (E1 & E2 & E3). split;[exact Q|]. split;[exact E1|]. split;[exact E2|]. split;[exact E3|].
   destruct X as [X|X];[left;exact X|right]. exact (proj1 (lin3xt3_lcap.low_line ka i d r u (u/2)%nat W K7 D El Ek Ep Hu B Ma X)).
 - split;[exact Q|]. exact (lin3xb7_cap.cap_line ka i d r u (u/2)%nat W K7 D El Ek Ep Hu B Ma U).
Qed.
Theorem due_two : e2=true -> dueFacts 0 d2 (am ka 0) du q2 m.
Proof.
 intro E. pose proof (proj1 (proj2 (proj2 (proj2 Nm)))) as H. rewrite E in H.
 pose proof rect_twod as (D & _). destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof base_two as B. rewrite lam3_T,(kap3K_T ka) in B.
 exact (due_any 0 d2 _ _ _ _ (BL ka) D El Ek Ep B (lin3x12_line.line_two ka K7) H).
Qed.
Theorem due_row j : (j<=c)%nat -> e j=true -> dueFacts (S j) (ds j) (bT j) (dj j) (qf j) (Mj j-1).
Proof.
 intros J E. pose proof (proj2 (proj2 (proj2 (proj2 Nm))) j J) as H. rewrite E in H.
 pose proof (rects j (cut_low j J)) as (D & _). destruct (coords j) as (El & Ek & Ep).
 exact (due_any (S j) (ds j) _ _ _ _ (rowW ka j) D El Ek Ep (row_base j (cut_low j J)) (row_mass j) H).
Qed.
End Rows.
