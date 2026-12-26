(* lin3xk4_rows: the rectangles of row four and above from the price numbers (lin3x21_safe.tightL at S (S j)) instead of the corner numbers cornL; then row_base / toll_cut / under_cut of
   lin3xg2_rows from the rectangles alone.  Written by work/lin3xk4/gen2.py. *)
From L3 Require lin3h32_band lin3xg2_rows lin3xk4_tight lin3ex6_next lin3ex6_wave lin3h42_rect lin3x12_line lin3w48_c_x21_safe lin3e221_loop lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e549_bounds lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_c_h70_link lin3ex6u_c_i40_inst lin3ex6u_c_i40_toll lin3ex6u_c_x12_tower lin3ex6u_c_x12_v_i40_rows lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h68_price lin3h70_third lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll lin3i43_rows lin3w11_mass lin3x12_line lin3x15_pay lin3x17_row lin3x21_safe.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h32_rows lin3h36_four.
From L3 Require Import lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation massR := lin3w11_mass.massR.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Opaque lin3h22_values.amountAt lamT Z.pow lin3e83_law.pK.
From L3 Require Import lin3ex6u_y01h_rows.
From L3 Require Import lin3xe5_rows.
Local Notation rowChainG := lin3xg2_rows.rowChainG.
Local Notation rowThree := lin3xg2_rows.rowThree.
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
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
Hypothesis K : (9<=ka<=ka)%nat.
Hypothesis EM : (ka=M+6)%nat.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : rowChainG M m h2x q2 c Hf qf.
Lemma K7 : (7<=ka)%nat. Proof. clear - K. lia. Qed.
Lemma kuj j : (Kj j<=Uj j)%nat. Proof. unfold Kf,Uf. clear. lia. Qed.
Lemma kuu : (Kk<=Uu)%nat. Proof. unfold K2,U2. clear. lia. Qed.
Lemma fits_all j : (j<=M-1)%nat -> lin3ex6u_c_x12_tower.fits Uj Kj j.
Proof.
 intro J. destruct Ch as (_ & C & Cm). specialize (C (S j) ltac:(clear - J Cm;lia)). cbn [Mf] in C. unfold dt,thirdDate in C.
 unfold lin3ex6u_c_x12_tower.fits,Uf,Kf. revert C. generalize (Hf j) (Hf (S j)) (qf j) (qf (S j)). clear. intros. lia.
Qed.
Hypothesis Three : rowThree n Hf qf.
(* the price number of row four and every row above it; index S (S j) = the row after j in lin3x21_safe's count (row two = 0) *)
Hypothesis Tight : forall j,(j<M)%nat -> lin3x21_safe.tightL ka (S (S j)) (Uj (S j)) (Kj (S j)).
Local Notation x0 := (childClock (e4 ka 0) (childClock (d3K ka 17 17 0) (am ka 0) 0%nat)).
Local Notation rowG := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation XG := (XT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x0).
Lemma price_at j : (j<M)%nat -> priceTest (lamT (S (S (S j)))) (threshold ka (S (S (S j)))) (lamT (S (S (S j)))^Z.of_nat (Uj (S j))*WG ka j) (Kj (S j)).
Proof. intro J. exact (lin3x21_safe.tight_line ka (S (S j)) (Uj (S j)) (Kj (S j)) (WG ka j) K7 (kuj (S j)) (lin3x12_line.line_mass ka j K7) (Tight j J)). Qed.
Lemma tower j : (j<=M-1)%nat -> rowRect (rowG j) (WG ka j) (XG j) (Uj (S j)) (Kj (S j)).
Proof.
 pose proof (proj2 (proj2 Ch)) as CM. pose proof K7 as K7'. induction j as [|j IH];intro J.
 - destruct (fits_all 0 J) as (H1 & H2 & H3 & H4 & H5).
   exact (lin3xk4_tight.four_tightX ka 0 0 0 0 (lin3h30_ladder.coefAt 4 1) _ (Uj 0) (Kj 0) (Uj 1) (Kj 1)
     K Three H1 (Z.lt_le_incl _ _ (lin3h32_band.coef_pos 4 1)) (lin3x34_cap.deep_unit 4 1 ltac:(clear;lia) ltac:(clear;lia)) H2 (price_at 0 ltac:(clear - CM;lia)) H3 H4 H5).
 - destruct (fits_all (S j) J) as (HKU & HK1 & H16 & HU & HK). specialize (IH ltac:(clear - J;lia)).
   destruct (row_shape ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as (cc & h & a & b & w & Es).
   pose proof (lin3ex6_next.carried_chain ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 ka) ltac:(clear - K7';lia) (lin3ex6_next.carried_first ka 0 ltac:(clear - K7';lia)) (S j)) as D1.
   rewrite Nat.add_succ_r in D1. cbn [lin3i27_rect.WT] in D1.
   pose proof (price_at (S j) ltac:(clear - J CM;lia)) as T.
   pose proof (lin3xk4_tight.next_tightX ka (2+j) cc h a b w 0 0 0 (WG ka j) (XG j) (Uj (S j)) (Kj (S j)) (Uj (S (S j))) (Kj (S (S j)))) as N.
   cbv zeta in N. rewrite <-Es in N. change (lin3h51_adm.towerD ka (S (2+j)) 0 0 0) with (rowG (S j)) in N.
   exact (N ltac:(clear - K7';lia) ltac:(clear - J EM;lia) IH HKU HK1 T D1 H16 HU HK).
Qed.
Theorem rects_tight j : (j<=M)%nat -> rowRect (ds j) (rowW ka j) (xs j) (Uj j) (Kj j).
Proof.
 intro J. destruct j as [|i].
 - unfold rowW. rewrite <-unit_three. exact (lin3ex6u_c_i40_inst.rect_low3 n 80 80 0 _ _ _ Three).
 - pose proof (tower i ltac:(clear - J;lia)) as R. rewrite (lin3i31_tower.clock_eq n 80 80 0 i) in R. exact R.
Qed.
End Rows.
(* what the later files read of the rectangles, from the rectangles themselves (Rect), whatever test gave them *)
Section FromRect.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Uj := (Uf Hf qf).
Local Notation Kj := (Kf Hf).
Local Notation dj := (dt Hf qf).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : (9<=ka<=ka)%nat.
Hypothesis Rect : forall j,(j<=M)%nat -> rowRect (ds j) (rowW ka j) (xs j) (Uj j) (Kj j).
Lemma K7r : (7<=ka)%nat. Proof. clear - K. lia. Qed.
Lemma row_base j : (j<=M)%nat -> vL (lamT (S (S j))) (kapT ka (S (S j))) (bT j)=rowW ka j.
Proof.
 intro J. pose proof (lin3ex6u_c_i40_toll.base_mass _ _ _ _ _ (Rect j J)) as B. destruct (lin3xg2_rows.coords n j) as (El & Ek & _). rewrite El,Ek in B.
 rewrite (lin3i27_grow.baseT_low n d2 ds j). exact B.
Qed.
Section Cut.
Variable j : nat.
Hypothesis J : (j<=M)%nat.
Hypothesis N : cutNum1 ka (S j) (dj j) (Mj j-1).
Theorem toll_cut : tollL (dP (ds j))<=rowPrice (ds j) (bT j) (dj j).
Proof.
 pose proof (lin3x12_line.high_line ka (S j) _ _ _ K7r (lin3xg2_rows.row_mass n K j) (proj1 N)) as H. pose proof (row_base j J) as B. destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). clear N.
 destruct j as [|i].
 - exact (tollrow3 ka 0 _ (dj 0) K7r B H).
 - rewrite <-El,<-Ek in B. exact (tollrowT ka i _ (dj (S i)) (WG ka i) K7r B H).
Qed.
Theorem under_cut : valueAt (ds j) (bT j) (Mj j-1) 0<=APz (dP (ds j)).
Proof.
 pose proof (Rect j J) as (D & _). destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep).
 exact (lin3x12_line.zero_line ka (S j) (ds j) _ _ (rowW ka j) K7r D El Ek Ep (row_base j J) (lin3xg2_rows.row_mass n K j) (proj2 (proj2 N))).
Qed.
End Cut.
End FromRect.
