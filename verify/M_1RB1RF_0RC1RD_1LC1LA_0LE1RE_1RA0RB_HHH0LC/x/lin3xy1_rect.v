(* lin3xy1_rect (stage lin3xy1), written by work/lin3xy1/gen.py: the line's row rectangles with marker bound u/2 at the row's last date u=8+4h+q: NO corner premise. lin3yb1_rect with 5+2h replaced. *)
From L3 Require lin3yb1_date lin3xg2_three lin3xt8_root lin3h68_root lin3w13_rootg lin3exv_rows lin3exv_edge lin3exv_law lin3w11_rows lin3xu0_row lin3i43_cut lin3h32_band lin3xg2_rows lin3xk4_tight lin3ex6_next lin3ex6_wave lin3h42_rect lin3x12_line lin3w48_c_x21_safe lin3e221_loop lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e549_bounds lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_c_h70_link lin3ex6u_c_i40_inst lin3ex6u_c_i40_toll lin3ex6u_c_x12_tower lin3ex6u_c_x12_v_i40_rows lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h68_price lin3h70_third lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll lin3i43_rows lin3w11_mass lin3x12_line lin3x15_pay lin3x17_row lin3x21_safe.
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
Definition KU (Hf qf:nat->nat) (j:nat) : nat := (Uf Hf qf j/2)%nat.
Lemma half_up u : (u<=2*(u/2)+1)%nat.
Proof. pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(discriminate)). lia. Qed.
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Uj := (Uf Hf qf).
Local Notation Kj := (KU Hf qf).
Local Notation dj := (dt Hf qf).
Local Notation Mj := (Mf h2x Hf).
Local Notation Uu := (U2 h2x q2).
Local Notation Kk := (U2 h2x q2/2)%nat.
Local Notation du := (dt2 h2x q2).
Hypothesis K : (9<=ka<=ka)%nat.
Hypothesis EM : (ka=M+6)%nat.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : rowChainG M m h2x q2 c Hf qf.
Lemma K7 : (7<=ka)%nat. Proof. clear - K. lia. Qed.
Lemma kuj j : (Kj j<=Uj j)%nat. Proof. unfold KU. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma kuu : (Kk<=Uu)%nat. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma fits_all j : (j<=M-1)%nat -> lin3ex6u_c_x12_tower.fits Uj Kj j.
Proof.
 intro J. destruct Ch as (_ & C & Cm). specialize (C (S j) ltac:(clear - J Cm;lia)). cbn [Mf] in C. unfold dt,thirdDate in C.
 unfold lin3ex6u_c_x12_tower.fits,KU,Uf. revert C. generalize (Hf j) (Hf (S j)) (qf j) (qf (S j)). clear. intros a b p q C.
 pose proof (half_up (8+4*a+p)) as H1. pose proof (half_up (8+4*b+q)) as H2. pose proof (Nat.Div0.mul_div_le (8+4*a+p) 2). pose proof (Nat.Div0.mul_div_le (8+4*b+q) 2). lia.
Qed.
(* the price one date before the date, at the row's OWN marker u/2, is at most the ceiling (this is what the date means: lin3yb1_date.date_line): every table index *)
Hypothesis Px2 : lin3yb1_date.lG ka 0 Uu Kk<16336*threshold ka 1.
Hypothesis Px : forall j,(j<=M)%nat -> lin3yb1_date.lG ka (S j) (Uj j) (Kj j)<16336*threshold ka (S (S j)).
Lemma price_test i u a W : 16336*W=massR ka i -> (a<=u)%nat -> lin3yb1_date.lG ka i u a<16336*threshold ka (S i) -> priceTest (lamT (S i)) (threshold ka (S i)) (lamT (S i)^Z.of_nat u*W) a.
Proof.
 intros E A H. pose proof (lin3e40_w4.lamT_ge (S i)) as L. apply lin3i40_rows.price_gain;[lia|exact A|]. unfold lin3yb1_date.lG in H. rewrite <-E in H. revert H. generalize (gainAt (lamT (S i)) u a) (threshold ka (S i)). clear. intros g t H.
 replace (g*(16336*W)) with (16336*(g*W)) in H by ring. lia.
Qed.
Theorem rect_two : rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) Uu Kk.
Proof.
 apply (lin3ex6u_c_x12_v_i40_rows.two_rectU ka 80 Uu Kk K I I);[|exact kuu|].
 - intros u Hu. apply Lim. unfold lin3e549_bounds.callDate. pose proof (proj1 Ch) as D. unfold dt2,thirdDate in D. unfold U2 in Hu. clear - Hu D. lia.
 - rewrite lam3_T. exact (price_test 0 Uu Kk (BL ka) (lin3x12_line.line_two ka K7) kuu Px2).
Qed.
Theorem Three : rowRect (e4 ka 0) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (Uj 0) (Kj 0).
Proof.
 pose proof (proj1 (proj2 Ch) 0%nat (Nat.le_0_l _)) as D. cbn [Mf] in D. unfold dt,thirdDate in D.
 pose proof (price_test 1 (Uj 0) (Kj 0) _ (lin3x12_line.line_three ka K7) (kuj 0) (Px 0%nat (Nat.le_0_l _))) as T3.
 apply (lin3xg2_three.three_clock12 ka 0 Uu Kk (Uj 0) (Kj 0) K Lf rect_two);[..|exact T3];[unfold U2;clear - D;lia|unfold Uf,U2;clear - D;lia|unfold Uf,U2;pose proof (half_up (8+4*h2x+q2)) as H1;clear - D H1;lia|exact (kuj 0%nat)].
Qed.
Local Notation x0 := (childClock (e4 ka 0) (childClock (d3K ka 17 17 0) (am ka 0) 0%nat)).
Local Notation rowG := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation XG := (XT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x0).
Lemma price_at j : (j<M)%nat -> priceTest (lamT (S (S (S j)))) (threshold ka (S (S (S j)))) (lamT (S (S (S j)))^Z.of_nat (Uj (S j))*WG ka j) (Kj (S j)).
Proof. intro J. exact (price_test (S (S j)) (Uj (S j)) (Kj (S j)) (WG ka j) (lin3x12_line.line_mass ka j K7) (kuj (S j)) (Px (S j) J)). Qed.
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
Theorem rect_twod : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) Uu Kk.
Proof. exact (lin3ex6u_c_i40_inst.rect_kc ka 17 17 0 80 80 0 _ _ _ _ rect_two). Qed.
(* in the form lin3xy1_orbit asks *)
Theorem rects j : (j<=M)%nat -> rowRect (ds j) (rowW ka j) (xs j) (8+4*Hf j+qf j) ((8+4*Hf j+qf j)/2).
Proof. exact (rects_tight j). Qed.
Theorem rect_down : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (8+4*h2x+q2) ((8+4*h2x+q2)/2).
Proof. exact rect_twod. Qed.
End Rows.
