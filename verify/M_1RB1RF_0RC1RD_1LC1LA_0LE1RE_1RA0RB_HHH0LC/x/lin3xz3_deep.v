(* lin3xz3_deep (stage lin3xz3), written by work/lin3xz3/gen_deep.py from lin3xw4_num (Section Deep) and lin3xw4_read.deep_read: THE NUMBERS AND THE READING OF THE STRIP TAPE S i AT EITHER HEAD DIGIT x0,
   for every i with S i + f <= P, f any floor index (lin3xx3_fit.floorOK); lin3xw4 is the case f = P/2.   No row, no route. *)
From L3 Require lin3xx3_fit lin3e38_sz lin3xu9_visit lin3xu9_res lin3xu9_cast.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3xw4_num lin3xw4_visit lin3xv7_three lin3xv7_root lin3xv7_read lin3f23_bottom lin3e723_intro lin3e722_price lin3e271_full lin3e42_fast lin3e39_sz lin3h97_link.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Open Scope Z_scope.
Section Deep.
Variables (P f h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : x mod 4=3.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i+f<=P)%nat.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
Theorem deep_facts :
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length ws=i /\ (1<=n<=P)%nat /\ q=(P-S i+(P-n))%nat /\ Forall (lin3xx3_fit.fitF P f) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0%nat /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0 /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 destruct Sl as (a & b & G & Sl').
 pose proof (proj1 Rg) as Big0. destruct (lin3xw4_num.strip_price P i x ltac:(lia) On) as ((X1 & X2) & Xl).
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P))) by apply lin3xu3_num.pnx_big.
 assert (Sq:1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P)) by (split;nia).
 assert (Pw:p4 f+2<=6*Z.of_N (LpN (P-S i))+2).
 { pose proof (lin3e35_hcr.pow4_L (P-S i)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono f (P-S i) ltac:(lia)) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-S i)). pose proof (lin3e35_kap.LpN_lin (P-S i)). lia. }
 unfold lin3e772_index.chargeAt in X1,X2.
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P h x a b G i (p4 f+2) (64*p4 (Pnx P)) H2 J (lin3xu9_cast.fam_windowed P h x W) Sl' On Pw
   ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All)). pose proof Fl as (Len & _ & _ & N & Q & _). cbn [length] in Len.
 destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (_ & LoY & _).
 assert (Y0:0<=lowered P (S i) x) by (unfold lin3e772_index.chargeAt in LoY;lia).
 destruct (lin3xv7_num.rung_token P (S i) x n T (sixLabel P::ws) q v Rg Ch M4 ltac:(lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[lia|]. split;[exact N|]. split;[lia|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - assert (All2:Forall (fun m=>p4 f+2<=m<=64*p4 (Pnx P)) (List.app (sixLabel P::ws) [v])).
   { cbn [app]. constructor;[|exact All]. unfold sixLabel. lia. }
   rewrite Forall_map. eapply Forall_impl;[|exact All2]. intros m Hm. unfold lin3xx3_fit.fitF. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg f);lia). lia.
 - unfold lin3xx3_fit.fitF. rewrite (lin3xv7_root.p4_scale P) in Tk. lia.
 - exact (lin3xv7_num.lowered_stop P (S i) x n T (sixLabel P::ws) q v ltac:(lia) ltac:(lia) X3 On Fl Nl).
Qed.
Theorem room_two g : 446*(scale P*scale P)<=Z.of_N g -> Z.of_N g<=64*p4 (Pnx P) -> rN g=3%nat -> lin3xw4_num.roomFor P i x g 3.
Proof.
 intros Fl Fu Fr. unfold lin3xw4_num.roomFor. pose proof deep_facts as Fa. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
 exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr Cb C4).
Qed.
Theorem room_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> lin3xw4_num.roomFor P i x (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec. unfold lin3xw4_num.roomFor. pose proof deep_facts as Fa. destruct (lin3xw4_num.strip_price P i x ltac:(lia) On) as (_ & Xl).
 destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (Y3 & LoY & _). pose proof (scale_pos P) as X0.
 assert (Y0:0<=lowered P (S i) x).
 { pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P) with (scale P) in NA,Bg. unfold lin3e772_index.chargeAt in LoY. lia. }
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St).
 exact (lin3xv7_three.three_room P b c _ n T RA Ch M4 Eb Ec Y3 Y0 LoY ltac:(lia) Sk St).
Qed.
Local Open Scope nat_scope.
Theorem deep_read x0 mg g r y s : x0<=1 -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xw4_num.roomFor P i x g r ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros X01 R4 Gu Rm R0 R1 Y Lim Fr. pose proof (deep_facts) as Fa. pose proof (proj1 Rg) as Big.
 unfold highBack. unfold lin3xw4_num.roomFor in Rm. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P (S i) n T g r ltac:(lia) ltac:(lia) N R4 Gu (proj1 Cb) Rm) as Rs. rewrite <-Q in Rs.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-S i)) by lia.
 exact (lin3xx3_fit.read_drops x0 mg P f m0 ms (2*P+2-S i) _ _ r y s X01 Fo R0 R1 All Tk T0 ltac:(lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
End Deep.
