From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3e775_seed lin3h78_wide lin3xe3_num lin3xu9_mark lin3e724_tok lin3xv7_three lin3xv7_root lin3xw4_visit lin3e776_enough lin3e722_price lin3e271_full lin3e42_fast lin3e39_sz.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xw4_num (stage lin3xw4): THE NUMBERS OF THE DEEP TAPE ON STRIP S i, i a variable.  No row, no level, no old base.
   overrun_edge : question (b) of the task: the lean premise overrun P x <= 0 is 6 x >= 52 X - 18 P - 19, i.e. x >= 26/3 X - 3 P - 19/6
   deep_facts   : i + 2 markers in range, the token 0 mod 4, the bill at most 274 X^2 and 0 mod 4; the short word has size 2 P + 1 - i
   room_two     : the rest of a fee 3 mod 4 (date 2 mod 4) holds the word
   room_zero    : the rest of a fee 1 mod 4 (date 0 mod 4) holds the word ON EVERY STRIP S i: the lowered charge is at most 25.47 X, the word needs at most 26.66 X.  So the collision cell of lin3xs8 / lin3xw2 does not occur here. *)
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Open Scope Z_scope.
Theorem overrun_edge P x : RegSz P -> (lin3xe3_num.overrun P x<=0 <-> 52*4^Z.of_nat P-18*Z.of_nat P-19<=6*x).
Proof.
 intro R. pose proof (lin3h78_wide.toll_form _ R) as T. pose proof (lin3xe3_num.six_val P) as S6. pose proof (lin3e38_sz.L_A P R) as L. unfold lin3xe3_num.overrun. lia.
Qed.
(* the price of a strip, in X *)
Lemma strip_price P i x : (S (S i)<=S P)%nat -> onStrip P (S i) x -> 352*scale P<15*chargeAt P x<512*scale P /\ 15*chargeAt P (lowered P (S i) x)<=382*scale P.
Proof.
 intros J (Lo & Hi). pose proof (raise_closed (S i) P ltac:(lia)) as R1. pose proof (raise_closed (S (S i)) P ltac:(lia)) as R2. pose proof (scale_pos P) as X0.
 pose proof (lowered_seed P (S i) x) as E. rewrite (raise_last (S i) P ltac:(lia)),Z.add_assoc,<-E in Hi. rewrite <-E in Lo.
 pose proof (lin3xu9_mark.scale_mono (P-S i) (P-1) ltac:(lia)) as M. assert (E1:scale P=4*scale (P-1)) by (rewrite <-scaleS;f_equal;lia).
 replace (S P-S i)%nat with (S (P-S i)) in R1 by lia. rewrite !scaleS in *. pose proof (scale_pos (P-S i)) as Y0. pose proof (scale_pos (S P-S (S i))) as Z0'.
 replace (S P-S (S i))%nat with (P-S i)%nat in R2 by lia. unfold lin3e775_seed.lowStart in *. lia.
Qed.
Section Deep.
Variables (P h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : x mod 4=3.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
Theorem deep_facts :
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length ws=i /\ (1<=n<=P)%nat /\ q=(P-S i+(P-n))%nat /\ Forall (lin3xv7_read.markFit P) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xv7_read.markFit P (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0%nat /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0 /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 destruct Sl as (a & b & G & Sl').
 pose proof (proj1 Rg) as Big0. destruct (strip_price P i x ltac:(lia) On) as ((X1 & X2) & Xl).
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P))) by apply lin3xu3_num.pnx_big.
 assert (Sq:1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P)) by (split;nia).
 assert (Pw:p4 (P/2)+2<=6*Z.of_N (LpN (P-S i))+2).
 { pose proof (lin3e35_hcr.pow4_L (P-S i)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono (P/2) (P-S i) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-S i)). pose proof (lin3e35_kap.LpN_lin (P-S i)). lia. }
 unfold lin3e772_index.chargeAt in X1,X2.
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P h x a b G i (p4 (P/2)+2) (64*p4 (Pnx P)) H2 J (lin3xu9_cast.fam_windowed P h x W) Sl' On Pw
   ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All)). pose proof Fl as (Len & _ & _ & N & Q & _). cbn [length] in Len.
 destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (_ & LoY & _).
 assert (Y0:0<=lowered P (S i) x) by (unfold lin3e772_index.chargeAt in LoY;lia).
 destruct (lin3xv7_num.rung_token P (S i) x n T (sixLabel P::ws) q v Rg Ch M4 ltac:(lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[lia|]. split;[exact N|]. split;[lia|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - assert (All2:Forall (fun m=>p4 (P/2)+2<=m<=64*p4 (Pnx P)) (List.app (sixLabel P::ws) [v])).
   { cbn [app]. constructor;[|exact All]. unfold sixLabel. lia. }
   rewrite Forall_map. eapply Forall_impl;[|exact All2]. intros m Hm. unfold lin3xv7_read.markFit. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg (P/2));lia). lia.
 - unfold lin3xv7_read.markFit. rewrite (lin3xv7_root.p4_scale P) in Tk. lia.
 - exact (lin3xv7_num.lowered_stop P (S i) x n T (sixLabel P::ws) q v ltac:(lia) ltac:(lia) X3 On Fl Nl).
Qed.
Definition roomFor (g:N) (r:nat) : Prop := let '(_,(_,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
Theorem room_two g : 446*(scale P*scale P)<=Z.of_N g -> Z.of_N g<=64*p4 (Pnx P) -> rN g=3%nat -> roomFor g 3.
Proof.
 intros Fl Fu Fr. unfold roomFor. pose proof deep_facts as Fa. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
 exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr Cb C4).
Qed.
Theorem room_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> roomFor (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec. unfold roomFor. pose proof deep_facts as Fa. destruct (strip_price P i x ltac:(lia) On) as (_ & Xl).
 destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (Y3 & LoY & _). pose proof (scale_pos P) as X0.
 assert (Y0:0<=lowered P (S i) x).
 { pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P) with (scale P) in NA,Bg. unfold lin3e772_index.chargeAt in LoY. lia. }
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St).
 exact (lin3xv7_three.three_room P b c _ n T RA Ch M4 Eb Ec Y3 Y0 LoY ltac:(lia) Sk St).
Qed.
End Deep.
