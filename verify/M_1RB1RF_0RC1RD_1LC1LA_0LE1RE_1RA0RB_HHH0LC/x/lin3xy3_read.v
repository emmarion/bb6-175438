(* lin3xy3_read (stage lin3xy3; written by work/lin3xy3/gen.py from lin3xx7_read, itself from lin3xv7_root.rung_facts / rung_read): the tape cascadeBack P j at any price x at most AP, its numbers and its reading by the next pass. No level, no route. *)
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3xv7_three lin3xv7_root lin3xv7_read lin3f23_bottom lin3e723_intro lin3e722_price lin3e271_full lin3e42_fast lin3e39_sz lin3h97_link.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.

Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Module Drops.
From L3 Require lin3f79_base lin3xv7_num.
From Coq Require Import List Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require lin3d25_train lin3e0_fastphi lin3e111_int lin3e35_hcr lin3x11_debris.
From L3 Require Import lin3v13_slot lin3xs6_z_v13_slot lin3e735_full lin3xs6_z_e735_full lin3v07_zero lin3xs6_z_v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e77_real lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3xs6_z_e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3xs6_z_e714_train lin3e714_reserve lin3xs6_z_e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3ya8_z_xb8_zeron.
From L3 Require Import lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons.
From L3 Require Import lin3e131_tgw lin3e735_band.
From L3 Require Import lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep.
From L3 Require lin3xu3_num.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3xu3_core.
From L3 Require Import lin3ya8_z_xu3_core.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Import lin3xv7_read.
(* lin3xv7_read.read_drops asks for 4P+13 below the limit; 2P+13 is enough *)
Theorem read_drops x mg P m0 ms p G g1 r q s : x<=1 -> 512<=P -> rOK mg -> rOK (mg+1) -> Forall (markFit P) (m0::ms) -> markFit P G -> rN G=0 ->
 P/2<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+2*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros X01 L R0 R1 All Hg G0 Ph Sum (Gb & Gr & Gp) Q Lim H. set (C:=Pnx P) in *. cbn [length] in Sum. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (half_le P) as Hf.
 assert (Cost:forall j,j<=2*P+13 -> (BQ (q+j)<=p4 (P/2))%Z) by (intros j J;apply lin3xv7_num.cost_half;[exact L|lia]).
 inversion_clear All as [|? ? Hm Rest]. unfold markFit in Hm. fold C in Hm.
 assert (Mk:exists a,vmk s m0=Some a /\ margin (mg+1) (p4 C) KE x (S q) (rN m0) a).
 { pose proof (Cost 0 ltac:(lia)) as S0'. rewrite Nat.add_0_r in S0'. pose proof (Cost 1 ltac:(lia)) as S1'. rewrite Nat.add_1_r in S1'. destruct H as [H|H].
   - pose proof (lift_any mg (p4 P) C KE x q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (bank_marker (mg+1) (p4 C) KE x q 3 s m0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)).
   - pose proof (lift_any mg (p4 P) C KV x (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (rejoin_any (mg+1) (p4 C) x (S q) s m0 R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E1 & H1). assert (It:vitemV s (VW (WM m0))=Some a) by exact E1.
 destruct (marks_run x (mg+1) P ms R L Rest (S q) _ a ltac:(unfold C,Pnx in Q;lia) ltac:(lia) H1 G Hg G0 ltac:(lia)) as (o1 & l1 & b & S1 & H2 & D1). fold C in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 set (u:=S (S q+length ms)) in *. assert (U:u+p=q+(2*P+4)) by (unfold u;lia).
 assert (Six:(p4 (P/2)<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 C)%Z).
 { pose proof (lin3e35_hcr.pow4_L p) as E. rewrite <-p4_eq,p4S' in E. pose proof (lin3x11_debris.p4_mono p C ltac:(unfold C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono (P/2) p Ph) as M2.
   pose proof (big_price p ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 pose proof (Cost (2+length ms) ltac:(lia)) as B1. replace (q+(2+length ms)) with u in B1 by (unfold u;lia).
 pose proof (Cost (2*P+4) ltac:(lia)) as B2. pose proof (Cost (2*P+5) ltac:(lia)) as B3.
 destruct (child_word x (mg+1) C p u b g1 X01 R1 ltac:(unfold C,Pnx;lia) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));unfold C,Pnx;lia) ltac:(unfold C,Pnx in Q;lia)
   ltac:(lia) ltac:(lia) (proj2 Six) Gb ltac:(rewrite U;lia) ltac:(replace (u+p+1) with (q+(2*P+5)) by lia;lia) H2) as (l2 & c & S4 & H3).
 rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) (StepX_trans _ _ _ _ _ _ _ _ S1 S4))|].
 split;[replace (q+2*P+6+x) with (u+p+2+x) by lia;exact H3|].
 intro T. cbn [app trailRuns den]. rewrite D1,sRuns_den. rewrite WOv_fzB by (pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia). reflexivity.
Qed.
End Drops.
Section Low.
Variables (P h j:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+j<P)%nat.
Hypothesis J2 : (j<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Cap : (x<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P x e a b.
Hypothesis On : onStrip P j x.
Theorem low_facts :
 let '(ws,(q,n,T,v)):=cascade P j x in
 length ws=j /\ 1<=n<=P /\ q=P-j+(P-n) /\ Forall (lin3xv7_read.markFit P) (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) /\
 lin3xv7_read.markFit P (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P j x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 destruct Sl as (e & a & b & Sl0).
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 assert (Lo:(p4 (P/2)+2<=6*Z.of_N (LpN (P-j))+2)%Z).
 { pose proof (lin3e35_hcr.pow4_L (P-j)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono (P/2) (P-j) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-j)). pose proof (lin3e35_kap.LpN_lin (P-j)). lia. }
 pose proof (lin3xu9_visit.slot_visit _ lin3xu9_res.res_good P h x a b e j (p4 (P/2)+2)%Z (64*p4 (Pnx P))%Z Rg ltac:(lia) J (lin3xu9_cast.fam_windowed P h x W) Sl0 On Lo
   ltac:(lia) ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All) & _). pose proof Fl as (Len & _ & _ & N & Q & _).
 destruct (lin3xv7_num.lowered_band P j x ltac:(lia) X3 On) as (_ & LoY & _).
 assert (Y0:(0<=lowered P j x)%Z) by (unfold lin3e772_index.chargeAt in LoY;lia).
 destruct (lin3xv7_num.rung_token P j x n T ws q v Rg Ch M4 ltac:(lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[lia|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - rewrite Forall_map. eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xv7_read.markFit. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg (P/2));lia). lia.
 - unfold lin3xv7_read.markFit. rewrite (lin3xv7_root.p4_scale P) in Tk. lia.
 - exact (lin3xv7_num.lowered_stop P j x n T ws q v ltac:(lia) ltac:(lia) X3 On Fl Nl).
Qed.
Definition roomFor (g:N) (r:nat) : Prop := let '(_,(_,n,T,_)):=cascade P j x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
Theorem room_two g : (446*(scale P*scale P)<=Z.of_N g)%Z -> (Z.of_N g<=64*p4 (Pnx P))%Z -> rN g=3 -> roomFor g 3.
Proof.
 intros Fl Fu Fr. unfold roomFor. pose proof low_facts as Fa. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
 exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr Cb C4).
Qed.
Theorem room_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> (150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P)%Z -> roomFor (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec Xl. unfold roomFor. pose proof low_facts as Fa.
 destruct (lin3xv7_num.lowered_band P j x ltac:(lia) X3 On) as (Y3 & LoY & _). pose proof (scale_pos P) as Xp.
 assert (Y0:(0<=lowered P j x)%Z).
 { pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in NA,Bg. unfold lin3e772_index.chargeAt in LoY. lia. }
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St).
 exact (lin3xv7_three.three_room P b c _ n T RA Ch M4 Eb Ec Y3 Y0 LoY Xl Sk St).
Qed.
Theorem low_read x0 mg g r y s : x0<=1 -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> roomFor g r ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+2*P+13<=limit P -> lin3ya8_z_xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros X01 R4 Gu Rm R0 R1 Y Lim Fr. pose proof low_facts as Fa. pose proof (proj1 Rg) as Big. unfold roomFor in Rm.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P j n T g r ltac:(lia) ltac:(lia) N R4 Gu (proj1 Cb) Rm) as Rs. rewrite <-Q in Rs.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=S j) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-j)) by lia.
 exact (Drops.read_drops x0 mg P m0 ms (2*P+2-j) _ _ r y s X01 ltac:(lia) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
End Low.
