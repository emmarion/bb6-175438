(* lin3ze2_deep (stage lin3ze2; work/lin3ze2/gen_words.py from lin3xz1_band.Strip): THE STRIPS OF THE BAND OVER AP READ BY THE CHILD FROM ITS FRONT F1 (K1, HEAD 1); exit as from FE.   Every size; no row, no level, no test. *)
From L3 Require lin3xz1_drops lin3ze2_drops lin3xz3_deep.
From L3 Require Import lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
From L3 Require lin3f79_base lin3x48_law lin3xs6_z_f27_link.

From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3xx7_strip lin3xv7_root lin3xw4_read lin3xw4_num lin3xw4_visit lin3xv7_three lin3xv7_root lin3xv7_read lin3f23_bottom lin3e723_intro lin3e722_price lin3e271_full lin3e42_fast lin3e39_sz lin3h97_link.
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
Local Notation StepM := lin3i03_meter.StepM.
Local Notation vitemVM_ok := lin3i03_meter.vitemVM_ok.
Local Notation stateG := lin3xs6_z_i42_link.stateG.
Section Deep.
Variables (P f h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i+f<=P)%nat.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
Local Notation grow1 b := (match b with None => 2*P+6 | Some _ => 4*P+13 end).
Theorem deep_read1 mg g r y s : r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xw4_num.roomFor P i x g r ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> margin mg (p4 P) K1 1 y 3 s ->
 exists o l e,lin3f79_base.StepOKL s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 1 (y+2*P+6) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros R4 Gu Rm R0 R1 Y Lim Fr. pose proof (lin3xz3_deep.deep_facts P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as Fa. pose proof (proj1 Rg) as Big.
 unfold highBack. unfold lin3xw4_num.roomFor in Rm. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P (S i) n T g r ltac:(lia) ltac:(lia) N R4 Gu (proj1 Cb) Rm) as Rs. subst q.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (P-S i+(P-n)+n+3) with (S (2*P+2-S i)) by lia.
 exact (lin3ze2_drops.read_drops1 mg P f m0 ms (2*P+2-S i) _ _ r y s Big Fo ltac:(exact (lin3xz1_drops.rung_up P (S i) g n T ltac:(lia) N ltac:(lia) Gu (proj1 Cb))) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
Theorem deep_read_slot1 mg g b y s : lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> lin3xw4_read.deepRead P i x g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> margin mg (p4 P) K1 1 y 3 s ->
 exists o l e,lin3f79_base.StepOKL s o l e /\ lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) (lin3xw4_read.frontD b) (y+grow1 b) e /\
  forall R,den (highBack P i x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Gu & Rd) Y Lim Fr. pose proof (proj1 Rg) as Big. destruct b as [gf|].
 - destruct Rd as (Rm & Pb & Rb).
   destruct (deep_read1 mg g 1 y s ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   assert (R:(1<=mg+1)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 1 (y+2*P+6) e1 gf ltac:(lia) R ltac:(lia) M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ S1 (lin3f79_base.vitemVC_okL _ _ _ It))|]. split.
   + unfold lin3xw4_read.frontD. replace (y+(4*P+13)) with (y+2*P+6+1+(2*P+3)+3) by lia. exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct (deep_read1 mg g 3 y s ltac:(lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. unfold lin3xw4_read.frontD. replace (y+(2*P+6)) with (y+2*P+6) by lia. exact M1.
Qed.
End Deep.
