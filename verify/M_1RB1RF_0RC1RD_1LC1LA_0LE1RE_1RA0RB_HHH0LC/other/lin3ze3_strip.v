(* lin3ze3_strip (stage lin3ze3; written by work/lin3ze3/gen_strip.py): THE SLOT OF AN UNPAID ROW AT AN EVEN DATE ON A STRIP, PRICE AT MOST AP (lin3xz1_strip.lowEdge), READ BY THE CHILD (StepOKL).
   low_read_slot0 : the strip word from KE or KV, head 0 (from lin3xx7_read.low_read at head 0);   low_short : both readings lin3ya4_short0 asks for, exit front deepFront x both times (from F1: lin3ze2_drops.low_read_slot1).
   Every row, strip n an argument.  No level, no cap, no test. *)
From L3 Require lin3ze2_child1 lin3ze2_drops lin3xz1_strip lin3f79_base lin3f23_bottom.
From L3 Require lin3xz1_drops lin3xz1_walk.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3xx7_strip lin3xx7_read lin3xd0_row lin3xt9_core lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_link lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
From L3 Require Import lin3ya8_z_xv4_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation deepFront := lin3xw4_link.deepFront.
Local Notation K1 := lin3e93_sweep.K1.
Section Word.
Variables (P h j:nat) (x:Z).
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Ch : lin3e39_sz.ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+j<P)%nat.
Hypothesis J2 : (j<=P/2)%nat.
Hypothesis W : lin3xu2_seed.windowed P h x.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Cap : (x<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P x e a b.
Hypothesis On : lin3xu2_core.onStrip P j x.
Theorem low_read_slot0 mg g b y s : rOK mg -> rOK (mg+1) -> lin3xx7_read.lowRead P j x g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 0 mg P y s ->
 exists o l e,lin3f79_base.StepOKL s o l e /\ lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) (lin3xw4_read.frontD b) (y+(match b with None => 2*P+6 | Some _ => 4*P+13 end)) e /\
  forall R,den (lin3xu2_row.cascadeBack P j x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Gu & Rd) Y Lim Fr. pose proof (proj1 Rg) as Big. destruct b as [gf|].
 - destruct Rd as (Rm & Pb & Rb).
   destruct (lin3xx7_read.low_read P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On 0 mg g 1 y s ltac:(lia) ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   replace (y+2*P+6+0) with (y+2*P+6) in M1 by lia.
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   assert (R:(1<=mg+1)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 1 (y+2*P+6) e1 gf ltac:(lia) R ltac:(lia) M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ S1 (lin3f79_base.vitemVC_okL _ _ _ It))|]. split.
   + unfold lin3xw4_read.frontD. replace (y+(4*P+13)) with (y+2*P+6+1+(2*P+3)+3) by lia. exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct (lin3xx7_read.low_read P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On 0 mg g 3 y s ltac:(lia) ltac:(lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. unfold lin3xw4_read.frontD. replace (y+(2*P+6)) with (y+2*P+6+0) by lia. exact M1.
Qed.
End Word.
Section Low.
Variables (d:ldat) (r:Z) (x i n:nat).
Hypothesis H : lin3xz1_strip.lowEdge d r x i n.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n) d y (lin3e729_caller.returnFields d r x)).
Theorem low_short mg : rOK mg -> rOK (mg+1) -> lin3ya4_short0.zeroReadX P (deepFront x) slot mg /\ lin3ya4_short0.oneRead P (deepFront x) slot mg.
Proof.
 intros R0 R1. pose proof (lin3xz1_strip.l_low_slot d r x i n H) as Hs. pose proof (lin3xz1_strip.l_row_mod d r x i n H) as X3. destruct (lin3xz1_strip.l_slot_deep d r x i n H) as (js & g & b & F & _ & Dr & Ff).
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & Y1 & _ & (_ & Ld & On & H2 & J & J2 & W) & _). pose proof (proj1 (proj1 RA)) as Big.
 assert (Gr:1<=match b with None => 2*P+6 | Some _ => 4*P+13 end<=4*P+13) by (destruct b;lia).
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff. split.
 - apply lin3ze2_child1.zero_read. intros q s Q1 Q2 Fr.
   destruct (low_read_slot0 P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 J J2 W (Z.lt_le_incl _ _ Y1) Ld Hs (proj1 On) mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
   exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. split;[lia|]. split;[lia|exact E].
 - apply lin3ze2_child1.one_read. intros q s Q1 Q2 Fr.
   destruct (lin3ze2_drops.low_read_slot1 P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 J J2 W (Z.lt_le_incl _ _ Y1) Ld Hs (proj1 On) mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
   exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. split;[lia|]. split;[lia|exact E].
Qed.
End Low.
