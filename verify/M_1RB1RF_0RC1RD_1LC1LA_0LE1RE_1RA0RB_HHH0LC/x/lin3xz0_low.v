(* lin3xz0_low (stage lin3xz0): THE WALK OF A ROW FROM ITS SECOND VISIT ON, over a slot that uses at most 3 P + 10 of the bank.
   lin3xy4_walk.saved_gen and lin3xx7_law.gone_gen count the row from its first date x (growth rowGrow d r x m), the form of a tape map.  A ledger row that carries is counted from S x: one term P + 3 less.
     slotLow   : what a register reads at such a slot;  gap_low : one gap X <= G <= 64 * 4^(Pnx P), residue 3, is one (gr = 1);
     saved_low : marker 0 saved at the last date;  gone_low : marker 0 spent there.   Even date x.  No level, no cap, no width. *)
From L3 Require lin3xv7_root lin3xs4_product lin3xs4_roots lin3e729_slots lin3x05_carry lin3x05_slot lin3x05_one lin3ya8_z_xt2_prod lin3ya8_z_xu3_core lin3xs6_z_f23_read lin3xs6_z_e714_reserve lin3xs6_z_e714_step lin3xs6_z_v13_slot lin3xs6_z_i42_link lin3xs6_z_f10_guard lin3xs4_parts lin3e83_law lin3x05_guard lin3i03_meter lin3e720_land lin3e707_cost lin3f27_link lin3xv7_num.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly.
From L3 Require Import lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e669_origin lin3e715_saved lin3e221_loop lin3e671_law lin3e259_index lin3e548_cut lin3e720_land lin3e724_origin lin3e668_law lin3e505_pay lin3e557_fields lin3e714_train lin3e27_geo lin3e257_gate lin3i09_slots lin3e549_second lin3e549_bounds lin3e507_seq lin3e551_gap lin3e38_k2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e107_cfold lin3e111_marg lin3i03_meter lin3e714_reserve lin3e735_full.
Local Opaque BQ.
Local Open Scope nat_scope.
Definition slotLow P mg f (S0:list run->list run) : Prop := exists gr,gr<=3*P+10 /\ 1<=gr /\ forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+gr<=limit P -> lin3ya8_z_xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG (mg+1) (Pnx P) (f,3) (y+gr) e /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Lemma gap_low mg P G y s : lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+1<=limit P -> lin3ya8_z_xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG (mg+1) (Pnx P) (lin3f27_link.FE,3) (y+1) e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros R0 R1 L G3 Gb Y Lim H. assert (M9:(0<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia). set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0. pose proof (lin3e707_cost.small_cost P (S y) ltac:(lia) ltac:(unfold limit in Lim;lia)) as S1.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 assert (Mk:exists a,lin3e93_sweep.vmk s G=Some a /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 Q) lin3e93_sweep.KE 1 (S y) (rN G) a).
 { destruct H as [H|H].
   - pose proof (lin3xs6_z_f23_read.lift_any mg (p4 P) Q lin3e93_sweep.KE 1 y 3 s ltac:(assumption) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3xs6_z_e714_step.bank_marker (mg+1) (p4 Q) lin3e93_sweep.KE 1 y 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];lia) ltac:(lia)).
   - pose proof (lin3xs6_z_f23_read.lift_any mg (p4 P) Q lin3e93_sweep.KV 1 (S y) 3 s ltac:(assumption) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3xs6_z_v13_slot.rejoin_any (mg+1) (p4 Q) 1 (S y) s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E & V). rewrite G3 in V.
 do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 1 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split;[replace (y+1) with (S y) by lia;exact V|]. intro X. reflexivity.
Qed.
Module Saved.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xx7_law lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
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
Section Walk.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation P := (dP d).
Hypothesis Big : 976<=P.
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Ok : lin3h97_row.rowOK d r (S x).
Hypothesis Jm : S x<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis Gd : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
(* marker 0 saved at the last date *)
Hypothesis Ev : x mod 2=0.
Theorem saved_low S0 f mg fr lo hi : slotLow P mg f S0 -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r (S x) m+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r (S x) m) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) m (S0 T)).
Proof.
 intros Rd0 R0 R1 Lo Hi q s Q St.
 unfold rowGrow in *. rewrite (lin3xd7_spent.half_evenS x Ev) in *. unfold lin3e766_roll.afterPasses. pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv. assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia). destruct Rd0 as (gr & G1 & G0 & Rd).
 assert (Et:exists a,m-S x=S a) by (exists (m-S x-1);lia). destruct Et as (a & Et). rewrite Et in *.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 rewrite Sa in *. rewrite !Nat.mul_succ_l in Hi|-*.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. destruct Tg as [Len Tg].
 set (c:=wideMarker d r (m-1)) in *. clearbody c.
 assert (Q64:64<=q) by (unfold Pnx in Lo;lia).
 destruct (gaps_G mg P (fr,3) _ q s R0 ltac:(lia) Tg Q64 ltac:(rewrite Len;lia) ltac:(rewrite Len;destruct c;cbn;[exact I|destruct fr;cbn;auto]) St) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (trainM_ok _ _ _ E1) as Run1.
 assert (Fc:exists f2 a0,gapsG (fr,3) c=(f2,3) /\ f2<>lin3f27_link.FV /\ gapAdjG (fr,3) c=a0 /\ a0<=1).
 { destruct c as [|c];[exfalso;lia|]. destruct fr;cbn;do 2 eexists;(split;[reflexivity|split;[discriminate|split;[reflexivity|lia]]]). }
 destruct Fc as (f2 & a0 & Fc & Nf & Ea & A1). rewrite Fc,Ea in M1.
 set (fb:=match f2 with lin3f27_link.F1=>true | _=>false end).
 assert (M0:funding mg fb P (q+c-a0) 3 e1) by (unfold fb,stateG in *;cbn [fst snd] in M1;destruct f2;[exact M1|exact M1|congruence]).
 destruct (lin3xs6_z_v13_scan.rewind_v d r (S x) Ok mg (S x) (x/2) (S a) ltac:(unfold rOK in R0;lia) (le_n _) Gd fb (q+c-a0) e1 ltac:(lia)
   ltac:(rewrite Sa,Nat.mul_succ_l;lia) M0) as (o1 & l1 & e2 & y1 & Run2 & M2 & Sz & D1).
 rewrite Sa,Nat.mul_succ_l in Sz.
 assert (Ar:lin3ya8_z_xu3_core.frontX 1 mg P y1 e2).
 { unfold lin3ya8_z_xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S x) (x/2))%bool;cbn [lin3xs6_z_v13_scan.endF] in M2;[right|left];exact M2. }
 destruct (Rd y1 e2 ltac:(lia) ltac:(lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers. rewrite D1,D2. reflexivity.
Qed.
End Walk.
End Saved.
Module Gone.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xx7_strip lin3xx7_link lin3xw4_visit lin3xw4_link lin3xw4_read lin3xw4_row lin3xw4b_link lin3xw4b_read lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xy0_read lin3xy0_link lin3xy0_row lin3xv4_link lin3e594_prefix lin3e725_tag lin3v13_scan lin3e716_iter lin3e716_turn lin3x92_cap lin3f56_lean lin3h97_row lin3exv_edge lin3e663_drift lin3e766_roll lin3xs6_z_f10_guard lin3xs6_z_i42_link lin3i03_meter lin3ya8_z_xu3_core lin3ya8_z_xv4_link lin3e666_tail lin3e674_clock lin3e729_caller lin3w11_rows lin3h78_wide lin3e305_room lin3i12_fee lin3e714_train lin3xu2_row lin3xu2_core lin3xu2_seed lin3e772_index lin3e774_residue lin3xw4_res lin3f27_link lin3e20_zone.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation StepM := lin3i03_meter.StepM.
Local Notation stateG := lin3xs6_z_i42_link.stateG.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Section Gone.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation P := (dP d).
Hypothesis Big : 976<=P.
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Rp : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis X12 : 12<=x.
Hypothesis Ev : x mod 2=0.
Hypothesis Jm : S x<m.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Hypothesis Gd0 : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Hypothesis Sp : lin3exv_edge.spentMark d r m.
Hypothesis Two : 1<wideMarker d r (m-1).
Hypothesis Dg : lin3e716_turn.digitOK d r m.
Hypothesis T0 : (0<=tollL P)%Z.
Theorem gone_low S0 f mg fr lo hi : slotLow P mg f S0 -> rOK mg -> rOK (mg+1) -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r (S x) (S m)+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r (S x) (S m)) 1 (fun T=>afterPasses d r (S x) (x/2) (S m) (S0 T)).
Proof.
 intros (gr & G1 & G0 & Rd) R0 R1 Nf Lo Hi q s Q St.
 pose proof Gd0 as Gd. assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 pose proof (lin3x92_cap.marker_gone d r m (proj1 Sp)) as W0.
 assert (Et:exists a,m-S x=S a) by (exists (m-S x-1);lia). destruct Et as (a & Et). rewrite Et in Gd.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. rewrite <-Sa in Tg.
 unfold lin3f27_link.rowGrow,lin3e766_roll.afterPasses in *. rewrite (lin3xd7_spent.half_evenS x Ev) in *. replace (S m-S x) with (S (S a)) in * by lia.
 rewrite (lin3xy0_link.saved_gone d r (S x) (x/2) m a ltac:(lia) W0) in *. rewrite (Nat.mul_succ_l (S a)) in Hi|-*.
 destruct (lin3xy0_read.gone_scan d r (S x) (x/2) m a mg fr q s R0 Big Pl Ok Cl Dg ltac:(lia) Gd Tg ltac:(rewrite Sa;exact Two) T0 Sp Nf ltac:(unfold Pnx in Lo;lia) ltac:(lia) St) as (o1 & l1 & e1 & y & Run1 & Ar & Ey & D1).
 destruct (Rd y e1 ltac:(lia) ltac:(lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 do 3 eexists. exists (y+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|]. split;[lia|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). etransitivity;[exact (D1 _)|]. rewrite D2. reflexivity.
Qed.
End Gone.
End Gone.
