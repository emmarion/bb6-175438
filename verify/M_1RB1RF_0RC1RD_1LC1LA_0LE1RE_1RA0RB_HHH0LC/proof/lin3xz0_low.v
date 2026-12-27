From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil
 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e27_to_e28_merge e27_to_xv8_fall e305_to_e311_small e30_to_e40_chk e318_to_e675_turn
 e331_pack_to_pack e343_to_e695_law e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e547_to_h17_limit e565_to_exv_law e648_to_x93_return e650_to_xv4_visit
 e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e713_to_e722_cap e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space
 e734_to_x03_tape e735_band_to_full e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e764_to_xy4_read e774_to_xf2_cut e775_to_xu2_fall
 e83_to_e89_tokj e84_to_e714_step e93_to_e612_life ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid
 f14_to_v16_word f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i12_to_w12_guards i24_to_x05_three
 v18_to_xf4_cut w14_to_xf5_mark w22_to_xh1_guard x11_to_xv9_layers x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod xs7_to_xw4_visit
 xv4_to_ya4_high0 xv9_to_xw4b_read.
From L3 Require lin3e318_three.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e9_inv lin3e16_child lin3e229_hit lin3e724_tok lin3e93_sweep lin3e724_poly lin3e221_loop lin3e27_geo lin3r_rules.
Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit
 lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro
 lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist
 lin3e669_origin lin3e715_saved lin3e221_loop lin3e671_law lin3e259_index lin3e548_cut lin3e720_land lin3e724_origin lin3e668_law lin3e505_pay
 lin3e557_fields lin3e714_train lin3e27_geo lin3e257_gate lin3i09_slots lin3e549_second lin3e549_bounds lin3e507_seq lin3e551_gap lin3e38_k2
 lin3r_rules lin3b2_rle lin3e17_val lin3e107_cfold lin3e111_marg lin3i03_meter lin3e714_reserve lin3e735_full.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker BQ.
(* The walk of a row from its second visit on, over a slot that uses at most 3 P + 10 of the bank.
   lin3xy4_walk.saved_gen and lin3xx7_law.gone_gen count the row from its first date x (growth rowGrow d r x m), the form of a tape map. A carrying row is counted from S x: one term P + 3 less.
     slotLow   : what a register reads at such a slot;  gap_low : one gap X <= G <= 64 * 4^(Pnx P), residue 3, is one (gr = 1);
     saved_low : marker 0 saved at the last date;  gone_low : marker 0 spent there.   Even date x. *)
Definition slotLow P mg f (S0:list run->list run) : Prop := exists gr,gr<=3*P+10 /\ 1<=gr /\ forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+gr<=limit P -> lin3xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG (mg+1) (Pnx P) (f,3) (y+gr) e /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Lemma gap_low mg P G y s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+1<=limit P -> lin3xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG (mg+1) (Pnx P) (lin3f27_link.FE,3) (y+1) e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros R0 R1 L G3 Gb Y Lim H. assert (M9:(0<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia). set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0. pose proof (lin3e707_cost.small_cost P (S y) ltac:(lia) ltac:(unfold limit in Lim;lia)) as S1.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 assert (Mk:exists a,lin3e93_sweep.vmk s G=Some a /\ lin3e714_reserve.margin (mg+1) (p4 Q) lin3e93_sweep.KE 1 (S y) (rN G) a).
 { destruct H as [H|H].
   - pose proof (lin3f23_read.lift_any mg (p4 P) Q lin3e93_sweep.KE 1 y 3 s ltac:(assumption) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3e714_step.bank_marker (mg+1) (p4 Q) lin3e93_sweep.KE 1 y 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];lia) ltac:(lia)).
   - pose proof (lin3f23_read.lift_any mg (p4 P) Q lin3e93_sweep.KV 1 (S y) 3 s ltac:(assumption) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3v13_slot.rejoin_any (mg+1) (p4 Q) 1 (S y) s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E & V). rewrite G3 in V.
 do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 1 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split;[replace (y+1) with (S y) by lia;exact V|]. intro X. reflexivity.
Qed.
Module Saved.
From BusyCoq Require BB62 Individual62 TM.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e41_tow lin3e93_sweep.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3e717_paid
 lin3e93_sweep.
Import ListNotations.
From L3 Require lin3e93_sweep.
Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require lin3e93_sweep.
Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3e93_sweep.
Import lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape.
Import lin3v11_tie lin3v11_tierows lin3v13_link lin3x92_scan.
From L3 Require lin3e9_unit.
From L3 Require lin3e724_tok lin3e9_unit.
Import lin3xv4_link.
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
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by (clear - Et Hx Jm Last Sv;lia). destruct Tg as [Len Tg].
 set (c:=wideMarker d r (m-1)) in *. clearbody c.
 assert (Q64:64<=q) by (unfold Pnx in Lo;lia).
 destruct (gaps_G mg P (fr,3) _ q s R0 ltac:(clear - Big;lia) Tg Q64 ltac:(rewrite Len;(clear - Big Hi Jm Last Q Sv;lia)) ltac:(rewrite Len;destruct c;cbn;[exact I|destruct fr;cbn;auto]) St) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (trainM_ok _ _ _ E1) as Run1.
 assert (Fc:exists f2 a0,gapsG (fr,3) c=(f2,3) /\ f2<>lin3f27_link.FV /\ gapAdjG (fr,3) c=a0 /\ a0<=1).
 { destruct c as [|c];[exfalso;lia|]. destruct fr;cbn;do 2 eexists;(split;[reflexivity|split;[discriminate|split;[reflexivity|(clear;lia)]]]). }
 destruct Fc as (f2 & a0 & Fc & Nf & Ea & A1). rewrite Fc,Ea in M1.
 set (fb:=match f2 with lin3f27_link.F1=>true | _=>false end).
 assert (M0:funding mg fb P (q+c-a0) 3 e1) by (unfold fb,stateG in *;cbn [fst snd] in M1;destruct f2;[exact M1|exact M1|congruence]).
 destruct (lin3v13_scan.rewind_v d r (S x) Ok mg (S x) (x/2) (S a) ltac:(unfold rOK in R0;lia) (le_n _) Gd fb (q+c-a0) e1 ltac:(lia)
   ltac:(rewrite Sa,Nat.mul_succ_l;lia) M0) as (o1 & l1 & e2 & y1 & Run2 & M2 & Sz & D1).
 rewrite Sa,Nat.mul_succ_l in Sz.
 assert (Ar:lin3xu3_core.frontX 1 mg P y1 e2).
 { unfold lin3xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S x) (x/2))%bool;cbn [lin3v13_scan.endF] in M2;[right|left];exact M2. }
 destruct (Rd y1 e2 ltac:(clear - A1 Big Jm Last Lo Q Q64 Sv Sz;lia) ltac:(clear - Ea G1 Hi Jm Last Q Q64 Sz;lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3|]. split;[lia|]. split;[(clear - Ea G1 Jm Last Q64 Sz;lia)|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers. rewrite D1,D2. reflexivity.
Qed.
End Walk.
End Saved.
Module Gone.
From BusyCoq Require BB62 Individual62 TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e41_tow.
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind
 lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation FV := lin3f27_link.FV.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3xv4_link.walkB.
Local Notation rOK := lin3f10_guard.rOK.
Local Opaque tollL valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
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
