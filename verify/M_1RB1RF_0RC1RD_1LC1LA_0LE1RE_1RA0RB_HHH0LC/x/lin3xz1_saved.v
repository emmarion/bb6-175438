(* lin3xz1_saved (stage lin3xz1, work/lin3xz1/gen12.py from lin3xy4_walk.saved_gen): THE ROW WITH ITS DEADLINE RAISED, MARKER 0 SAVED.
     saved_E   : lin3xy4_walk.saved_gen for a slot read by lin3xz1_walk.slotE (exit price bounded, not fixed);
     guard_one : the guards of the one visit at S x;   saved_raised : date x, last date S (S x), marker 0 of S x saved: exit f from every front.
   The row (d,r) and the date are arguments; no level, no cap, no test. *)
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
From L3 Require lin3xz1_walk lin3e766_growth lin3f56_lean lin3e729_row lin3e675_zero lin3e664_head.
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
Theorem saved_E S0 f mg fr lo hi : lin3xz1_walk.slotE P mg f S0 -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r x m) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) m (S0 T)).
Proof.
 intros Rd0 R0 R1 Lo Hi q s Q St.
 unfold rowGrow in *. unfold lin3e766_roll.afterPasses. pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv. assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia). rename Rd0 into Rd.
 assert (Et:exists a,m-S x=S a /\ m-x=S (S a)) by (exists (m-S x-1);lia). destruct Et as (a & Et & Et'). rewrite Et,Et' in *.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 assert (Sb:savedCount d r x (x/2) (S (S a))=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 rewrite Sa in Sv|-*. rewrite Sb in *. rewrite !Nat.mul_succ_l in Hi|-*.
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
 destruct (Rd y1 e2 ltac:(lia) ltac:(lia) Ar) as (o2 & l2 & e & y2 & Run3 & M3 & G1 & G0 & D2).
 do 3 eexists. exists y2.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers. rewrite D1,D2. reflexivity.
Qed.
End Walk.
Section One.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Rd : lin3e729_row.readyRow d r i x (S x).
Hypothesis X12 : 12<=x.
Hypothesis Lo : (dM d<lin3e570_row.rowPrice d r x)%Z.
Hypothesis Tg : lin3e725_tag.pricesFit d r (S x) (x/2).
Hypothesis W0 : 0<wideMarker d r (S x).
Theorem guard_one : lin3v13_scan.guardsV d r (S x) (x/2) 1.
Proof.
 destruct (Rd ltac:(lia)) as (V & L & Rp & Du & _ & Mk). pose proof (lin3e766_growth.restart_visits d r i x V L Rp Du Mk Lo 0) as Ke.
 intros a Ja. assert (a=0) by lia. subst a. cbv zeta. cbn [lin3e716_iter.savedCount] in Ke|-*. rewrite Nat.add_0_r in *. split;[exact W0|]. split;[exact Ke|]. split;[exact Tg|].
 right. split;[reflexivity|]. destruct Ke as (_ & Fit & _).
 unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit. destruct Fit as [X|[X Y]];[left;exact X|].
 destruct (Nat.lt_ge_cases (wideMarker d r (S x)) (x/2)) as [Lt|Ge];[left;exact Lt|right]. split;[apply Nat.le_antisymm;assumption|exact Y].
Qed.
Theorem saved_raised S0 f mg fr lo hi : 976<=dP d -> lin3f56_lean.clearOK d r (S x) -> lin3xz1_walk.slotE (dP d) mg f S0 -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r x (S (S x))+4<=limit (dP d) ->
 walkB mg (dP d) (fr,3) (f,3) lo hi (rowGrow d r x (S (S x))) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S (S x)) (S0 T)).
Proof.
 intros Big Cl Sl R0 R1 Lh Hh. destruct (Rd ltac:(lia)) as (_ & _ & Rp & _ & Li & _). destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 assert (La:0<wideMarker d r (S (S x)-1)) by (replace (S (S x)-1) with (S x) by lia;exact W0).
 assert (Gd:lin3v13_scan.guardsV d r (S x) (x/2) (S (S x)-S x)) by (replace (S (S x)-S x) with 1 by lia;exact guard_one).
 exact (saved_E d r x (S (S x)) Big Pl Ok ltac:(lia) La Gd S0 f mg fr lo hi Sl R0 R1 Lh Hh).
Qed.
End One.
