(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e27_to_xv8_fall e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core
 e445_to_i49_final e448_to_f23_slots e491_to_e706_join e522_to_e566_weight e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row
 e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap e725_space_to_space e734_to_x03_tape e735_to_xv5_poly e741_to_v11_wordall
 e774_to_xf2_cut e775_to_xu2_fall ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core exv_to_exv_rows exv_to_xy0_read f17_to_h93_rows f56_to_xe5_cut
 h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i12_to_w12_guards w14_to_xf5_mark x11_to_xv9_layers x11_to_xx1_num xd0_to_zg_restnum
 xf1_to_xz3_deep xs7_to_xw4_visit xv4_to_ya4_high0 xz1_to_zg_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xz1_walk.
(* The row whose date is one before its last date.  The row (d,r) and the date x are arguments; the slot S0 is any slot that a register reads.
   slotF1     : the slot S0 is read from the front F1, exit f1 (lin3xx7_law.slotRead: from FE, or from KV one later, exit f).
   zero_walk  : last date S x, no layer after the visit: x/2 saved gaps, then the slot; the exit front depends on the entry front (edgeF f f1).
   raised_walk: last date S (S x): one layer, marker 0 of S x gone; then the slot from FE; every entry front but FV, exit f.  Marker 0 saved: lin3xy4_walk.saved_gen. *)
(* a slot read from FE (or from KV, one later), and from F1: the exit price is bounded, not fixed (lin3xx7_law.slotRead fixes it) *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition readsTo P mg f (S0:list run->list run) (y:nat) (s:lin3e93_sweep.sst) : Prop := exists o l e y1,StepM s o l e /\ stateG (mg+1) (Pnx P) (f,3) y1 e /\ y<=y1+1 /\ y1<=y+4*P+13 /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Definition slotE P mg f S0 : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 mg P y s -> readsTo P mg f S0 y s.
Definition slotF1 P mg f1 S0 : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) y s -> readsTo P mg f1 S0 y s.
Lemma slotE_of P mg f S0 : lin3xx7_law.slotRead P mg f S0 -> slotE P mg f S0.
Proof. intros (gr & G1 & G0 & Rd) y s Lo Hi A. destruct (Rd y s Lo Hi A) as (o & l & e & B & C & D). exists o,l,e,(y+gr). split;[exact B|]. split;[exact C|]. split;[lia|]. split;[lia|exact D]. Qed.
Lemma slotF1_of P mg f1 S0 : lin3xz1_drops.f1Read 1 P mg f1 S0 -> slotF1 P mg f1 S0.
Proof. intros A y s Lo Hi H. destruct (A y s Lo Hi H) as (o & l & e & y1 & B1 & B2 & B3 & B). exists o,l,e,y1. split;[exact B1|]. split;[exact B2|]. split;[lia|exact B]. Qed.
(* the ordinary slots: fields that lin3i44_link and lin3v11_tie read *)
Lemma plain_E P mg v f : 128<=P -> rOK mg -> rOK (mg+1) -> botOKG P (lin3f27_link.FE,3) v -> botG (lin3f27_link.FE,3) v=(f,3) -> slotE P mg f (lin3e729_slots.slotRuns P v).
Proof.
 intros L R0 R1 Bg Fb y s Lo Hi A.
 assert (B:exists o l e y1,StepM s o l e /\ stateG (mg+1) (Pnx P) (botG (lin3f27_link.FE,3) v) y1 e /\ y<=y1+1 /\ y1<=y+3*P+9 /\ forall T,den (lin3e729_slots.slotRuns P v T) 0inf=o (den T 0inf)).
 { destruct A as [A|A].
   - exact (lin3i44_link.bottom_linkG mg P (lin3f27_link.FE,3) v y s R0 R1 L Bg Lo ltac:(lia) A).
   - exact (lin3v13_slot.bottom_linkV mg P v y s R0 R1 L Bg Lo ltac:(lia) A). }
 destruct B as (o & l & e & y1 & B1 & B2 & B3 & B4 & B5). rewrite Fb in B2. exists o,l,e,y1. split;[exact B1|]. split;[exact B2|]. split;[exact B3|]. split;[lia|exact B5].
Qed.
Lemma plain_F1 P mg v f1 : 128<=P -> rOK mg -> rOK (mg+1) -> botOKG2 P (lin3f27_link.F1,3) v -> botG2 (lin3f27_link.F1,3) v=(f1,3) -> slotF1 P mg f1 (lin3e729_slots.slotRuns P v).
Proof.
 intros L R0 R1 Bg Fb y s Lo Hi A. destruct (lin3v11_tie.bottom_linkG2 mg P (lin3f27_link.F1,3) v y s R0 R1 L Bg Lo ltac:(lia) A) as (o & l & e & y1 & B1 & B2 & B3 & B4 & B5).
 rewrite Fb in B2. exists o,l,e,y1. split;[exact B1|]. split;[exact B2|]. split;[exact B3|]. split;[lia|exact B5].
Qed.
Definition edgeF (f f1:lin3f27_link.front) (fr:lin3f27_link.front) : lin3f27_link.front := match fr with lin3f27_link.F1 => f1 | _ => f end.
Section Walk.
Variables (d:ldat) (r:Z) (x:nat).
Local Notation P := (dP d).
Hypothesis Big : 976<=P.
Hypothesis X2 : 4<=x.
(* the saved gaps are the markers of the date x *)
Hypothesis Tg : lin3e725_tag.pricesFit d r (S x) (x/2).
Theorem zero_walk S0 f f1 mg fr lo hi : slotE P mg f S0 -> slotF1 P mg f1 S0 -> rOK mg -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S x)+4<=limit P ->
 walkB mg P (fr,3) (edgeF f f1 fr,3) lo hi (rowGrow d r x (S x)) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (S0 T)).
Proof.
 intros Rd Rd1 R0 Lo Hi q s Q St.
 assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia). assert (H1:2<=x/2) by (apply (Nat.div_le_lower_bound x 2 2);lia).
 unfold rowGrow,lin3e766_roll.afterPasses in *. replace (S x-x) with 1 in * by lia. rewrite Nat.sub_diag. cbn [savedCount rearAfter]. rewrite Nat.mul_1_l in *.
 destruct Tg as [Len Tg']. set (c:=x/2) in *. set (w:=savedCount d r x c 1) in *. clearbody c w.
 assert (Q64:64<=q) by (unfold Pnx in Lo;lia).
 destruct (gaps_G mg P (fr,3) _ q s R0 ltac:(lia) Tg' Q64 ltac:(rewrite Len;lia) ltac:(rewrite Len;destruct c;cbn;[exact I|destruct fr;cbn;auto]) St) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (trainM_ok _ _ _ E1) as Run1.
 assert (Rest:exists o l e y0,StepM e1 o l e /\ stateG (mg+1) (Pnx P) (edgeF f f1 fr,3) y0 e /\ q<=y0 /\ y0<=q+c+4*P+13 /\ forall R,den (S0 R) 0inf=o (den R 0inf)).
 { destruct c as [|c];[exfalso;lia|]. destruct fr;cbn [gapsG gapAdjG fst snd Nat.eqb edgeF] in M1|-*.
   - destruct (Rd (q+S c-0) e1 ltac:(lia) ltac:(lia) (or_introl M1)) as (o & l & e & y1 & A & B & C1 & C2 & D). exists o,l,e,y1. split;[exact A|]. split;[exact B|]. split;[lia|]. split;[lia|exact D].
   - destruct (Rd1 (q+S c-0) e1 ltac:(clear - H1 Lo Q Q64;lia) ltac:(clear - H1 Hi Q Q64;lia) M1) as (o & l & e & y1 & A & B & C1 & C2 & D). exists o,l,e,y1. split;[exact A|]. split;[exact B|]. split;[lia|]. split;[lia|exact D].
   - destruct (Rd (q+S c-1) e1 ltac:(lia) ltac:(lia) (or_introl M1)) as (o & l & e & y1 & A & B & C1 & C2 & D). exists o,l,e,y1. split;[exact A|]. split;[exact B|]. split;[(clear - C1 H1 Q64;lia)|]. split;[lia|exact D]. }
 destruct Rest as (o2 & l2 & e & y0 & Run2 & M2 & A1 & A2 & D2).
 do 3 eexists. exists y0. split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2. reflexivity.
Qed.
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Rp : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Hypothesis Dg : lin3e716_turn.digitOK d r (S x).
Theorem raised_walk S0 f mg fr lo hi : slotE P mg f S0 -> lin3exv_edge.spentMark d r (S x) -> fr<>lin3f27_link.FV -> rOK mg -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S (S x))+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r x (S (S x))) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S (S x)) (S0 T)).
Proof.
 intros Rd (Ov & C64 & _) Nf R0 Lo Hi q s Q St.
 pose proof (lin3x92_cap.marker_gone d r (S x) Ov) as W0.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (_ & Hm & He).
 assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia). assert (H1:2<=x/2) by (apply (Nat.div_le_lower_bound x 2 2);lia).
 unfold rowGrow,lin3e766_roll.afterPasses in *. replace (S (S x)-x) with 2 in * by lia. replace (S (S x)-S x) with 1 by lia.
 assert (Sa:savedCount d r x (x/2) 2=0) by (cbn [savedCount];replace (x+1) with (S x) by lia;exact W0).
 assert (Sb:savedCount d r (S x) (x/2) 1=0) by (cbn [savedCount];rewrite Nat.add_0_r;exact W0). rewrite Sa in *. rewrite Sb.
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:funding mg fb P q 3 s) by (unfold fb,stateG in *;cbn [fst snd] in St;destruct fr;[exact St|exact St|congruence]).
 assert (T0:(0<=tollL P)%Z) by (clear -Rp;destruct Rp as (_ & _ & Y0 & Y1 & Y2 & _);lia).
 destruct (lin3xf5_scan.gone_zero d r (S x) mg fb (S x) (x/2) q 3 s ltac:(unfold rOK in R0;(clear - R0;lia)) ltac:(clear - Big;lia) Li Hm He (le_n _) W0 ltac:(clear - H1;lia) Tg Dg ltac:(unfold Pnx in Lo;(clear - Big Lo Q;lia)) ltac:(clear - Big Hi Q;lia) Ov
   ltac:(intro T;refine (lin3x92_scan.zero_fee d r (S x) (S x) (q+P+1) Pl Cl (le_n _) ltac:(clear - X2;lia) ltac:(clear - Big H1 Hi Q;lia) W0 T _);rewrite lin3e93_sweep.p4_eq;(clear - C64 T0;lia)) M0) as (o1 & l1 & e1 & Run1 & M1 & D1).
 destruct (Rd (q+P+3+x/2) e1 ltac:(clear - Big H1 Lo Q;lia) ltac:(clear - Hi Q;lia) (or_introl M1)) as (o2 & l2 & e & y1 & Run2 & M2 & A1 & A2 & D2).
 do 3 eexists. exists y1. split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[clear -A1;lia|]. split;[clear -A2;lia|].
 intro T. cbn [rearAfter savedCount]. rewrite Nat.add_0_r. change (lin3e594_prefix.passGaps d r (S (S x)) 0) with (@nil N). etransitivity;[exact (D1 _)|]. rewrite D2. reflexivity.
Qed.
End Walk.
End lin3xz1_walk.

Module lin3xz1_saved.
(* The row with its deadline raised, marker 0 saved.
     saved_E   : lin3xy4_walk.saved_gen for a slot read by lin3xz1_walk.slotE (exit price bounded, not fixed);
     guard_one : the guards of the one visit at S x;   saved_raised : date x, last date S (S x), marker 0 of S x saved: exit f from every front.
   The row (d,r) and the date are arguments. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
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
 { destruct c as [|c];[exfalso;lia|]. destruct fr;cbn;do 2 eexists;(split;[reflexivity|split;[discriminate|split;[reflexivity|(clear;lia)]]]). }
 destruct Fc as (f2 & a0 & Fc & Nf & Ea & A1). rewrite Fc,Ea in M1.
 set (fb:=match f2 with lin3f27_link.F1=>true | _=>false end).
 assert (M0:funding mg fb P (q+c-a0) 3 e1) by (unfold fb,stateG in *;cbn [fst snd] in M1;destruct f2;[exact M1|exact M1|congruence]).
 destruct (lin3v13_scan.rewind_v d r (S x) Ok mg (S x) (x/2) (S a) ltac:(unfold rOK in R0;(clear - R0;lia)) (le_n _) Gd fb (q+c-a0) e1 ltac:(clear - A1 Jm Last Q64;lia)
   ltac:(rewrite Sa,Nat.mul_succ_l;(clear - Big Ea Hi Jm Last Q Q64;lia)) M0) as (o1 & l1 & e2 & y1 & Run2 & M2 & Sz & D1).
 rewrite Sa,Nat.mul_succ_l in Sz.
 assert (Ar:lin3xu3_core.frontX 1 mg P y1 e2).
 { unfold lin3xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S x) (x/2))%bool;cbn [lin3v13_scan.endF] in M2;[right|left];exact M2. }
 destruct (Rd y1 e2 ltac:(lia) ltac:(lia) Ar) as (o2 & l2 & e & y2 & Run3 & M3 & G1 & G0 & D2).
 do 3 eexists. exists y2.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3|]. split;[(clear - A1 Big G1 Jm Last Sv Sz;lia)|]. split;[lia|].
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
End lin3xz1_saved.

Module lin3xz1_strip.
(* An unpaid row at an even date on a strip, price at most AP, the date one before the last date.  Row (d,r), date x, index i, strip n are arguments.
   lowEdge : lin3xx7_link.lowDate at the last date S x, without S x < m and without marker 0 before the last date.   Prices past AP: lin3xz1_band.
   low_read (from FE / KV and from F1: the same exit front deepFront x), low_visit. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Notation deepFront := lin3xw4_link.deepFront.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition lowEdge d r (x i n:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ x<S x /\ 12<=x /\
 (dM d<y)%Z /\ (0<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P n y /\ (x mod 4=2 \/ (150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P n y)<=3999*4^Z.of_nat P)%Z)) /\ 2<=dh d /\ dh d+n<P /\ n<=P/2 /\ lin3xu2_seed.windowed P (dh d) y) /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Section Low.
Variables (d:ldat) (r:Z) (x i n:nat).
Hypothesis H : lowEdge d r x i n.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n) d y (lin3e729_caller.returnFields d r x)).
Lemma even : lin3xw4_even.evenRow d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & _ & A6 & A7 & A8 & A9 & (Ev & _) & Ea & _). do 6 (split;[assumption|]). split;[exact (Z.lt_le_incl _ _ A8)|]. split;[exact A9|exact (conj Ev Ea)]. Qed.
Lemma l_low_slot : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _ & H2 & J & _) & _). exact (lin3xw4_even.low_slot d r x i even ltac:(lia) Ld). Qed.
Lemma l_row_mod : (y mod 4=3)%Z.
Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
Theorem l_slot_deep : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xx7_read.lowRead P n y g b /\ lin3xw4_read.frontD b=deepFront x.
Proof.
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & A & _ & (_ & Ld & (On & Rz) & H2 & J & J2 & W) & _).
 pose proof (lin3xx7_read.low_fallen P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) l_row_mod H2 J J2 W (Z.lt_le_incl _ _ A) Ld l_low_slot On) as F.
 unfold lin3xx7_read.lowRead,lin3xx7_read.roomFor. destruct (lin3xu2_core.cascade P n y) as [ws [[[q n0] T] v]] eqn:E.
 exact (lin3xw4_even.fall_fee d r x i (P/2) n q n0 ws T v even F Rz).
Qed.
Theorem low_one x0 mg : rOK mg -> rOK (mg+1) -> lin3xz1_drops.f1Read x0 P mg (deepFront x) slot.
Proof.
 intros R0 R1. pose proof l_low_slot as Hs. pose proof l_row_mod as X3. destruct l_slot_deep as (js & g & b & F & _ & Dr & Ff).
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & Y1 & _ & (_ & Ld & On & H2 & J & J2 & W) & _). pose proof (proj1 (proj1 RA)) as Big.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff. intros q s Q1 Q2 Fr.
 destruct (lin3xz1_drops.low_read_slot1 P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 J J2 W (Z.lt_le_incl _ _ Y1) Ld Hs (proj1 On) x0 mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
 exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. assert (Gr:1<=match b with None => 2*P+6 | Some _ => 4*P+12+(1-x0) end<=4*P+13) by (destruct b;(clear - Big;lia)). split;[lia|]. split;[lia|exact E].
Qed.
Theorem low_read mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg (deepFront x) slot /\ lin3xz1_walk.slotF1 P mg (deepFront x) slot.
Proof.
 intros R0 R1. split;[|exact (lin3xz1_walk.slotF1_of _ _ _ _ (low_one 1 mg R0 R1))]. pose proof l_low_slot as Hs. pose proof l_row_mod as X3. destruct l_slot_deep as (js & g & b & F & _ & Dr & Ff).
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & Y1 & _ & (_ & Ld & On & H2 & J & J2 & W) & _). pose proof (proj1 (proj1 RA)) as Big.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff. intros q s Q1 Q2 Fr.
 destruct (lin3xx7_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 J J2 W (Z.lt_le_incl _ _ Y1) Ld Hs (proj1 On) mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
 exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. assert (Gr:1<=lin3xw4_read.growD P b<=4*P+13) by (unfold lin3xw4_read.growD;destruct b;(clear - Big;lia)). split;[lia|]. split;[lia|exact E].
Qed.
Lemma low_tags : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) (lin3xw4_even.half_le x) (lin3xw4_even.marks d r x i even)). Qed.
Theorem low_visit A R z c : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.cascadeBack P n) d r x (S x) R) (S x) [] dst.
Proof.
 intros Fl Wk St Rt. pose proof (lin3xw4_even.old_intact d r x i even) as Old. destruct l_slot_deep as (js & g & b & F & Fee & _).
 pose proof H as (RA & _ & _ & Rdy & Jm & X12 & Q & _ & _ & (Ev & Ld & On & H2 & N1 & _ & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 apply (lin3xx7_strip.deep_visit (fun P=>lin3xu2_row.cascadeBack P n) A d r i x (S x) R z c Fl Wk ltac:(lia) Rdy Q ltac:(lia) Ld Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
 exact (lin3xx7_strip.low_walk d r x V Rp Du Old ltac:(clear - X12;lia) ltac:(clear - H2 N1;lia) Ld H2 n N1 W (proj1 On)).
Qed.
End Low.
End lin3xz1_strip.
