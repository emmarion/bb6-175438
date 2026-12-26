(* lin3xz1_walk (stage lin3xz1; import head from lin3xy4_walk, the rest by hand in work/lin3xz1/gen2.py): THE ROW WHOSE DATE IS ONE BEFORE ITS LAST DATE.  The row (d,r) and the date x are arguments; the slot S0 is any slot that a register reads.
   slotF1     : the slot S0 is read from the front F1, exit f1 (lin3xx7_law.slotRead: from FE, or from KV one later, exit f).
   zero_walk  : last date S x, NO layer after the visit: x/2 saved gaps, then the slot; the exit front depends on the entry front (edgeF f f1).
   raised_walk: last date S (S x): one layer, marker 0 of S x gone; then the slot from FE; every entry front but FV, exit f.  Marker 0 saved: lin3xy4_walk.saved_gen. *)
From L3 Require lin3xy4_walk lin3xs6_z_xf5_scan.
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
(* a slot read from FE (or from KV, one later), and from F1: the exit price is bounded, not fixed (lin3xx7_law.slotRead fixes it) *)
Definition readsTo P mg f (S0:list run->list run) (y:nat) (s:lin3e93_sweep.sst) : Prop := exists o l e y1,StepM s o l e /\ stateG (mg+1) (Pnx P) (f,3) y1 e /\ y<=y1+1 /\ y1<=y+4*P+13 /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Definition slotE P mg f S0 : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 mg P y s -> readsTo P mg f S0 y s.
Definition slotF1 P mg f1 S0 : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) y s -> readsTo P mg f1 S0 y s.
Lemma slotE_of P mg f S0 : lin3xx7_law.slotRead P mg f S0 -> slotE P mg f S0.
Proof. intros (gr & G1 & G0 & Rd) y s Lo Hi A. destruct (Rd y s Lo Hi A) as (o & l & e & B & C & D). exists o,l,e,(y+gr). split;[exact B|]. split;[exact C|]. split;[lia|]. split;[lia|exact D]. Qed.
(* the ordinary slots: fields that lin3xs6_z_i44_link and lin3xs6_z_v11_tie read *)
Lemma plain_E P mg v f : 128<=P -> rOK mg -> rOK (mg+1) -> botOKG P (lin3f27_link.FE,3) v -> botG (lin3f27_link.FE,3) v=(f,3) -> slotE P mg f (lin3e729_slots.slotRuns P v).
Proof.
 intros L R0 R1 Bg Fb y s Lo Hi A.
 assert (B:exists o l e y1,StepM s o l e /\ stateG (mg+1) (Pnx P) (botG (lin3f27_link.FE,3) v) y1 e /\ y<=y1+1 /\ y1<=y+3*P+9 /\ forall T,den (lin3e729_slots.slotRuns P v T) 0inf=o (den T 0inf)).
 { destruct A as [A|A].
   - exact (lin3xs6_z_i44_link.bottom_linkG mg P (lin3f27_link.FE,3) v y s R0 R1 L Bg Lo ltac:(lia) A).
   - exact (lin3xs6_z_v13_slot.bottom_linkV mg P v y s R0 R1 L Bg Lo ltac:(lia) A). }
 destruct B as (o & l & e & y1 & B1 & B2 & B3 & B4 & B5). rewrite Fb in B2. exists o,l,e,y1. split;[exact B1|]. split;[exact B2|]. split;[exact B3|]. split;[lia|exact B5].
Qed.
Lemma plain_F1 P mg v f1 : 128<=P -> rOK mg -> rOK (mg+1) -> botOKG2 P (lin3f27_link.F1,3) v -> botG2 (lin3f27_link.F1,3) v=(f1,3) -> slotF1 P mg f1 (lin3e729_slots.slotRuns P v).
Proof.
 intros L R0 R1 Bg Fb y s Lo Hi A. destruct (lin3xs6_z_v11_tie.bottom_linkG2 mg P (lin3f27_link.F1,3) v y s R0 R1 L Bg Lo ltac:(lia) A) as (o & l & e & y1 & B1 & B2 & B3 & B4 & B5).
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
   - destruct (Rd1 (q+S c-0) e1 ltac:(lia) ltac:(lia) M1) as (o & l & e & y1 & A & B & C1 & C2 & D). exists o,l,e,y1. split;[exact A|]. split;[exact B|]. split;[lia|]. split;[lia|exact D].
   - destruct (Rd (q+S c-1) e1 ltac:(lia) ltac:(lia) (or_introl M1)) as (o & l & e & y1 & A & B & C1 & C2 & D). exists o,l,e,y1. split;[exact A|]. split;[exact B|]. split;[lia|]. split;[lia|exact D]. }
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
 destruct (lin3xs6_z_xf5_scan.gone_zero d r (S x) mg fb (S x) (x/2) q 3 s ltac:(unfold rOK in R0;lia) ltac:(lia) Li Hm He (le_n _) W0 ltac:(lia) Tg Dg ltac:(unfold Pnx in Lo;lia) ltac:(lia) Ov
   ltac:(intro T;refine (lin3x92_scan.zero_fee d r (S x) (S x) (q+P+1) Pl Cl (le_n _) ltac:(lia) ltac:(lia) W0 T _);rewrite lin3e93_sweep.p4_eq;lia) M0) as (o1 & l1 & e1 & Run1 & M1 & D1).
 destruct (Rd (q+P+3+x/2) e1 ltac:(lia) ltac:(lia) (or_introl M1)) as (o2 & l2 & e & y1 & Run2 & M2 & A1 & A2 & D2).
 do 3 eexists. exists y1. split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[clear -A1;lia|]. split;[clear -A2;lia|].
 intro T. cbn [rearAfter savedCount]. rewrite Nat.add_0_r. change (lin3e594_prefix.passGaps d r (S (S x)) 0) with (@nil N). etransitivity;[exact (D1 _)|]. rewrite D2. reflexivity.
Qed.
End Walk.
