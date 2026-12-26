(* lin3ya4_miss0, by hand (stage lin3ya4): THE CHILD STEP BEHIND A MISSING ROOT (AP < contact < toll), C of either parity, over ANY exit front of the root's reading.
   lawF B f k rb  : the reading of the root's rear B by the child's register, exit front f.  lin3xs6_z_xe4_head.bottomLaw is the instance f = F1 (law_F1); no second law beside it.
   sweep_left     : lin3ya4_rear0.RootSweep at date C+1 with the marker of date C, C odd or even.  Even C: gap_even, lin3xv2_kid.occ_gap_always at an even date.
   gen_left       : the child step from a root law of the LINE (lin3ya8_z_xt2_prod.RootLawG, any parity), its reading lawF, a RearStop, TwoKid, KidRowsG.
   No level cap; no level, no step bound; not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xt2_prod lin3ya8_z_xt2_prod lin3xt2_layers lin3xt2_site lin3xv9_walk lin3xs6_z_xe4_head lin3xs6_z_w37_chain lin3xs6_z_v23_chain lin3xs6_z_x32_frame lin3ya8_z_xt3_two lin3xt3_two lin3ya8_z_xs4_kid lin3ya4_prop lin3xv2_kid lin3e696_room lin3e699_bound lin3v19_hbot lin3f16_older lin3e38_lvl lin3f27_link lin3xs6_z_f27_link lin3e786_switch lin3e786_test lin3e786_fields lin3e83_law lin3e705_end lin3f79_base lin3i22_rear lin3v05_end lin3w23_marker lin3x05_guard lin3x05_slot lin3e671_law lin3e714_train lin3e659_bound lin3e257_measured lin3e504_hist lin3e259_index lin3e719_rewind lin3e716_iter lin3e669_origin lin3e663_drift lin3e663_rate lin3e573_order lin3e9_unit lin3exd_stop lin3ex7_c_y03_gap lin3exg_class lin3exf_root lin3exg_edge lin3e697_power lin3e555_order lin3e309_factors lin3i20_start lin3e27_geo lin3w14_rootg.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e223_place lin3e20_zone lin3e35_kap lin3e699_guard.
From L3 Require lin3ya0_width lin3x48_gstop lin3ya4_gen lin3ya4_genp lin3ya4_rear0.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem gap_even k : (7<=k)%nat -> 64<=lin3e83_law.pK k -> (lin3e671_law.rootDate k mod 2=0)%nat ->
 (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lin3e671_law.rootDate k))+2<=lin3e259_index.markerAt 2 (lin3e671_law.rootDate k))%nat.
Proof.
 intros K P Ev. destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (R1 & _).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as Dt.
 destruct ev; cycle 1.
 { exfalso. rewrite Dt in Ev. replace (Z.to_nat (2*a+1)) with (1+Z.to_nat a*2)%nat in Ev by lia. rewrite Nat.Div0.mod_add in Ev. discriminate. }
 assert (Dn:lin3e671_law.rootDate k=(2*Z.to_nat a)%nat) by (rewrite Dt;lia).
 assert (H:lin3e27_geo.lam2*2^35*lin3e309_factors.base_power k<=lin3e555_order.gainAt lin3e27_geo.lam2 (S (lin3e671_law.rootDate k)) (Z.to_nat (a-2))*(lin3i20_start.cL20*4096*lin3e83_law.Yq k 20 5)).
 { rewrite (lin3ex7_c_y03_gap.gain_ev lin3e27_geo.lam2 (S (lin3e671_law.rootDate k)) (a-2) 5 ltac:(rewrite Dn;lia) ltac:(lia) ltac:(lia)).
   unfold lin3exg_class.rwinx in W. unfold lin3exf_root.XR in W. unfold lin3e309_factors.base_power.
   set (Y:=lin3e83_law.Yq k 20 5) in *. set (AA:=2^lin3e83_law.pK k) in *.
   assert (Y0:0<Y) by (unfold Y;rewrite lin3exd_stop.Yq_closed;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
   assert (Pe:lin3e697_power.paired^a=lin3e697_power.paired^(a-2)*(lin3e27_geo.muL lin3e27_geo.lam2*lin3e27_geo.lam2)^2) by (replace a with (a-2+2) at 1 by lia;rewrite Z.pow_add_r by lia;reflexivity).
   rewrite Pe in W. destruct W as (W & _). pose proof lin3xv2_kid.const_ok as Co.
   change ((lin3e27_geo.muL lin3e27_geo.lam2*lin3e27_geo.lam2)^(a-2)) with (lin3e697_power.paired^(a-2)).
   set (g:=lin3e697_power.paired^(a-2)) in *. assert (G0:0<=g) by (unfold g;apply Z.pow_nonneg;vm_compute;discriminate).
   set (mu:=lin3e27_geo.muL lin3e27_geo.lam2) in *. set (l:=lin3e27_geo.lam2) in *. set (E:=lin3exg_edge.Ex) in *. set (c:=lin3i20_start.cL20*4096) in *.
   assert (L1:0<68317413375*2^32) by reflexivity. assert (Lp:0<l) by reflexivity.
   assert (gY:0<=g*Y) by (apply Z.mul_nonneg_nonneg;lia).
   apply (Z.mul_le_mono_pos_l _ _ (68317413375*2^32) L1).
   assert (S1:68317413375*2^32*(l*2^35*AA)=l*2^35*(68317413375*2^32*AA)) by ring.
   assert (S2:l*2^35*(68317413375*2^32*AA)<=l*2^35*(4*E*(g*(mu*l)^2*Y))) by (apply Z.mul_le_mono_nonneg_l;[lia|apply Z.lt_le_incl;exact W]).
   assert (S3:l*2^35*(4*E*(g*(mu*l)^2*Y))=(2^37*mu^2*E)*(l^3*(g*Y))) by ring.
   assert (S4:(2^37*mu^2*E)*(l^3*(g*Y))<=(68317413375*2^32*l^2*c)*(l^3*(g*Y))) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;[lia|exact gY]|exact Co]).
   assert (S5:(68317413375*2^32*l^2*c)*(l^3*(g*Y))=68317413375*2^32*(g*l^5*(c*Y))) by ring.
   rewrite S1. rewrite <-S5. rewrite S3 in S2. exact (Z.le_trans _ _ _ S2 S4). }
 assert (Mk:lin3e259_index.markerAt 2 (lin3e671_law.rootDate k)=Z.to_nat a).
 { destruct (lin3xt2_layers.even_mark _ Ev) as (M & _ & E2). lia. }
 assert (J:(Z.to_nat (a-2)<=S (lin3e671_law.rootDate k)/2)%nat) by (destruct (lin3xt2_layers.even_mark _ Ev) as (_ & M & E2);lia).
 pose proof (lin3w14_rootg.over_ap k (S (lin3e671_law.rootDate k)) (Z.to_nat (a-2)) K P ltac:(lia) H) as V.
 destruct (lin3e663_drift.reached_bar (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0%nat) (S (lin3e671_law.rootDate k)) (Z.to_nat (a-2)) J V) as [_ W2].
 rewrite Mk. lia.
Qed.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation F1 := lin3f27_link.F1.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation contact := lin3x05_guard.contact.
Local Notation limit := lin3e714_train.limit.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation run := lin3b2_rle.run.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Definition missing k : Prop := (AP (upperP k)<contact k<tollL (upperP k))%Z.
(* THE READING, exit front f *)
Definition lawF (BU:list run->list run) (f:lin3f27_link.front) k rb : Prop := let C:=rootDate k in let P:=upperP k in
 forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> lin3xs6_z_f27_link.frontAt 19 P lin3f27_link.FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ lin3xs6_z_f27_link.frontAt 21 (Pnx P) f y' e' /\ y+P+3<=y'<=y+rb /\
  den (BU U) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Lemma law_F1 BU k rb : lawF BU F1 k rb <-> lin3xs6_z_xe4_head.bottomLaw BU k rb.
Proof. split;intro H;exact H. Qed.
Theorem sweep_left k : 7<=k -> (64<=pK k)%Z -> missing k -> lin3ya4_rear0.RootSweep k (S (rootDate k)) (mk2 (rootDate k)).
Proof.
 intros K Pk Ms. pose proof (lin3w23_marker.last_marker k K Pk) as Lm. destruct (Nat.eq_dec (rootDate k mod 2) 1) as [O|O].
 - rewrite <-(lin3x05_slot.mark_odd _ O). exact (lin3ya4_rear0.sweep_miss k K Lm O (lin3xv9_walk.last_kept k K O Ms) (lin3xv2_kid.occ_gap_always k K Pk O)).
 - assert (Ev:rootDate k mod 2=0) by (pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia). clear O.
   pose proof (gap_even k K Pk Ev) as Gap. set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=lowD k 3) in *. set (r:=due k 0) in *.
   pose proof (lin3e671_law.root_date k K) as F. fold C in F. pose proof (lin3xt2_site.next_any k C K F) as Ready. cbv zeta in Ready. fold d r in Ready.
   pose proof (lin3e696_room.room_past k C K F) as Rm. pose proof (proj1 (lin3e699_bound.turn_spec k K)) as Ts. fold q in Ts.
   pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
   assert (Cq:S C<q) by lia. destruct (lin3xt2_layers.even_mark C Ev) as (Mh & _ & E2).
   assert (Pr:(AP (upperP k)<lin3e573_order.valueAt d r C (C/2)<tollL (upperP k))%Z).
   { unfold missing,lin3x05_guard.contact in Ms. fold C d r in Ms. rewrite Mh in Ms. exact Ms. }
   destruct (lin3e669_origin.bottom_ready k K) as [V A]. fold d r in V.
   assert (Sw:forall Q,S C<Q -> 0<wideMarker d r Q -> lin3e719_rewind.sweepable k (S C) (mk2 C) (S (Q-S C))).
   { intros Q Hq Hw a J. cbv zeta. fold d r. destruct (lin3xt2_layers.even_layers k Q K Hq Hw Ev Pr a J) as (Pos & Keep & Fit & _). fold C d r in Pos,Keep,Fit.
     split;[exact Pos|]. split;[|split;[exact Keep|exact Fit]]. destruct a as [|a];cbn [lin3e716_iter.savedCount].
     - rewrite Nat.add_0_r. exact Gap.
     - destruct (Ready a) as (_ & _ & Fo & _).
       pose proof (proj2 (lin3e663_drift.next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
       change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof Pos as Z. rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia. }
   split;[fold C;lia|]. split;[exact Cq|]. split;[lia|]. split;[exact (Sw q Cq Lm)|]. fold q d r. intro Ln. exact (Sw (S q) ltac:(lia) Ln).
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation none := lin3ya4_prop.none.
Local Notation TwoKid := lin3ya4_prop.TwoKid.
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Local Opaque lin3e223_place.upperP rootDate lastTurn PK.
(* the rear of the root row over B at date C+1 with the marker of date C *)
Definition leftTail (BU:list run->list run) n (TD:lin3x48_gstop.tdT) : list run->nat->nat->nat->N->list run->Prop := fun U => TD (lin3xt2_site.leanRearR (level n) (BU U)).
Theorem head_left (BU:list run->list run) f n z TD hh cb rb mg3 fr3 : let k:=level n in let C:=rootDate k in let P:=upperP k in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD (S C) (mk2 C) hh cb -> rb<=6*P+18 -> lawF BU f k rb -> 12<=C -> C+4<=lastTurn k ->
 lin3ya8_z_xt3_two.TwoRead n f mg3 fr3 -> lin3xs6_z_w37_chain.childHeadX none none n (leftTail BU n TD) hh (6*P+18) cb mg3 fr3.
Proof.
 intros k C P Kz C0 Pass Rb Bot L12 Cq3 (R3 & Two). assert (K7:7<=k) by lia.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k. set (q:=lastTurn k). fold C P. intros U h a t g R Fb Td Pay.
 destruct (Pass (BU U) h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I. set (uu:=lin3e705_end.turnsLeft (S n) hh) in *.
 pose proof (lin3v19_hbot.turns_small n hh) as U1. fold k uu in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls. fold q in Cq3.
 assert (Tq:S (q-S C)<=P0K k+1) by lia.
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976.
 Local Transparent lin3e223_place.upperP PK.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 Local Opaque lin3e223_place.upperP PK.
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F976 C0;unfold Pnx;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1. pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2. clear -Up M1 M2 EP EK C0. nia. }
 destruct (Bot U y e Y4 Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg21 & Wy & I2). fold C P in Mg21,Wy,I2.
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 destruct (Two U y2 e2 ltac:(fold k P;clear -Low E4 Wy Yhi C0 Rb;lia) Mg21) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
 fold k C in D3. unfold lin3xt3_two.twoGrow in W3. cbv zeta in W3. fold k in W3. fold C P in W3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[exact R3|]. split;[exact M3|].
 assert (Y3:y2<=limit P+P+2) by (clear -Wy Yhi Rb;lia).
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,none. cbv zeta. fold k q C P uu. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy ES W3;lia]|clear -Y3 W3;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold k q C P uu;clear -Up Wy ES W3 Rb;lia|]. rewrite I,I2,D3. reflexivity.
Qed.
Theorem site_left (B:list run->list run) f n0 TD : let n:=S n0 in let k:=level n in 7<=k -> lin3e786_test.secondOK k=true ->
 lin3ya8_z_xt2_prod.RootLawG n0 (rootDate k) (lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) B f) -> lin3ya4_rear0.RearLaw n TD ->
 lin3ya4_gen.SiteG n (leftTail (fun U=>B (lin3e786_switch.secondOut k (rootDate k) U)) n TD).
Proof.
 intros n k K S2 Ro Law U c Bt. destruct (lin3e786_fields.to_root n U c K (proj1 (lin3e786_test.second_decides k K) S2) Bt) as (root & P & At).
 destruct (Ro U root At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Go) Run) End).
Qed.
Theorem gen_left n0 z hh cb (B:list run->list run) f rb mg fr3 (src:Q*tape) : let n:=S n0 in let k:=level n in let C:=rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (64<=pK k)%Z -> 12<=C -> C+4<=lastTurn k -> missing k ->
 lin3ya8_z_xt2_prod.RootLawG n0 C (lin3xt2_prod.mkG (S C) (mk2 C) B f) -> lawF (fun U=>B (lin3e786_switch.secondOut k C U)) f k rb -> rb<=6*upperP k+18 ->
 lin3ya4_rear0.RearStop n hh cb -> TwoKid n mg fr3 -> lin3ya4_genp.KidRowsG n0 z none none mg fr3 -> c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k C Kz K4 Z1 Pk C12 Cq Ms Ro Bot Rb (Sz & TD & Law & Stop) Two (Ok & Rows) Start Nx. assert (K:7<=k) by (clear -Kz;lia).
 destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw & Ps).
 pose proof (Stop _ _ (sweep_left k K Pk Ms)) as Read.
 pose proof (head_left _ f n z TD hh cb rb mg fr3 Kz (proj1 Sz) Read Rb Bot C12 Cq (Two f)) as Head.
 destruct (lin3ya4_gen.gen_step _ _ n0 z _ hh _ cb _ _ fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz) (site_left B f n0 TD K Ok Ro Law) Head Rw Ps Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
End WidthS.
