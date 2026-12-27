(* 5 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e27_to_xv8_fall e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core
 e445_to_i49_final e448_to_f23_slots e491_to_e706_join e522_to_e566_weight e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row
 e674_to_i47_put e678_to_e716_rear e697_to_h22_four e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape
 e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e774_to_xf2_cut e775_to_xu2_fall ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core
 exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact
 i12_to_w12_guards v18_to_xf4_cut w12_to_w14_rootg w14_to_xf5_mark w27_to_xt0_tall x11_to_xv9_layers x11_to_xx1_num x12_to_yb7_date xd0_to_zg_restnum
 xf1_to_xz3_deep xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xz1_saved_to_strip xz1_to_zg_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.

Module lin3xy4_raise.
(* One more visit to any row below its deadline, paid or not.
     raise_tail : an unpaid row's body after its own date (afterPasses from date + 1 with first marker date / 2) over any runs takes the visit of its deadline;
     raise_retry : the same for a row in retry form (paid, or odd and crossing);
     raise_state : for every state of lin3xx7_state with date < deadline : xrowB _ _ false -> xrowB _ _ true at the deadline's own input.
   This is what a Carry row asks of the row above it, whatever that row's state is.  A tied row (date = deadline) is not covered. *)
Import lin3b2_rle lin3e41_tow lin3e227_upper lin3e570_row lin3e659_bound lin3e716_iter lin3e766_roll lin3e672_lean lin3xu0_state lin3xx7_state.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation retryRow := lin3e766_view.retryRow.
Local Opaque wideMarker lin3e573_order.valueAt tollL rearAfter rowPrice rowIn lin3e594_prefix.passGaps lin3xu0_row.rD lin3xu0_row.rR lin3xu0_row.rU
 lin3xu0_row.rM lin3e729_caller.returnFields.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Hypothesis Lt : u<m.
Lemma over_top : (dM d<rowPrice d r u)%Z.
Proof. destruct (lin3xu0_row.date_stop k j K) as (_ & [E|E] & _);[lia|exact E]. Qed.
Theorem raise_tail B : (rowPrice d r u<tollL P)%Z -> walks P (rowIn d r m) [] (afterPasses d r (S u) (u/2) m B) [] (afterPasses d r (S u) (u/2) (S m) B).
Proof.
 intro Cheap. destruct (lin3xu0_row.row_ready k j K J Lt) as (V & L & Rap & Long & Line & Dig).
 apply (lin3e771_walk.next_pass d r (S u) (u/2) m B V Rap Line ltac:(lia)).
 - destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r u) (u/2)) as [A|A].
   + exfalso. exact (proj1 (Z.lt_nge _ _) Cheap (proj1 (lin3e695_edge.first_iff d r u V Rap) (or_introl A))).
   + replace (u/2) with (wideMarker d r u) by lia. exact Good.
 - exact (lin3e766_growth.restart_visits d r (S j) u V L Rap Long Dig over_top).
Qed.
Theorem raise_retry T : (tollL P<=rowPrice d r m)%Z -> walks P (rowIn d r m) [] (retryRow d r u m T) [] (retryRow d r u (S m) T).
Proof.
 intro Pm. pose proof (lin3xu0_row.row_ready k j K J) as Rd. destruct (Rd Lt) as (_ & _ & Rap & _).
 pose proof (lin3e771_retry.extend_stop d r m u Rap (lin3xu0_row.date_stop k j K) Pm) as More.
 exact (lin3e771_retry.retry_more d r (S j) u m T More (fun _=>Rd Lt) ltac:(lia) Pm).
Qed.
(* the price grows with the date *)
Lemma price_up a b : a<=b -> (rowPrice d r a<=rowPrice d r b)%Z.
Proof.
 intro H. destruct (lin3xu0_row.row_plain k j K J) as (V & _).
 exact (lin3e573_order.mark_order d r a (a/2) b (b/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(apply Nat.Div0.div_le_upper_bound;lia) ltac:(apply Nat.Div0.div_le_upper_bound;lia) H ltac:(apply Nat.Div0.div_le_mono;exact H)).
Qed.
Lemma paid_runs b T : (tollL P<=rowPrice d r u)%Z -> rowsRuns [rowV k j b Paid] T=retryRow d r u (lim k j b) T.
Proof. intro Pd. rewrite (lin3f34_rows.retry_one d r u (lim k j b) T (or_intror Pd)). reflexivity. Qed.
Lemma odd_runs b T : lin3xe2_row.oddRow d r u m -> rowsRuns [rowV k j b Odd] T=retryRow d r u (lim k j b) T.
Proof.
 intros (Od & J1 & Cap & Cheap & _ & H0 & _). symmetry. refine (eq_trans (lin3w36_row.retry_low d r u (lim k j b) T _ Od Cheap Cap _) _).
 - unfold lim. destruct b;lia.
 - intros _. left. rewrite <-(lin3w18_low.half_odd u Od). exact H0.
 - reflexivity.
Qed.
Lemma half_up x : x mod 2=0 -> S x/2=x/2.
Proof. intro E. pose proof (Nat.div_mod_eq x 2) as A. symmetry. apply (Nat.div_unique (S x) 2 (x/2) 1);lia. Qed.
Theorem raise_state st T : xFact k j st -> walks P (rowIn d r m) [] (xrowB k j false st T) [] (xrowB k j true st T).
Proof.
 intro F. destruct st as [[s|]|Sl f];cbn [xFact lin3xv4_state.eFact xrowB lin3xv4_state.erowB] in F|-*.
 - destruct s;cbn [Fact] in F;cbv zeta in F.
   + rewrite !paid_runs by exact (proj2 F). apply raise_retry. exact (Z.le_trans _ _ _ (proj2 F) (price_up u m ltac:(lia))).
   + change (rowV k j false Tall) with (rowV k j false Paid). change (rowV k j true Tall) with (rowV k j true Paid).
     rewrite !paid_runs by exact (proj2 F). apply raise_retry. exact (Z.le_trans _ _ _ (proj2 F) (price_up u m ltac:(lia))).
   + exfalso. lia.
   + destruct F as (_ & O). rewrite !odd_runs by exact O. apply raise_retry.
     destruct O as (_ & J1 & _ & _ & Nx & _). exact (Z.le_trans _ _ _ Nx (price_up (S u) m ltac:(lia))).
   + destruct F as ((Ev & _ & _ & _ & Tl & _) & _). unfold rowV. cbv zeta. cbn [lin3f27_fold.rowsRuns]. unfold lin3f27_link.rowRuns. rewrite (half_up u Ev). exact (raise_tail _ Tl).
   + destruct F as ((Ev & _ & _ & _ & Tl & _) & _). unfold rowV. cbv zeta. cbn [lin3f27_fold.rowsRuns]. unfold lin3f27_link.rowRuns. rewrite (half_up u Ev). exact (raise_tail _ Tl).
 - pose proof F as (_ & _ & _ & _ & _ & Last).
   pose proof (proj2 (lin3xv4_link.band _ _ _ _ _ (lin3xv4_state.lean_date k j K J m F (le_n _) Last))) as Cheap.
   unfold lin3xv4_visit.leanRow. exact (raise_tail _ Cheap).
 - destruct F as (_ & _ & Cheap & _). unfold lin3xx7_law.lawRow. exact (raise_tail _ Cheap).
Qed.
End Row.
End lin3xy4_raise.

Module lin3ze3_strip.
(* The slot of an unpaid row at an even date on a strip, price at most AP (lin3xz1_strip.lowEdge), read by the child (StepOKL).
   low_read_slot0 : the strip word from KE or KV, head 0 (from lin3xx7_read.low_read at head 0);   low_short : both readings lin3ya4_short0 asks for, exit front deepFront x both times (from F1: lin3xz1_strip.low_one 0).
   Every row, strip n an argument. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation deepFront := lin3xw4_link.deepFront.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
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
Theorem low_read_slot0 mg g b y s : rOK mg -> rOK (mg+1) -> lin3xx7_read.lowRead P j x g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 0 mg P y s ->
 exists o l e,lin3f79_base.StepOKL s o l e /\ lin3f27_link.frontAt (mg+1) (Pnx P) (lin3xw4_read.frontD b) (y+(match b with None => 2*P+6 | Some _ => 4*P+13 end)) e /\
  forall R,den (lin3xu2_row.cascadeBack P j x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Gu & Rd) Y Lim Fr. pose proof (proj1 Rg) as Big. destruct b as [gf|].
 - destruct Rd as (Rm & Pb & Rb).
   destruct (lin3xx7_read.low_read P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On 0 mg g 1 y s ltac:(lia) ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   replace (y+2*P+6+0) with (y+2*P+6) in M1 by lia.
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R1;lia).
   destruct (lin3xu3_core.lone_word (mg+1) P 1 (y+2*P+6) e1 gf ltac:(clear;lia) R ltac:(clear - Big;lia) M4 Ch ltac:(clear - Big Y;lia) ltac:(clear - Big Lim;lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ S1 (lin3f79_base.vitemVC_okL _ _ _ It))|]. split.
   + unfold lin3xw4_read.frontD. replace (y+(4*P+13)) with (y+2*P+6+1+(2*P+3)+3) by lia. exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct (lin3xx7_read.low_read P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On 0 mg g 3 y s ltac:(clear;lia) ltac:(clear;lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. unfold lin3xw4_read.frontD. replace (y+(2*P+6)) with (y+2*P+6+0) by lia. exact M1.
Qed.
End Word.
Section Low.
Variables (d:ldat) (r:Z) (x i n:nat).
Hypothesis H : lin3xz1_strip.lowEdge d r x i n.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n) d y (lin3e729_caller.returnFields d r x)).
Theorem low_short mg : rOK mg -> rOK (mg+1) -> lin3xz1_drops.eRead 0 P mg (deepFront x) slot /\ lin3xz1_drops.f1Read 0 P mg (deepFront x) slot.
Proof.
 intros R0 R1. split;[|exact (lin3xz1_strip.low_one d r x i n H 0 mg R0 R1)]. pose proof (lin3xz1_strip.l_low_slot d r x i n H) as Hs. pose proof (lin3xz1_strip.l_row_mod d r x i n H) as X3. destruct (lin3xz1_strip.l_slot_deep d r x i n H) as (js & g & b & F & _ & Dr & Ff).
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & Y1 & _ & (_ & Ld & On & H2 & J & J2 & W) & _). pose proof (proj1 (proj1 RA)) as Big.
 assert (Gr:1<=match b with None => 2*P+6 | Some _ => 4*P+13 end<=4*P+13) by (destruct b;(clear - Big;lia)).
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff. intros q s Q1 Q2 Fr.
 destruct (low_read_slot0 P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 J J2 W (Z.lt_le_incl _ _ Y1) Ld Hs (proj1 On) mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
 exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. split;[lia|]. split;[(clear - Gr;lia)|exact E].
Qed.
End Low.
End lin3ze3_strip.

Module lin3xz2_row.
(* One more visit of a tied row that pays. The row is an argument (level k, index j >= 2).
   The row is tied (rU k j = rM k j) and tollL <= its price there; lin3xz2_num.tie_pays gives this above any row that ends before its deadline at a date
   0 mod 4. tie_ready : the row is ready for the added date; tie_visit : walks at the deadline's own input, from the runs with deadline m to the runs
   with deadline S m. *)
Import lin3b2_rle lin3e41_tow lin3e672_lean lin3xu0_state lin3xv4_state lin3xv6_kind lin3ya6_lcover.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation limitAt := lin3e653_find.limitAt.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX
 lin3e653_start.horizonY.
Section Tie.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Hypothesis J2 : 2<=j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Hypothesis Te : u=m.
Hypothesis Tl : (tollL P<=rowPrice d r m)%Z.
Lemma tie_over : (dM d<rowPrice d r m)%Z.
Proof. destruct (lin3xu0_row.row_rapid k j K J) as (_ & _ & _ & A & B & _). lia. Qed.
Lemma tie_date : limitAt d r (S m)=u.
Proof.
 destruct (lin3xu0_row.date_stop k j K) as (_ & _ & Old). rewrite Te in Old.
 pose proof (lin3xw3_top.limit_most d r (S m) m tie_over) as A. pose proof (lin3xw3_top.limit_ge d r (S m) m ltac:(lia) Old) as B. lia.
Qed.
Lemma ready_at m1 : lin3e729_row.readyRow d r (S j) (limitAt d r m1) m1.
Proof.
 clear Te Tl. destruct j as [|[|z]];[lia|lia|]. destruct z as [|i].
 - exact (lin3e729_ready.ready_higher k 0 _ (k-6) _ m1 K ltac:(lia) (lin3e648_initial.fourth_facts6 k (k-6) ltac:(lia)) (fun _=>eq_refl)).
 - exact (lin3e729_ready.ready_higher k (S i) _ (k-S i-6) _ m1 K ltac:(lia) (lin3e763_facts.generated_facts k (S i) (k-S i-6) ltac:(lia) ltac:(lia)) (fun H=>ltac:(discriminate H))).
Qed.
Theorem tie_ready : lin3e729_row.readyRow d r (S j) u (S m).
Proof. pose proof (ready_at (S m)) as R. rewrite tie_date in R. exact R. Qed.
Theorem tie_visit T : walks P (rowIn d r m) [] (rowsRuns [rowV k j false Tie] T) [] (rowsRuns [rowV k j true Tie] T).
Proof.
 pose proof (lin3xu0_row.row_rapid k j K J) as Rap.
 assert (Pu:(tollL P<=rowPrice d r u)%Z) by (rewrite Te;exact Tl).
 change (rowV k j false Tie) with (rowV k j false Paid). change (rowV k j true Tie) with (rowV k j true Paid).
 rewrite !(lin3xy4_raise.paid_runs k j _ T Pu). unfold lim.
 exact (lin3e771_retry.retry_more d r (S j) u m T (lin3e771_retry.extend_stop d r m u Rap (lin3xu0_row.date_stop k j K) Tl) tie_ready ltac:(lia) Tl).
Qed.
End Tie.
End lin3xz2_row.

Module lin3xz2_tie.
(* The reading of a tied row that pays, deadline raised by one (date m, deadline S m), marker 0 gone at m. The row is an argument.
   tied_gone : any row (d,r), date m, any slot v, marker 0 gone at m (lin3exv_edge.spentMark), entry fronts FE and F1, frame walkB: the added turn
   (lin3xf5_scan.gone_zero) meets the slot at once. *)
Import lin3e570_row lin3e766_roll lin3f27_fold lin3xv4_link lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound
 lin3e227_upper lin3e714_train lin3e716_iter lin3e727_six lin3e716_rear lin3e93_sweep lin3f27_link lin3f10_guard lin3i42_link lin3i03_meter
 lin3i03_scan.
Section G.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker lin3e671_law.rootDate.
Local Transparent rearAfter savedCount.
Theorem tied_gone d r m v mg fr lo hi : let P:=dP d in
 rOK mg -> rOK (mg+1) -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r m -> lin3f56_lean.clearOK d r m -> lin3e716_turn.digitOK d r m ->
 lin3e725_tag.pricesFit d r m (m/2) -> 1<m/2 -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 botOKG P (FE,3) v -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r m (S m)+4<=limit P ->
 walkB mg P (fr,3) (botG (FE,3) v) lo hi (rowGrow d r m (S m)) 1 (rowRuns d r m (S m) v).
Proof.
 cbv zeta. intros R0 R1 Big Pl Ok Cl Dg Pf C1 T0 (Ov & C64 & _ & _) Bg Nf Lo Hi q s Q H.
 assert (M1:(1<=mg)%Z) by (unfold rOK in R0;lia). assert (M2:0<m) by (destruct m;[cbn in C1;lia|lia]). assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
 pose proof Ok as (_ & Lu & _ & Mid & Lean).
 unfold rowGrow,rowRuns,afterPasses in *. replace (S m-m) with 1 in * by lia. cbn [savedCount] in Hi|-*. rewrite Nat.add_0_r,W0 in *.
 set (P:=dP d) in *. set (c:=m/2) in *. set (fb:=match fr with F1=>true | _=>false end).
 assert (M0:funding mg fb P q 3 s) by (unfold fb,stateG in *;cbn [fst snd] in H;destruct fr;[exact H|exact H|congruence]).
 destruct (lin3xf5_scan.gone_zero d r m mg fb m c q 3 s M1 ltac:(fold P;(clear - Big P;lia)) Lu Mid Lean (le_n _) W0 C1 Pf Dg ltac:(unfold Pnx in Lo;(clear - Big Lo P Q;lia)) ltac:(fold P;(clear - Big Hi P Q c;lia)) Ov
   ltac:(intro Tl;refine (lin3x92_scan.zero_fee d r m m (q+P+1) Pl Cl ltac:(clear;lia) ltac:(clear - M2;lia) ltac:(fold P;(clear - Big C1 Hi P Q c;lia)) W0 Tl _);rewrite p4_eq;unfold P in *;(clear - C64 T0;lia)) M0) as (o1 & l1 & e1 & Run1 & A & D1).
 fold P in A.
 destruct (lin3i44_link.bottom_linkG mg P (FE,3) v (q+P+3+c) e1 R0 R1 ltac:(clear - Big P;lia) Bg ltac:(clear - Big C1 Lo P Q c;lia) ltac:(clear - Hi P Q c;lia) A) as (o & l & e & q' & Run & M & W1 & W2 & D).
 do 3 eexists. exists q'. split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|]. split;[exact M|]. split;[(clear - Big C1 P W1 c;lia)|]. split;[lia|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [trailRuns rearAfter savedCount]. rewrite Nat.add_0_r. fold c. rewrite D1,D. reflexivity.
Qed.
End G.
End lin3xz2_tie.

Module lin3ze1_read.
(* A tied row that pays (date m = deadline) after one more visit (deadline S m), read from F1 as from FE.
   tied_read : any row (d,r) of a size PL k (S i) with multiplier lamT i; marker 0 saved or gone at m; entry fr <> FV; the same runs and the same exit
   frontOf s for FE and F1 (s the slot of the date). tie_reads_any : the row j >= 2 of level k.
   tieNx s b f : the exit as a function (b = deadline raised?, f = entry front). On F1 the exit after that visit is frontOf, before it backF1. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e570_row lin3e714_train lin3f27_link lin3f27_fold
 lin3f10_guard lin3xv4_link.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w12_level.slotOf.
Local Opaque tollL lin3e9_unit.AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Theorem tied_read k i d r m j s mg fr lo hi : let P:=dP d in
 6<=k -> i<=k -> dlam d=lin3e39_inst.lamT i -> P=lin3e38_lvl.PL k (S i) -> lin3f59_rows.basicRow (d,r,m,S m,returnFields d r m) -> lin3e318_three.rapid d -> lin3e695_turn.markedFrom d r m ->
 (lin3f56_lean.clearOK d r m /\ paidOK d r m /\ midOK d r m /\ leanOK d r m) -> 13<=m -> (tollL P<=rowPrice d r m)%Z -> (valueAt d r m 0<=AP P)%Z \/ lin3exv_edge.spentMark d r m ->
 s<=3 -> m=lin3e565_seed.thirdDate j+s -> fr<>FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r m (S m)+4<=limit P ->
 walkB mg P (fr,3) (frontOf s,3) lo hi (rowGrow d r m (S m)) 1 (rowRuns d r m (S m) (returnFields d r m)).
Proof.
 intros P K I El Ep B Ra Mk Ln M13 Tl Rs Sl Es Nf R0 R1 Lo Hi. unfold P in *. clear P. destruct Rs as [Sv|Sp].
 - pose proof (lin3xt0_tall.tall_link_lean k i mg d r m (S m) fr j s K I El Ep B Ra Mk Ln ltac:(lia) Tl ltac:(replace (S m-1) with m by lia;exact Sv) Sl Es R0 R1) as L.
   pose proof (lin3xv4_state.link_walk mg (d,r,m,S m,returnFields d r m) _ _ lo hi L) as W. cbv zeta in W. cbn [rowsGrow rowsRuns] in W. rewrite Nat.add_0_r in W. exact (W Lo Hi).
 - pose proof B as (_ & Rg & Pl & _ & Lu & _). destruct Ln as (Cl & HA & HB & HC). pose proof (proj1 Rg) as Rs. pose proof (proj1 Rs) as Big.
   pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3h78_wide.ap_form _ Rs) as Af. pose proof (lin3w11_rows.size_pow _ Big) as S0.
   assert (Ta:(AP (dP d)<tollL (dP d))%Z) by lia. assert (T0:(0<=tollL (dP d))%Z) by lia.
   destruct (lin3w12_rowg.slot_any d r j s m Rg (proj1 (proj2 Pl)) ltac:(rewrite El;apply lin3e40_w4.lamT_ge) Sl Es (fun a0 A=>lin3i12_fee.basic_early _ _ _ _ _ a0 B A)) as (Bk & Bf).
   destruct (lin3e663_drift.reached_bar d r m (m/2) (le_n _) (Z.lt_le_trans _ _ _ Ta Tl)) as (Fo & _).
   rewrite <-Bf. refine (lin3xz2_tie.tied_gone d r m _ mg fr lo hi R0 R1 Big Pl _ Cl _ (lin3i17_zone.cut_gaps d r m _ _ B ltac:(lia)) _ T0 Sp Bk Nf Lo Hi).
   + split;[clear -Big;lia|exact (conj Lu (conj HA (conj HB HC)))].
   + exact (lin3e716_turn.digits_from d r i m (proj1 Pl) El Mk Fo m (le_n _)).
   + apply (Nat.div_le_lower_bound m 2 2);lia.
Qed.
(* The exit of a tied row as a function of (deadline raised?, entry front), s the slot of its date: the shape of lin3xz1_state's nx : bool -> front -> front *)
Definition tieNx (s:nat) (b:bool) (f:front) : front := if b then frontOf s else if lin3w12_level.isF1 f then lin3w12_guards.backF1 s else frontOf s.
Theorem tie_reads_any k j fr lo hi : 6<=k -> j+4<=k -> 2<=j -> rU k j=rM k j -> 13<=rU k j -> (tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rU k j))%Z -> lin3xu0_state.raisedOK k j -> fr<>FV ->
 Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+rowsGrow [lin3xu0_state.rowV k j true lin3xu0_state.Tie]+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (fr,3) (frontOf (slotOf (Z.of_nat (rU k j))),3) lo hi (rowsGrow [lin3xu0_state.rowV k j true lin3xu0_state.Tie]) 1 (rowsRuns [lin3xu0_state.rowV k j true lin3xu0_state.Tie]).
Proof.
 intros K J J2 Te U13 Pu Rs Nf Lo Hi. assert (Tl:(tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rM k j))%Z) by (rewrite <-Te;exact Pu).
 destruct (lin3xz2_row.tie_ready k j K J J2 Te Tl ltac:(lia)) as (_ & _ & Rp & _ & _ & Mk). destruct (lin3xv6_link.slot_here k j ltac:(lia)) as (Sl & Es). destruct (lin3xv6_link.rok j) as (R0 & R1).
 unfold lin3xu0_state.rowV,lin3xu0_state.lim in Hi|-*. cbv zeta in Hi|-*. cbn [rowsGrow rowsRuns] in Hi|-*. rewrite Nat.add_0_r in Hi|-*. unfold lin3xu0_state.raisedOK in Rs. cbv zeta in Rs. rewrite <-Te in Rs,Hi|-*.
 exact (tied_read k (S j) _ _ _ _ _ _ fr lo hi K ltac:(lia) (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J) (conj eq_refl (proj2 (lin3xu0_row.row_basic k j K J))) Rp Mk
  (lin3ya2_lean.row_lean k j (rU k j) K J ltac:(lia) (le_n _)) U13 Pu Rs Sl Es Nf R0 R1 Lo Hi).
Qed.
End lin3ze1_read.
