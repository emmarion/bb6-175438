From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e714_train lin3e716_iter lin3e720_land lin3e786_test lin3e83_law lin3ex4_pass lin3f27_fold lin3f27_link lin3i08_join lin3i22_rear lin3i42_link lin3i48_level lin3i48_shape lin3i49_form lin3r_rules lin3v05_end lin3v08_fold lin3v10_fold lin3v10_gen lin3v14_cross lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_last lin3v18_facew lin3w03_size lin3w11_size lin3w12_guards lin3w22_mid lin3w23_marker lin3w35_face lin3w43_face lin3w43_step lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3w48_c_w17_rest lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w29_pinch lin3w48_c_w35_fold lin3w48_c_w43_level lin3w54_face lin3w54_wlevel lin3x05_case lin3x05_cross lin3x05_shape lin3x47_root lin3x47_step lin3ex4_root lin3xd7_spent lin3v18_second lin3e786_switch lin3i49_rows lin3f10_guard lin3w12_rowg lin3xd7_root lin3e137_cnt lin3e196_num lin3e196_train lin3e212_short lin3e35_kap lin3e456_mar lin3e56_memo lin3e705_end lin3e705_gate lin3e707_train lin3e716_rear lin3e72_ind lin3e787_visit lin3h97_link lin3i03_meter lin3i08_pass lin3i18_cap lin3i39_rows lin3i42_low lin3i47_metsite lin3i47_put lin3v05_band lin3v05_front lin3v05_step lin3v06_grow lin3v08_fold lin3v10_fold lin3v13_link lin3v13_scan lin3v16_mfour lin3w01_gen lin3w01_seed lin3w13_rootg lin3w48_c_z01_wide lin3x01_last lin3i45_band lin3e221_loop lin3e257_budget.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law lin3e696_last lin3e696_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e696_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e716_iter.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation profile := lin3e584_row.profile.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3w48_c_w12_level.levelT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation restT := lin3w48_c_w17_rest.restT.
Local Notation rowFs := lin3w48_c_w13_fold.rowFs.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation F1 := lin3f27_link.F1.
Local Notation uT := lin3v08_fold.uT.
Local Notation rowsE := lin3w54_face.rowsE.
Local Open Scope nat_scope.
From L3 Require Import lin3b2_rle lin3e91_chain lin3e35_kap lin3e705_end lin3e137_cnt lin3e787_site.
Local Open Scope nat_scope.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation secondLow := lin3v18_second.secondLow.
Local Notation stopPassW := lin3v18_facew.stopPassW.
Local Notation guardsFW := lin3v18_facew.guardsFW.
Local Notation frontFW := lin3v18_facew.frontFW.
Local Notation slots := lin3e720_land.slots.
Local Notation uWide := lin3v16_mfour.uWide.
(* lin3xe6_wide: A STOP THAT LEAVES THE ROOT ROW AT VISIT COUNT S (S q) (MergeFour), OVER A ROW TWO GIVEN BY lin3xd7_root.lowRow (unpaid, either parity).  Level a variable, no residue asked of the root date.
   widePass is the twin of lin3v15_faceg.lastPass one visit later (work/fam25: `stop_pass2`); pass2_low is its unpaid-row-two case, pass2_paid the paid one (pass only), for ANY meter, front and size.
   pinch_wide_last / fold_wide_last: MergeFour gives widePass on the two regular routes.  first_low2: the level step.  pinch_wide_low: the pinch route from wideFour. *)
Definition widePass n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 forall U (c:Q*tape),siteAt n U c -> exists mid,c -[tm]->+ mid /\
  lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker d r (S q)))
   (den (lin3e716_rear.putRear d r (S q) (wideMarker d r q) (lin3e787_visit.lastRear k U))) mid.
Theorem pinch_wide_last n : let k:=level n in k mod 4=2 -> 7<=k -> lin3v16_mfour.wideSideF n ->
 widePass n (lin3i08_pass.startMeter (S n) (Fb1R (S n))) (lin3i48_level.frOf n) (lin3i48_level.qeOf n).
Proof.
 intros k K4 K (H & Count & (In & Test & M & Fit & Force & Digit) & (U4 & J0 & Jc)). unfold widePass. cbv zeta. intros U c Site.
 exact (lin3i47_metsite.met_site_front n U c K4 K H Count Site In Test M Fit Force Digit U4 J0 Jc).
Qed.
Theorem fold_wide_last n : let k:=level n in k mod 4=3 -> 7<=k -> lin3v16_mfour.wideSideF n ->
 widePass n (lin3e395_band.initial_width (S n) (Fb1R (S n))) (lin3v16_mfour.frWF n) (lin3v16_mfour.qeWF n).
Proof. intros k K4 K Sd. unfold widePass. cbv zeta. intros U c Site. exact (lin3v16_mfour.wide_last_fold n U c K4 K Sd Site). Qed.
Theorem pass2_low n z M fr qe : let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 7<=k -> lin3v18_facew.rootFL n -> widePass n M fr qe -> stopPassW n z M fr qe C (slots k C) (S (S q)) (mk2 C) (secondLow k).
Proof.
 intros k q C K (First & Cq & Toll & Ok) LP. subst k q C.
 unfold lin3v18_facew.stopPassW. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v18_second.rear_rows_low (level n) U _ _ First Toll (lin3v18_second.horizon_final _ K) Ok EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At). exists mid. split;[exact Run|]. unfold lin3v15_faceg.passedG. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B => destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold lin3v18_facew.rowsW. rewrite Es,<-Ew,<-Rear. exact At.
Qed.
Theorem pass2_paid n z M fr qe : let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 lin3v14_cross.rootF n -> widePass n M fr qe -> stopPassW n z M fr qe C (slots k C) (S (S q)) (mk2 C) (lin3i48_shape.secondRow k).
Proof.
 intros k q C (First & Cq & Toll & Hx) LP. subst k q C.
 unfold lin3v18_facew.stopPassW. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At). exists mid. split;[exact Run|]. unfold lin3v15_faceg.passedG. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B => destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold lin3v18_facew.rowsW. rewrite Es,<-Ew,<-Rear. exact At.
Qed.
Theorem front_bandW2 n z fr qe u0 sv h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) ->
 lin3e653_start.horizonX k<lin3e668_law.finalCall (rootDate k) ->
 guardsFW n z fr qe u0 sv (S (S q)) h (secondLow k) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontFW n z qe u0 sv (S (S q)) (secondLow k).
Proof.
 intros k q K U0 Xm (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (lin3v18_facew.low_grow (level n) z Xm) as LG.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold lin3v18_facew.frontFW. cbv zeta. intros q' W.
 unfold lin3v18_facew.winFW in W. cbv zeta in W. destruct W as [Lo Hi].
 cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G,G1.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 destruct G1 as (_ & _ & _ & _ & Gw & _).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0. clear Gw.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
   (u0/2) (S (S (lastTurn (level n)))-u0)<=u0/2+1).
 { revert Sv0. destruct (S (S (lastTurn (level n)))-u0) as [|a].
   - intros _. cbn [lin3e716_iter.savedCount]. lia.
   - intro Sv0. change (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
       (u0/2) (S a)) with (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0)
       u0 h (S a)). lia. }
 clear Sv0.
 unfold lin3f27_link.rowGrow in G,Hi.
 destruct (lin3v05_band.top_facts (level n) z K) as (HF & HT & L1 & L2 & Hz & _ & _). cbv zeta in HF,HT,L1,L2.
 assert (N:n=z+3) by (unfold level in K;lia).
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 replace (S n+2) with (S (5+z)) in C1,C2 by lia. rewrite Nat.pow_succ_r' in C1,C2.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (TL:2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+43>=cntA (S n) false /\
   2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+41<=cntA (S n) false).
 { unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount.
   revert Cn. generalize (cntA (S n) false),(lastTurn (level n)). intros c q Cn.
   destruct (Nat.even c);
    (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
       pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
    intros a b E1 E2;split;lia. }
 unfold lin3v08_fold.uT in V1,V2.
 set (u:=turnsLeft (S n) (18+4*lastTurn (level n)+2)) in *. clearbody u.
 match type of Sv with ?a<=_ => set (sc1:=a) in *;clearbody sc1 end.
 match type of G with ?a+_+_+_+_+_<=_ => set (sc2:=a) in *;clearbody sc2 end.
 change (dP (lowD (level n) 3)) with (Pnx (PK (level n))) in Lo,G,Hi.
 assert (EY:Pnx (PK (level n))+3+1=4*(PK (level n)+3)) by (unfold Pnx;lia).
 assert (EX:PK (level n)+3=2*P0K (level n)+5) by (unfold PK;lia).
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 assert (EN:Pnx (PK (level n))+3=4*PK (level n)+11) by (unfold Pnx;lia).
 pose proof (Nat.mul_le_mono_r _ _ (PK (level n)+3) F5) as FX.
 revert Lo Hi LG. generalize (lin3i42_low.rowsLowG (rowsW (level n) z (secondLow (level n)))),
  (lin3f27_fold.rowsGrow (rowsW (level n) z (secondLow (level n)))). intros low' grow' Lo Hi LG.
 revert Lo Hi LG G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh U0.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros.
 set (d:=S (S q)-u0) in *.
 assert (D:d+u0=q+2) by (unfold d;lia).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*d)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v d X Y F T A2 B2 EY) as P2.
 clearbody d. revert Lo Hi LG G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq u0 2) as H3. pose proof (Nat.mod_upper_bound u0 2 ltac:(lia)) as H4.
 revert G Hi LG Sv H1 H2 H3 H4. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
Theorem guards_wide_low n z (fr:lin3f27_link.front) qe fs :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in let T:=dP (profile k (S z)) in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let gr:=lin3f27_link.rowGrow d r C (S (S q)) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 let f1:=lin3i42_link.botG (lin3f27_link.FE,3) (slots k C) in
 k=z+7 -> lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q -> 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 lin3e653_start.horizonX k<finalK k ->
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP k)) f1 (rowsW k z (secondLow k)) fs -> fst (List.last fs f1)=F1 ->
 guardsFW n z fr qe C (slots k C) (S (S q)) (mk2 C) (secondLow k) (qe-(2*(3+z)+1)) qe (qe+gr+gs) fs.
Proof.
 intros k C q T d r gr gs f1 K First Big Lq Pos Nf Xm (S1 & S2 & _) Rows Fl.
 pose proof (lin3w03_size.limit_up k z K) as Lu. fold T in Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf. fold T in Rf.
 pose proof (lin3v18_facew.low_grow k z Xm) as Lg. fold gs in Lg.
 assert (Ed:dP d=upperP k) by exact (lin3i08_join.root_scale k).
 destruct (lin3w48_c_z01_wide.first_guard2 k fr (qe-(2*(3+z)+1)+2*(3+z)+1) qe ltac:(clear - K;lia) First Big Lq Pos Nf
   ltac:(fold d;rewrite Ed;clear - S1 Rf;lia) ltac:(fold d r C q gr;rewrite Ed;clear - S2 Lu;lia)) as (Cq & G). fold C q d r in Cq,G.
 unfold lin3v18_facew.guardsFW. cbv zeta. fold k C q d r f1 gr.
 split;[clear - Cq;lia|]. split;[exact (lin3v10_fold.marker_half C)|]. split;[exact Nf|]. split;[exact G|]. split;[|split;[|split]].
 - apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ Rows).
   + rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). fold T. clear - S1. lia.
   + pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM. clear - S2 Lu LM Lg. lia.
 - clear - Lg. lia.
 - clear - S1. lia.
 - exact Fl.
Qed.
Lemma wide_side n z : let k:=level n in let C:=rootDate k in k=z+7 -> (64<=pK k)%Z -> lin3i45_band.wideFour k (lastTurn k) -> lin3e695_law.rootFirst k C ->
 lin3v16_mfour.wideSideF n.
Proof.
 intros k C K P W First. assert (K7:7<=k) by (clear - K;lia). destruct (lin3x01_last.wide_turns n z K) as [U _].
 pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5. change (4^5) with 1024 in F5.
 unfold lin3v16_mfour.wideSideF. cbv zeta. fold k.
 split;[exact W|]. split;[exact (lin3w01_gen.trail_count n z K)|]. split;[exact (lin3w01_seed.first_rows k K7 First (lin3w01_gen.root_before n z K))|].
 split;[clear - U F5;lia|]. split;[exact (lin3w13_rootg.zero_wide k K7 P W)|exact (lin3w01_gen.marker_ceiling n z K)].
Qed.
Section Root.
Variables (n0 z:nat) (src:Q*tape) (X U2 U3 U4:Z) (us:list Z) (M:Z) (fr:lin3f27_link.front) (qe h:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Hypothesis EX : pK k=X.
Hypothesis Fl : fronts U4 us z=F1.
Hypothesis LP : widePass n M fr qe.
Hypothesis Sz : lin3ex4_pass.sizeP n z M fr qe h.
Hypothesis Pos : 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) (S q).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Nx : nextAt n0 z false (Wk n z) src.
Variable f2:lin3f27_link.front.
Hypothesis Lw : lin3xd7_root.lowRow k U2 f2.
Hypothesis Rs : restT k z X U2 U3 U4 us=true.
Theorem first_low2 : lin3e695_law.rootFirst k C -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros First. pose proof (lin3w01_gen.root_before n z Kz) as Cq. assert (K7:7<=k) by (clear - Kz;lia).
 destruct (lin3ex4_root.frontC n0 z Kz Big) as (f & Fr). destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof Lw as (E2 & Toll & S2 & Ok & Xm & _).
 pose proof (lin3xd7_root.rows_low2 k z X U2 U3 U4 us f2 f K7 Kz EX Lw Rs) as Rows. rewrite <-Fr in Rows.
 pose proof (lin3w11_size.stop_sizes n z qe h (S (S q)) Kz Hh (conj (le_S _ _ (le_n _)) (le_n _)) W1 W2) as Sg.
 assert (La:fst (List.last ((f2,3)::(lin3w12_rowg.frontOf (slotOf U3),3)::(fronts U4 us 0,3)::lin3w12_guards.aboveF (fun i=>(fronts U4 us i,3)) z)
   (lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)))=F1).
 { rewrite !lin3i48_level.last_cons. pose proof (lin3w12_guards.aboveF_last (fun i=>(fronts U4 us i,3)) z) as La. cbv beta in La. exact (eq_trans (f_equal fst La) Fl). }
 pose proof (guards_wide_low n z fr qe _ Kz First Big (lin3w23_marker.last_marker k K7 P64) Pos Nf Xm Sg Rows La) as Gd.
 assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 exact (lin3v18_facew.face_stepW n0 z M fr qe C _ (S (S q)) (mk2 C) (secondLow k) src _ _ _ _ Kz N4 Z1 Zb
  (lin3ex4_root.rest_entry n0 z X U2 U3 U4 us Kz EX E2 Rs S2 (or_introl First)) (lin3ex4_root.rest_shape n0 z X U2 U3 U4 us Kz EX E2 Rs)
  (pass2_low n z M fr qe K7 (conj First (conj Cq (conj Toll Ok))) LP) Gd
  (front_bandW2 n z fr qe C _ _ _ _ _ _ (turnsLeft (S n) h) Kz (conj (le_n _) (le_S _ _ (le_n _))) Xm Gd V1 V2 Q1 Q2) Cap Start Nx).
Qed.
End Root.
Theorem pinch_wide_size n z : let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=2 ->
 lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) (lin3i48_level.frOf n) (lin3i48_level.qeOf n) (18+4*q+4).
Proof.
 intros k q Kz Z1 K4. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Eu:uWide n=turnsLeft (S n) (18+4*q+4)).
 { unfold uWide,lin3v16_mfour.uWide,lin3e705_gate.tailPairs. fold k q. f_equal. clear. lia. }
 assert (Eq:lin3i48_level.qeOf n=lin3e456_mar.sweep_size (S n)+PK k+3+turnsLeft (S n) (18+4*q+4)*(PK k+3)+lin3e705_gate.tailWait q).
 { rewrite <-Eu. reflexivity. }
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. rewrite Eq.
 split. { unfold lin3i48_level.frOf,lin3i39_rows.entryFront. cbv zeta. destruct (negb _);discriminate. }
 split;[clear;lia|]. split.
 { unfold lin3e705_gate.tailWait. generalize (turnsLeft (S n) (18+4*q+4)*(PK k+3)). clear. intros. lia. }
 split;[rewrite <-Eu;exact (lin3v16_mfour.turns_wide n)|]. split;[|exact (lin3v05_end.cap_step n (S z) ltac:(clear - N4;lia) O)].
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(clear - N4;lia)) as S3.
 replace (S n+4) with (S (level n)) in S3 by (unfold level;clear;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;clear;lia)) in S3.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 unfold lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC,lin3e705_gate.tailWait. fold k in S3,EP.
 revert S3 EP. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))) (turnsLeft (S n) (18+4*q+4)*(PK k+3)). clear. intros. lia.
Qed.
Theorem pinch_wide_low n0 z (src:Q*tape) X U2 U3 U4 us f2 : let n:=S n0 in let k:=level n in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z -> (64<=pK k)%Z -> lin3i45_band.wideFour k (lastTurn k) -> lin3e695_law.rootFirst k C ->
 2*(8*k+64)<=C -> pK k=X -> lin3xd7_root.lowRow k U2 f2 -> restT k z X U2 U3 U4 us=true -> fronts U4 us z=F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k C Kz K4 Z1 Zb P W First Big EX Lw Rs Fl Start Nx. assert (K7:7<=k) by (clear - Kz;lia).
 exact (first_low2 n0 z src X U2 U3 U4 us _ _ _ _ Kz Z1 Zb P Big EX Fl (pinch_wide_last n K4 K7 (wide_side n z Kz P W First)) (pinch_wide_size n z Kz Z1 K4)
  (lin3w13_rootg.zero_wide k K7 P W) Start Nx f2 Lw Rs First).
Qed.
