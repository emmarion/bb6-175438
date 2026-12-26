From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e27_geo lin3e35_kap lin3e395_band lin3e41_tow lin3e456_mar lin3e504_hist lin3e573_order lin3e584_row lin3e653_start lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_solid lin3e668_law lin3e669_origin lin3e671_law lin3e675_zero lin3e695_law lin3e699_guard lin3e699_pin lin3e705_end lin3e705_gate lin3e714_train lin3e716_iter lin3e716_turn lin3e717_paid lin3e720_land lin3e725_tag lin3e768_choose lin3e786_switch lin3e83_law lin3e91_chain lin3f10_guard lin3f27_fold lin3f27_link lin3h95_scale lin3i08_join lin3i09_trail lin3i20_start lin3i22_rear lin3i39_rows lin3i42_link lin3i42_low lin3i47_put lin3i48_shape lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_coarse lin3v06_grow lin3v10_gen lin3v13_link lin3v13_root lin3v13_scan lin3v14_face lin3v15_root lin3v16_mfour lin3w01_closed lin3w01_gen lin3w01_seed lin3w03_size lin3w11_size lin3w23_marker lin3w41_band lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w18_pinch lin3x01_last lin3x92_cap lin3x92_face lin3x92_front lin3x92_scan.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e716_turn lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e669_origin lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e699_pin.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e227_upper lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e699_pin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e91_chain.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e669_origin lin3e705_gate lin3e716_turn lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3w48_c_w12_level.levelT.
Local Notation slots := lin3e720_land.slots.
Local Notation uWide := lin3v16_mfour.uWide.
Local Open Scope nat_scope.
Theorem first_guard0 k lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in
 7<=k -> lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 C<q /\ lin3v13_link.rowGuardV 9 d r C (mk2 C) (S q) (slots k C) (lin3f27_link.FE,3) lo hi.
Proof.
 intros C d r q K First Big Lq Lo Hi.
 pose proof (lin3v15_root.root_slots_any k C K (lin3e671_law.root_date k K) ltac:(lia)) as Bg.
 rewrite <-(lin3i08_join.root_scale k) in Bg.
 destruct (lin3v13_root.root_layersV k K Lq First) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|].
 assert (Et:S q-C=S (q-C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r C (mk2 C) (S (q-C))=wideMarker d r q).
 { cbn [lin3e716_iter.savedCount]. replace (C+(q-C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k C K Big)|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);exact I|].
 assert (Ag:lin3i42_link.gapsG (lin3f27_link.FE,3) (wideMarker d r q)=(lin3f27_link.FE,3)) by (destruct (wideMarker d r q);reflexivity).
 split;[intros _;rewrite Ag;split;[reflexivity|discriminate]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
Theorem stop_sizes0 n z qe h mm gr :
 level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 let u:=turnsLeft (S n) h in
 let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 18+4*q<=h<=18+4*q+4 -> S q<=mm<=S (S q) ->
 gr<=mm/2+(mm-C)*(dP (lowD k 3)+3)+C/2+3*dP (lowD k 3)+10 ->
 PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T.
Proof.
 intros K k q C T u gs Hh Hm RC QL QU.
 pose proof (lin3w03_size.grow_rows n z K) as GS. cbv zeta in GS. fold k T gs in GS.
 pose proof (lin3w11_size.sweep_small n z K) as SW. fold k in SW.
 pose proof (lin3v06_grow.coarse_all n z K) as (_ & _ & R3 & Cn & _). cbv zeta in R3,Cn. fold k q C in R3,Cn.
 pose proof (lin3v06_coarse.dates_digits n z K) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4. fold k q C in D1,D2,D3,D4.
 pose proof (lin3v06_coarse.level_system n z K) as (_ & FZ & _). cbv zeta in FZ.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT & L1 & L2 & Hz & F1 & _). cbv zeta in HF,HT,L1,L2,F1. fold T in HT,L1,L2.
 assert (N:n=z+3) by (unfold level in K;lia).
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 replace (S n+2) with (S (5+z)) in C1,C2 by lia. rewrite Nat.pow_succ_r' in C1,C2.
 pose proof (lin3w11_size.turns_near (S n) q h) as TL.
 assert (FZ':1024*(z+1)<=4^(5+z)) by lia. clear FZ.
 fold u in TL. clearbody u.
 change (dP (lowD k 3)) with (Pnx (PK k)) in RC.
 assert (EX:PK k+3=2*P0K k+5) by (unfold PK;lia).
 assert (EN:Pnx (PK k)+3+1=4*(PK k+3)) by (unfold Pnx;lia).
 rewrite <-EX in L2.
 assert (B2:4^(5+z)*(PK k+3)<=T+3*4^(5+z)).
 { rewrite EX. replace (2*P0K k+5) with ((2*P0K k+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 clearbody gs.
 revert GS SW R3 Cn D1 D2 D3 D4 HF HT L1 L2 Hz F1 C1 C2 QL QU TL RC EX EN FZ' B2.
 generalize (lin3e456_mar.sweep_size (S n)) (cntA (S n) false) (4^(5+z)) (P0K k) T. clear T. clearbody q C.
 intros sw c F p0 T. intros.
 specialize (TL ltac:(lia) Hh).
 set (d:=mm-C) in *. assert (D:d+C=mm) by (unfold d;lia). clearbody d.
 assert (U1:3*F<=2*u+0) by lia.
 assert (U2:1000*u<=1734*F+0) by lia.
 assert (U3:1000*d<=102*F+2000) by lia.
 pose proof (lin3w03_size.mul_lin 3 2 0 F u (PK k+3) ltac:(lia)) as M1.
 pose proof (lin3w03_size.mul_lin 1000 1734 0 u F (PK k+3) U2) as M2.
 pose proof (lin3w03_size.mul_lin 1000 102 2000 d F (PK k+3) U3) as M3.
 assert (M4:d*(Pnx (PK k)+3)+d=4*(d*(PK k+3))) by (rewrite <-Nat.mul_succ_r,<-Nat.add_1_r,EN;ring).
 assert (X1:1024*(PK k+3)<=T+3072) by lia.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq mm 2) as H3. pose proof (Nat.mod_upper_bound mm 2 ltac:(lia)) as H4.
 revert QL QU RC M1 M2 M3 M4 B2 L2 X1 H1 H2 H3 H4 EX.
 generalize (u*(PK k+3)) (F*(PK k+3)) (d*(PK k+3)) (d*(Pnx (PK k)+3)) (C/2) (C mod 2) (mm/2) (mm mod 2).
 intros uX FX dX dY ch cm qh qm. intros. unfold Pnx in *. repeat split;lia.
Qed.
Definition closedL n z : Prop :=
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 let u:=turnsLeft m (tailPairs q) in
 lin3w41_band.liftFour k q /\ 2*(18+4*q)+12<=cntA m false /\
 (intact d r (S q) h /\ permit d r (S q) /\ h<=S q /\ fitsRow d r (S q) h /\ forced d r (S q) /\ digitOK d r (S q)) /\
 (4<=u /\ wideMarker d r (S q)=0) /\
 (lin3e695_law.rootFirst k C /\ lin3e259_index.markerAt 2 C=C/2 /\ C<=q /\ lin3e786_switch.secondToll k=true /\
  lin3e653_start.horizonX k<=lin3e668_law.finalCall C /\ lin3e768_choose.extra k=false /\
  lin3i48_shape.rowOK (lin3i48_shape.thirdRow k) /\ lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) /\
  forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i)).
Theorem closedL_from n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 k=z+7 -> lin3w41_band.liftFour k q -> 4<=turnsLeft m (tailPairs q) -> wideMarker d r (S q)=0 ->
 lin3e695_law.rootFirst k C -> C mod 2=0 -> lin3e786_switch.secondToll k=true ->
 lin3e768_choose.extra k=false -> lin3i48_shape.rowOK (lin3i48_shape.thirdRow k) -> lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) ->
 (forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i)) ->
 closedL n z.
Proof.
 intros m k q C d r K W U J F E T X R3 R4 A.
 assert (K7:7<=k) by lia.
 pose proof (lin3w01_gen.root_before n z K) as Bq. fold k C q in Bq.
 pose proof (lin3w01_seed.first_rows k K7 F Bq) as Rows.
 unfold closedL. cbv zeta. fold m k q C d r.
 split;[exact W|]. split;[exact (lin3w01_gen.trail_count n z K)|]. split;[exact Rows|].
 split;[exact (conj U J)|].
 split;[exact F|]. split;[exact (lin3w01_closed.half_even C E)|]. split;[exact Bq|]. split;[exact T|].
 split;[exact (lin3v10_gen.horizon_call k K7)|]. exact (conj X (conj R3 (conj R4 A))).
Qed.
Theorem stop_pass_lift0 n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k mod 4=3 -> 7<=k -> closedL n z ->
 lin3x92_face.stopPass0 n z (lin3e395_band.initial_width m (Fb1R m)) (lin3v16_mfour.frWF n) (lin3v16_mfour.qeWF n) (S (S q)) (C/2).
Proof.
 intros m k q C K4 K (H & Count & (In & Test & M & Fit & Force & Digit) & (U4 & J0) & (First & Mk & Cq & Toll & Hx & _)).
 unfold lin3x92_face.stopPass0. cbv zeta. intros U w R c Site EU.
 pose proof (lin3i48_shape.rear_rows k U _ _ First Mk Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (lin3x92_front.site_front_fold_lift0 n U c K4 K H Count Site In Test M Fit Force Digit U4 J0) as (mid & Run & At).
 exists mid. split;[exact Run|]. unfold lin3x92_face.passed0. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B =>
   destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold lin3v16_mfour.qeWF,lin3v16_mfour.frWF,lin3v16_mfour.uWide. cbv zeta. unfold lin3i48_shape.rowsOf.
 subst m. subst k. subst q C.
 rewrite <-Ew,<-Rear. exact At.
Qed.
Theorem front_lift0 n z fr h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> lin3x92_face.guardsF0 n z fr (lin3v16_mfour.qeWF n) (S q) h lo hi HI fs ->
 lin3x92_face.frontF0 n z (lin3v16_mfour.qeWF n) (S q).
Proof.
 intros k q K (Cm & Hh & _ & H0 & _ & _ & _ & _ & _ & G1 & _).
 unfold lin3x92_face.frontF0. cbv zeta. intros q' (Lo & Hi). fold k q in Lo,Hi,Cm,Hh,H0,G1.
 set (C:=rootDate k) in *. set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *.
 set (j:=lin3e716_iter.savedCount d r C (C/2) (S q-C)).
 destruct (lin3v16_mfour.turns_wide n) as [T1 T2].
 assert (E1:lin3e716_iter.savedCount d r C (C/2) (S (S q)-C)=0).
 { replace (S (S q)-C) with (S (S q-C)) by lia. cbn [lin3e716_iter.savedCount]. replace (C+(S q-C)) with (S q) by lia. exact H0. }
 assert (Ej:j=lin3e716_iter.savedCount d r C h (S q-C)) by (unfold j;destruct (S q-C) eqn:?;[lia|reflexivity]).
 destruct G1 as (_ & _ & _ & _ & Gw & _). pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0.
 refine (lin3x92_face.front_core n z (lin3v16_mfour.qeWF n) j (uWide n) K ltac:(fold k C;lia) ltac:(fold k C d r q;rewrite E1;lia) T1 T2 _ _ q' _ _).
 - clear - T1 T2. unfold lin3v16_mfour.qeWF,lin3e705_gate.tailWait. cbv zeta. lia.
 - clear - T1 T2. unfold lin3v16_mfour.qeWF,lin3e705_gate.tailWait. cbv zeta. lia.
 - unfold lin3v14_face.rootRowF in Lo|-*. cbn [lin3i42_low.rowsLowG] in Lo|-*. fold k q C d r in Lo|-*.
   replace (S (S q)-C) with (S (S q-C)) by lia. rewrite Nat.mul_succ_l.
   revert Lo. generalize ((S q-C)*(dP d+3)) (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf k z)). intros. lia.
 - unfold lin3v14_face.rootRowF in Hi|-*. cbn [lin3f27_fold.rowsGrow] in Hi|-*. fold k q C d r in Hi|-*.
   unfold lin3f27_link.rowGrow in Hi|-*. replace (C/2) with (C/2) in E1 by reflexivity. rewrite E1. fold j in Hi.
   replace (S (S q)-C) with (S (S q-C)) by lia. rewrite Nat.mul_succ_l.
   revert Hi. generalize ((S q-C)*(dP d+3)) (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)). intros. lia.
Qed.
Theorem fold_lift_zero_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3w41_band.liftFour k q ->
 (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*2^pK k<=3*lin3i20_start.cL20*4096*lin3e699_pin.measured k q)%Z ->
 lin3e695_law.rootFirst k C -> C mod 2=0 -> 2*(8*k+64)<=C ->
 (64<=pK k)%Z -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb W Tt First M2 Big X64 EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3x92_cap.toll_zero k K X64 Tt) as Toll0.
 pose proof (lin3x92_cap.marker_zero k K Toll0) as J0.
 pose proof (lin3x92_cap.fee_cap k K X64 ltac:(destruct W as [W1 _];fold q;clear - W1;lia)) as Fc.
 pose proof (lin3w23_marker.last_marker k K X64) as Lq.
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 assert (Eq:lin3v16_mfour.qeWF n=PK k+4+uWide n*(PK k+3)+(lin3e705_gate.tailWait q)) by reflexivity.
 assert (Eu:uWide n=turnsLeft (S n) (18+4*q+4)).
 { unfold uWide,lin3v16_mfour.uWide,lin3e705_gate.tailPairs. fold k q. f_equal. clear. lia. }
 assert (Cq0:C<=q) by exact (lin3w01_gen.root_before n z Kz).
 set (qe:=lin3v16_mfour.qeWF n) in *.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *.
 set (gr:=lin3f27_link.rowGrow d r C (S (S q))).
 set (gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)).
 set (j:=wideMarker d r q) in *.
 assert (Ed:dP d=upperP k) by exact (lin3i08_join.root_scale k).
 assert (E1:lin3e716_iter.savedCount d r C (C/2) (S (S q)-C)=0).
 { replace (S (S q)-C) with (S (S q-C)) by lia. cbn [lin3e716_iter.savedCount]. replace (C+(S q-C)) with (S q) by lia. exact J0. }
 assert (E2:lin3e716_iter.savedCount d r C (C/2) (S q-C)=j).
 { replace (S q-C) with (S (q-C)) by lia. cbn [lin3e716_iter.savedCount]. replace (C+(q-C)) with q by lia. reflexivity. }
 assert (Gr1:lin3f27_link.rowGrow d r C (S q)+dP d+3=gr+j).
 { unfold gr,lin3f27_link.rowGrow. rewrite E1,E2. replace (S (S q)-C) with (S (S q-C)) by lia. rewrite (Nat.mul_succ_l (S q-C)).
   generalize ((S q-C)*(dP d+3)). intros. lia. }
 assert (RC:gr+j<=S (S q)/2+(S (S q)-C)*(dP d+3)+C/2+3*dP d+10).
 { unfold gr,lin3f27_link.rowGrow. rewrite E1. pose proof (lin3v06_grow.wide_le d r q) as Wl. fold j in Wl.
   pose proof (Nat.Div0.div_le_mono q (S (S q)) 2 ltac:(lia)) as Dl.
   generalize ((S (S q)-C)*(dP d+3)) Wl Dl. intros. lia. }
 assert (Sz:dP (profile k (S z))+39+(2*(3+z)+1)<=qe /\ qe+(gr+j)+gs+gs+16<=48*dP (profile k (S z)) /\ qe+(gr+j)+gs<=16*dP (profile k (S z))).
 { apply (stop_sizes0 n z qe (18+4*q+4) (S (S q)) (gr+j) Kz).
   - fold k q. clear. lia.
   - fold k q. clear. lia.
   - fold k q C. exact RC.
   - fold k q. rewrite Eq,Eu. clear. lia.
   - fold k q. rewrite Eq,Eu. unfold lin3e705_gate.tailWait. generalize (turnsLeft (S n) (18+4*q+4)*(PK k+3)). clear. intros. lia. }
 destruct Sz as (S1 & S2 & _).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (Nf:lin3v16_mfour.frWF n<>lin3f27_link.FV).
 { unfold lin3v16_mfour.frWF,lin3i39_rows.entryFront. destruct (Nat.even _);discriminate. }
 set (hi:=qe+dP d+3).
 set (lo:=hi-(2*(3+z)+1)).
 assert (Gp:dP d+3<=gr) by (unfold gr,lin3f27_link.rowGrow;generalize ((S (S q)-C)*(dP d+3));intros;lia).
 assert (Fee:lin3e717_paid.endBounds (dP d) (qe+dP d+1) (Z.to_N (valueAt d r (S q) 0-tollL (dP d)))).
 { destruct (lin3h95_scale.root_lean d r k C K eq_refl eq_refl eq_refl (lin3i49_form.plain_root k K)
     (proj2 (lin3e669_origin.bottom_ready k K)) Big) as (Cl & _).
   apply (lin3x92_scan.zero_fee d r C (S q) (qe+dP d+1) (lin3i49_form.plain_root k K) Cl ltac:(lia) ltac:(lia));
     [|exact J0|rewrite Ed;exact Toll0|rewrite Ed;exact Fc].
   rewrite Ed in Gp|-*. clear - S2 Lu Gp. lia. }
 assert (Lo1:Pnx (dP (lowD k 3))+39<=lo+2*(3+z)+1).
 { pose proof (lin3i08_join.root_scale k) as E3. unfold lo,hi. clear - S1 Rf Ed E3. unfold Pnx in *. lia. }
 assert (Hi1:hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP (lowD k 3))).
 { pose proof (lin3i08_join.root_scale k) as E3. rewrite E3. unfold hi. clear - Gr1 S2 Lu. lia. }
 destruct (first_guard0 k (lo+2*(3+z)+1) hi K First Big Lq Lo1 Hi1) as (Cq & G). fold C q in Cq,G.
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 assert (Mk:mk2 C=C/2) by exact (lin3w01_closed.half_even C M2).
 set (HI:=hi+lin3f27_link.rowGrow d r C (S q)+gs).
 assert (Gd:lin3x92_face.guardsF0 n z (lin3v16_mfour.frWF n) qe (S q) (C/2) lo hi HI (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z)).
 { unfold lin3x92_face.guardsF0. cbv zeta. fold k C d r.
   split;[clear - Cq;lia|]. split;[lia|]. split;[exact Nf|]. split;[exact J0|].
   split;[rewrite E2;exact Lq|]. split;[rewrite E2;exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
   split;[rewrite Ed;exact Toll0|]. split;[exact Fee|]. split;[pose proof (proj1 (lin3i09_trail.root_row_ok k C K Big)) as P128;change (dP (lowD k 3)) with (dP d) in P128;rewrite Ed in P128;unfold Pnx in Rf;clear - S1 Rf P128;lia|].
   split;[rewrite <-Mk;exact G|]. split;[|split;[unfold HI;lia|split;[unfold lo,hi;clear - S1;lia|]]].
   - rewrite Fr. apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ (lin3w48_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f)).
     + rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). unfold lo,hi. clear - S1. lia.
     + fold gs. pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM.
       unfold HI,hi. clear - S2 Lu LM Gr1 Ed. lia.
   - exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl). }
 pose proof (front_lift0 n z _ _ _ _ _ _ Kz Gd) as Front.
 pose proof (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T) as Sh.
 assert (Cl:closedL n z).
 { destruct Sh as (Ex & R3 & R4 & Ra).
   destruct (lin3x01_last.wide_turns n z Kz) as [U _].
   pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5. change (4^5) with 1024 in F5.
   exact (closedL_from n z Kz W ltac:(unfold lin3v16_mfour.uWide in U;clear - U F5;lia) J0 First M2 Tl Ex R3 R4 Ra). }
 assert (N4:4<=n) by (unfold k,level in Kz;lia).
 exact (lin3x92_face.face_step0 n0 z _ _ _ _ _ src lo hi HI _ Kz N4 Z1 Zb
   (lin3w48_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First)) Sh
   (stop_pass_lift0 n z K4 K Cl) Gd Front (lin3v16_mfour.cap_fold n0 z Kz K4) Start Nx).
Qed.
