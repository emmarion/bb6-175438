(* lin3xs6_z_v15_last: lin3v15_last WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v15_last. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e41_tow lin3e504_hist lin3e584_row lin3e659_bound lin3e670_initial lin3e671_law lin3e695_law lin3e699_guard lin3e700_space lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e720_land lin3e787_stop lin3e91_chain lin3f01_guard lin3f01_site lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i08_join lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3i16_three lin3xs6_z_i16_three lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i48_level lin3i48_shape lin3r_rules lin3v04_band lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3xs6_z_v08_fold lin3v10_fold lin3v11_tielevel lin3xs6_z_v11_tielevel lin3v13_scan lin3xs6_z_v13_scan lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_size lin3xs6_z_v14_size lin3v14_twin lin3xs6_z_v14_twin lin3v15_empty lin3xs6_z_v15_empty lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_root lin3xs6_z_v15_root lin3v15_turn lin3xs6_z_v15_turn.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
From L3 Require Import lin3e670_initial lin3e695_law.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space.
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
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space.
From L3 Require Import lin3e223_cycle lin3e91_chain lin3e699_guard lin3e671_law.
From L3 Require Import lin3e221_blocks lin3e787_stop.
From L3 Require Import lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e700_space lin3e716_iter.
From L3 Require Import lin3v15_last.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation guardsF := lin3xs6_z_v14_face.guardsF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation capF := lin3v14_face.capF.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation guardsFG := lin3xs6_z_v15_faceg.guardsFG.
Local Notation frontFG := lin3v15_faceg.frontFG.
Local Notation winFG := lin3v15_faceg.winFG.
Local Notation lastPass := lin3xs6_z_v15_faceg.lastPass.
Theorem last_crossTwo_pinch n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 lin3i08_join.trailOK n ->
 lastPass n (lin3i08_pass.startMeter m (Fb1R m)) lin3f27_link.FE (lin3v14_cross.qeCrossP n).
Proof.
 intros m k q K4 K Stop Tg Tr.
 unfold lin3i08_join.trailOK in Tr. cbv zeta in Tr. destruct Tr as (Room & Count & Ar & Gt & En & U4 & Pos & Jc).
 subst m. subst k. subst q.
 unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3xs6_z_i08_root.met_site_reading n (lastTurn (level n)) _ c1 K4 Room Count Stop Ar Gt En U4 Tgs ltac:(rewrite Len;exact Jc)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz.
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_cross.qeCrossP. cbv zeta.
 rewrite <-Len.
 match goal with |- context[lin3xs6_z_h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.
Theorem last_crossTwo_fold n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let jj:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d -> ~enables k (j+2) (S d) -> 4<=u ->
 lin3v14_cross.qeCrossF n+jj+2<=lin3e714_train.limit (upperP k) -> (Nat.even u=false -> 0<jj) ->
 lastPass n (lin3e395_band.initial_width m (Fb1R m)) lin3f27_link.FE (lin3v14_cross.qeCrossF n).
Proof.
 intros m k q d j u jj K4 K Stop Tg Room Count Ar Gt En Nen U4 Lim Pos.
 unfold lin3v14_cross.qeCrossF in Lim. cbv zeta in Lim.
 subst m jj u d j. subst k. subst q.
 unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3xs6_z_i16_three.three_site_reading n (lastTurn (level n)) _ c1 K4 Room Count Ar Gt En Nen U4 Tgs
   ltac:(rewrite Len;lia)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz.
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_cross.qeCrossF. cbv zeta.
 rewrite <-Len.
 match goal with |- context[lin3xs6_z_h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.
Theorem last_mergeTwo_fold n (full:bool) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> lin3v08_fold.bandT k q full ->
 lin3v08_fold.qeT n full+j+1<=lin3e714_train.limit (upperP k) -> 0<j ->
 lastPass n (lin3e395_band.initial_width m (Fb1R m)) (lin3v08_fold.frT n full) (lin3v08_fold.qeT n full).
Proof.
 intros m k q j K4 K B Lim J0. unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site.
 exact (lin3xs6_z_v08_fold.two_reading n U full c K4 K B Site Lim (fun _=>J0)).
Qed.
Theorem last_mergeTwo_pinch n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=2 -> lin3v04_band.fullBand k q ->
 lin3v14_twin.qeMP n+j+1<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v08_fold.uT n)=false -> 0<j) ->
 lastPass n (lin3i08_pass.startMeter m (Fb1R m)) (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n).
Proof.
 intros m k q j Ek K4 B Lim Pos. unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site.
 exact (lin3xs6_z_v14_twin.pinch_two_reading n U c K4 ltac:(fold k;lia) B (lin3v15_turn.turns_four_any n z Ek) Site Lim Pos).
Qed.
Theorem front_bandG n z fr qe u0 sv h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) -> guardsFG n z fr qe u0 sv (S q) h lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontFG n z qe u0 sv (S q).
Proof.
 intros k q K U0 (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold frontFG. cbv zeta. intros q' W.
 unfold winFG in W. cbv zeta in W. destruct W as [Lo Hi].
 cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G,G1.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 destruct G1 as (_ & _ & _ & _ & Gw & _).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0. clear Gw.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
   (u0/2) (S (lastTurn (level n))-u0)<=u0/2+1).
 { revert Sv0. destruct (S (lastTurn (level n))-u0) as [|a].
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
 revert Lo Hi G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh U0.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros.
 set (d:=S q-u0) in *.
 assert (D:d+u0=q+1) by (unfold d;lia).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*d)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v d X Y F T A2 B2 EY) as P2.
 clearbody d. revert Lo Hi G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq u0 2) as H3. pose proof (Nat.mod_upper_bound u0 2 ltac:(lia)) as H4.
 revert G Hi Sv H1 H2 H3 H4. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
Definition rowsG n z (f1:gfront) (qe lo hi HI grow:nat) (fs:list gfront) : Prop :=
 let k:=level n in
 lin3xs6_z_v11_tielevel.okL2 10%Z (Pnx (upperP k)) f1 lo HI (lin3i48_shape.rowsOf k z) fs /\
 hi+grow+lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)<=HI /\
 lo+2*(3+z)+1<=qe<=hi /\
 fst (List.last fs f1)=lin3f27_link.F1.
Theorem guards_first n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 rowsG n z (lin3i42_link.botG (lin3f27_link.FE,3) (lin3e720_land.slots k C)) qe lo hi HI (lin3f27_link.rowGrow d r C (S q)) fs ->
 guardsF n z fr qe (S q) (mk2 C) lo hi HI fs.
Proof.
 intros k C q d r K First Big Lq Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (lin3xs6_z_v15_root.root_guard_any k fr _ hi K First Big Lq Nf Lo Hi) as (Cq & G).
 unfold lin3xs6_z_v14_face.guardsF. cbv zeta. fold k C q d r.
 split;[lia|]. split;[exact (lin3v10_fold.marker_half C)|]. split;[exact Nf|].
 split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Theorem guards_empty n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let sv:=lin3v15_empty.emptySlot k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 rowsG n z (lin3i42_link.botG (lin3f27_link.FE,3) sv) qe lo hi HI (lin3f27_link.rowGrow d r (S C) (S q)) fs ->
 guardsFG n z fr qe (S C) sv (S q) (S (mk2 C)) lo hi HI fs.
Proof.
 intros k C q d r sv K Em Big Lq Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (lin3xs6_z_v15_empty.empty_guard k fr _ hi K Em Big Lq Nf Lo Hi) as (Cq & Hh & G & _).
 unfold lin3xs6_z_v15_faceg.guardsFG. cbv zeta. fold k C q d r sv.
 split;[lia|]. split;[exact Hh|]. split;[exact Nf|].
 split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Theorem first_step n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lastPass n M fr qe -> lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z fr qe (S q) (mk2 C) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek Z1 Zc LP Rt Ew Sh Gd V1 V2 QL QH Cap Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 exact (lin3xs6_z_v14_face.face_step n0 z M fr qe (S q) (mk2 C) src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (lin3xs6_z_v15_faceg.pass_first n z M fr qe Rt LP) Gd
   (lin3xs6_z_v14_size.front_band n z fr qe _ lo hi HI fs v Ek Gd V1 V2 QL QH) Cap Start Nx).
Qed.
Theorem empty_step n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lastPass n M fr qe -> lin3v15_faceg.rootE n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsFG n z fr qe (S C) (lin3v15_empty.emptySlot k) (S q) (S (mk2 C)) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek Z1 Zc LP Rt Ew Sh Gd V1 V2 QL QH Cap Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 exact (lin3xs6_z_v15_faceg.face_stepG n0 z M fr qe (S C) (lin3v15_empty.emptySlot k) (S q) (S (mk2 C)) src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (lin3xs6_z_v15_faceg.pass_empty n z M fr qe ltac:(fold k;lia) Rt LP) Gd
   (front_bandG n z fr qe (S C) _ _ lo hi HI fs v Ek ltac:(fold k C;lia) Gd V1 V2 QL QH) Cap Start Nx).
Qed.
