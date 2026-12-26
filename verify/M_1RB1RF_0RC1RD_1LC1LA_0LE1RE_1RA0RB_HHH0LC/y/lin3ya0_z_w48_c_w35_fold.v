(* lin3ya0_z_w48_c_w35_fold: lin3w48_c_w35_fold, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e437_six lin3e456_mar lin3e504_hist lin3e554_source lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e720_land lin3e787_stop lin3e83_law lin3f01_guard lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i08_join lin3i22_rear lin3i48_level lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3i49_rows lin3r_rules lin3v05_end lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v10_fold lin3v10_gen lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_size lin3xs6_z_v14_size lin3v15_last lin3xs6_z_v15_last lin3v15_root lin3xs6_z_v15_root lin3v18_facew lin3xs6_z_v18_facew lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w12_rowg lin3xs6_z_w12_rowg lin3w35_face lin3xs6_z_w35_face lin3w35_link lin3xs6_z_w35_link lin3w35_second lin3xs6_z_w35_second lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3ya0_z_w48_c_w16_fold lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w18_pinch lin3ya0_z_w48_c_w18_pinch lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e554_source lin3e668_law lin3e671_law.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay.
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e787_stop.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop.
From L3 Require Import lin3e504_hist.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w35_fold.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation profile := lin3e584_row.profile.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation FE := lin3f27_link.FE.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Open Scope nat_scope.
Theorem rows_rest k z X U2 U3 U4 us fr : 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (lin3e653_start.horizonX k)=U2 ->
 lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 lin3xs6_z_w03_size.rowsAll2 11 (Pnx (Pnx (upperP k))) (fr,3) (rowsUp k z)
  ((frontOf (slotOf U3),3)::(fronts U4 us 0,3)::lin3w12_guards.aboveF (fun i=>(fronts U4 us i,3)) z).
Proof.
 intros K Kz EX E2 T.
 destruct (lin3ya0_z_w48_c_w17_rest.row3 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & _ & _ & B).
 destruct (lin3ya0_z_w48_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & _ & C).
 specialize (B fr). specialize (C (frontOf (slotOf U3))).
 pose proof (lin3xs6_z_w12_guards.above_all k (fun i=>(fronts U4 us i,3)) z 13
   (fun i Hi=>proj2 (proj2 (lin3ya0_z_w48_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX E2 T i Hi)))) as Ab.
 pose proof (lin3i48_shape.scale_top k 0) as S0. cbn [Nat.add lin3f27_fold.liftP] in S0. rewrite <-S0 in Ab.
 pose proof (lin3i49_rows.dp4 k (k-7) ltac:(clear - K;lia)) as E4.
 unfold rowsUp,lin3i48_shape.thirdRow,lin3i48_shape.fourthRow,lin3xs6_z_w12_guards.freeAt in *. cbv zeta in *.
 destruct B as (B1 & B2). destruct C as (C1 & C2).
 cbn [lin3xs6_z_w03_size.rowsAll2].
 split;[reflexivity|]. split;[exact B1|]. split;[exact B2|].
 split;[exact E4|]. split;[rewrite <-E4;exact C1|]. split;[exact C2|exact Ab].
Qed.
Theorem guards_tight n z X F U2 U3 U4 us (fr:lin3f27_link.front) qe :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> lin3ya0_z_w48_c_w24_two.paidT k X F U2=true -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 (2*(8*Z.of_nat k+64)<=U2)%Z -> fronts U4 us z=lin3f27_link.F1 ->
 lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q -> fr<>lin3f27_link.FV ->
 Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T ->
 lin3xs6_z_w35_face.guardsFT n z fr qe C (lin3e720_land.slots k C) (S q) (lin3e259_index.markerAt 2 C) (lin3i48_shape.secondRow k)
  (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C T gr gs K Kz EX EF Tp Tr B2 Fl First Big Lq Nf (S1 & S2 & _).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U2 K EX EF Tp) as (V2 & _ & _ & J5 & Ends).
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. fold T in Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf. fold T in Rf.
 assert (Ed:dP (lowD k 3)=upperP k) by exact (lin3i08_join.root_scale k).
 destruct (lin3xs6_z_v15_root.root_guard_any k fr (qe-(2*(3+z)+1)+2*(3+z)+1) qe K First Big Lq Nf
   ltac:(rewrite Ed;clear - S1 Rf;lia) ltac:(rewrite Ed;fold C q gr;clear - S2 Lu;lia)) as (Cq & G). fold C q in Cq,G.
 destruct (lin3w48_c_w12_level.slot_at (lin3e653_start.horizonX k) U2 V2 ltac:(clear - B2 V2;lia)) as (S3 & Es).
 destruct (lin3xs6_z_w35_second.second_tight k 10%Z f _ _ K ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)
   ltac:(clear - B2 V2;lia) ltac:(clear - J5;lia) S3 Es Ends) as (G2 & F2).
 pose proof (rows_rest k z X U2 U3 U4 us (frontOf (slotOf U2)) K Kz EX V2 Tr) as Up.
 pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM.
 pose proof (lin3i49_form.limit_mono (Pnx (upperP k)) (Pnx (Pnx (upperP k))) ltac:(unfold Pnx;clear;lia)) as LM2.
 pose proof (lin3v18_facew.rowsW_len k z (lin3i48_shape.secondRow k)) as Len.
 pose proof (lin3i48_shape.scale_top k z) as Top. fold T in Top.
 assert (Eg:gs=lin3f27_link.rowGrow (secondD k) (initialUpper k) (lin3e653_start.horizonX k) (S (finalK k))+lin3f27_fold.rowsGrow (rowsUp k z)) by reflexivity.
 assert (Le:length (rowsUp k z)=2+z) by (unfold lin3v18_facew.rowsW in Len;cbn [length] in Len;unfold rowsUp;cbn [length];clear - Len;lia).
 unfold lin3xs6_z_w35_face.guardsFT. cbv zeta. fold k. fold C q. fold gr.
 change (lin3v18_facew.rowsW k z (lin3i48_shape.secondRow k)) with (lin3i48_shape.rowsOf k z). fold gs. rewrite Fr.
 split;[clear - Cq;lia|]. split;[exact (lin3v10_fold.marker_half C)|]. split;[exact Nf|]. split;[exact G|].
 split.
 - change (lin3i48_shape.rowsOf k z) with (lin3i48_shape.secondRow k::rowsUp k z).
   unfold lin3i48_shape.secondRow,lin3w48_c_w13_fold.rowFs. cbv zeta. cbn [lin3xs6_z_w35_link.okT].
   split;[reflexivity|]. split;[clear - J5;lia|]. split;[|split;[exact F2|]].
   + apply G2.
     * change (Pnx (Pnx (upperP k))+39<=qe-(2*(3+z)+1)).
       pose proof (lin3i49_form.lift_le (2+z) (Pnx (Pnx (upperP k)))) as Li. cbn [Nat.add lin3f27_fold.liftP] in Top,Li. clear - Li Top S1. lia.
     * change (dP (secondD k)) with (Pnx (upperP k)). clear - S2 Lu LM Eg. lia.
   + apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ Up).
     * rewrite Le. cbn [Nat.add lin3f27_fold.liftP] in Top|-*. clear - Top S1. lia.
     * clear - S2 Lu LM LM2 Eg. lia.
 - split;[clear;lia|]. split;[clear - S1;lia|]. apply lin3w48_c_w13_fold.last_front. exact Fl.
Qed.
Theorem fold_two_tight_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3ya0_z_w48_c_w24_two.paidT k X F U2=true -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 (2*(8*Z.of_nat k+64)<=U2)%Z -> fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Ar First Cq Big EX EF Tp Tr B2 Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 destruct (lin3w48_c_w16_fold.stop_facts n z Kz Stop Ar) as (Tg & Room & Cnt & Gt & En & Nen & U4' & Lq).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U2 K EX EF Tp) as (V2 & Tl & S2 & J5 & _).
 assert (Q1:PK k+3+turnsLeft (S n) (S (18+4*q))*(PK k+3)<=lin3v14_cross.qeCrossF n).
 { unfold lin3v14_cross.qeCrossF. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia. }
 assert (Q2:lin3v14_cross.qeCrossF n<=lin3e456_mar.sweep_size (S n)+4*PK k+11+turnsLeft (S n) (S (18+4*q))*(PK k+3)+2*q+20).
 { unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia. }
 destruct (lin3xs6_z_w48_c_w16_fold.occ_sizes n z _ (S (18+4*q)) Kz ltac:(fold k q;clear;lia) Q1 Q2) as (_ & _ & _ & Lim).
 pose proof (lin3xs6_z_w11_size.stop_sizes n z _ (S (18+4*q)) (S q) Kz ltac:(fold k q;clear;lia) (conj (le_n _) (le_S _ _ (le_n _))) Q1 Q2) as Sz.
 assert (Sh:lin3v14_face.shapeF n z).
 { unfold lin3v14_face.shapeF. cbv zeta. fold k.
   destruct (lin3ya0_z_w48_c_w17_rest.row3 k z X U2 U3 U4 us K Kz EX V2 Tr) as (_ & E & O3 & _). destruct (lin3ya0_z_w48_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX V2 Tr) as (_ & O4 & _).
   split;[exact E|]. split;[exact O3|]. split;[exact O4|]. intros i Hi. exact (proj1 (proj2 (lin3ya0_z_w48_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX V2 Tr i Hi))). }
 assert (Ew:lin3i48_level.entryW n z).
 { unfold lin3i48_level.entryW. cbv zeta. fold k. split;[exact (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX V2 Tr)|]. split;[exact S2|left;exact First]. }
 pose proof (guards_tight n z X F U2 U3 U4 us FE _ K Kz EX EF Tp Tr B2 Fl First Big Lq ltac:(discriminate) Sz) as Gd.
 destruct (lin3v14_size.turns_near n) as (T1 & T2). cbv zeta in T1,T2. fold k q in T1,T2.
 refine (lin3xs6_z_w35_face.tight_first_step n0 z _ FE _ (turnsLeft (S n) (S (18+4*q))) src _ _ _ _ Kz Z1 Zb
   (lin3xs6_z_v15_last.last_crossTwo_fold n K4 K Stop Tg Room Cnt Ar Gt En Nen U4' Lim (fun _=>Lq))
   (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K)))) Ew Sh Gd
   _ _ _ _ _ Start Nx).
 - fold n. clear - T1. lia.
 - fold n. clear - T2. lia.
 - fold n k q. unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia.
 - fold n k q. unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia.
 - change (lin3v08_fold.capT n (S z)). apply lin3v08_size.cap_step_two;[clear - Kz Z1;unfold k,level in Kz;lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia.
Qed.
End WidthS.
