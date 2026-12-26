From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_last lin3e699_guard lin3e699_pin lin3e705_end lin3e714_train lin3e715_saved lin3e716_iter lin3e720_land lin3e786_switch lin3e787_stop lin3e83_law lin3e91_chain lin3ex7_c_w12_level lin3ex7_c_w13_fold lin3ex7_c_w16_fold lin3ex7_c_w18_pinch lin3ex7_c_w24_fold lin3ex7_pow lin3f27_fold lin3f27_link lin3i08_join lin3i22_rear lin3i42_link lin3i42_low lin3i48_level lin3i48_shape lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3v08_size lin3v10_gen lin3v13_scan lin3v14_face lin3v15_faceg lin3v15_last lin3v16_four lin3v21_four lin3w03_size lin3w11_size lin3w23_marker lin3w24_room lin3x47_face lin3x47_link lin3x47_root.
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
From L3 Require Import lin3e695_law lin3e696_last.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e699_pin.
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
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e699_pin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e91_chain lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e716_iter.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Notation F1 := lin3f27_link.F1.
Local Notation qeFourF := lin3v16_four.qeFourF.
Local Notation uFour := lin3v16_four.uFour.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation growP := lin3x47_link.growP.
Local Notation profile := lin3e584_row.profile.
Local Open Scope nat_scope.
Theorem front_bandP n z fr qe u0 sv g h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) -> lin3x47_face.guardsFP n z fr qe u0 sv g (S q) h lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 lin3x47_face.frontFP n z qe u0 sv (S q) h.
Proof.
 intros k q K U0 (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold lin3x47_face.frontFP. cbv zeta. intros q' W.
 unfold lin3x47_face.winFP in W. cbv zeta in W. destruct W as [Lo Hi].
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
 unfold lin3f27_link.rowGrow in G. unfold lin3x47_link.growP in Hi.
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
 revert G Hi Sv H1 H2 H3 H4 Hh. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
Definition rootX n : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 ~lin3e695_law.rootFirst k C /\ lin3e696_last.rootFull k C /\ S C<=q /\ lin3e786_switch.secondToll k=true /\
 lin3e653_start.horizonX k<=lin3e668_law.finalCall C.
Theorem pass_full n z M fr qe :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 rootX n -> lin3v15_faceg.lastPass n M fr qe ->
 lin3x47_face.stopPassP n z M fr qe (S C) (lin3e720_land.slots k C) (lin3x47_root.fullPay k) (S q) (mk2 C).
Proof.
 intros k q C (NF & Fu & Cq & Toll & Hx) LP. subst k q C.
 unfold lin3x47_face.stopPassP. cbv zeta. intros U w R c Site EU.
 pose proof (lin3x47_root.full_rear (level n) U _ _ NF Fu Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At).
 exists mid. split;[exact Run|].
 unfold lin3x47_face.passedP. cbv zeta.
 replace (S (lastTurn (level n))-S (rootDate (level n))) with (S (lastTurn (level n)-S (rootDate (level n)))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 exact At.
Qed.
Theorem guards_full n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let sv:=lin3e720_land.slots k C in
 7<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+dP d+3+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 lin3v15_last.rowsG n z (lin3i42_link.botG (lin3f27_link.FE,3) sv) qe lo hi HI (growP d r (S C) (mk2 C) (S q)) fs ->
 lin3x47_face.guardsFP n z fr qe (S C) sv (lin3x47_root.fullPay k) (S q) (mk2 C) lo hi HI fs.
Proof.
 intros k C q d r sv K NF Fu Big Lq Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (lin3x47_root.full_guardV k fr _ (hi+dP d+3) K NF Fu Big Lq Nf Lo Hi) as (Cq & Hh & G).
 unfold lin3x47_face.guardsFP. cbv zeta. fold k C q d r sv.
 split;[lia|]. split;[exact Hh|]. split;[exact Nf|].
 split;[exact G|]. split;[intros y Y;exact (lin3x47_root.full_ends k y K NF Fu Y)|].
 split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Theorem full_step n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v15_faceg.lastPass n M fr qe -> rootX n ->
 lin3i48_level.entryW n z -> lin3v14_face.shapeF n z ->
 lin3x47_face.guardsFP n z fr qe (S C) (lin3e720_land.slots k C) (lin3x47_root.fullPay k) (S q) (mk2 C) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek Z1 Zc LP Rt Ew Sh Gd V1 V2 QL QH Cap Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 exact (lin3x47_face.face_stepP n0 z M fr qe (S C) (lin3e720_land.slots k C) (lin3x47_root.fullPay k) (S q) (mk2 C) src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (pass_full n z M fr qe Rt LP) Gd
   (front_bandP n z fr qe (S C) _ _ _ lo hi HI fs v Ek ltac:(fold k C;lia) Gd V1 V2 QL QH) Cap Start Nx).
Qed.
Theorem last_four_fold_lean n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossFour ->
 lin3v21_four.leanRoomFour n -> 4<=uFour n ->
 qeFourF n+j<=lin3e714_train.limit (upperP k) ->
 lin3v15_faceg.lastPass n (lin3e395_band.initial_width m (Fb1R m)) F1 (qeFourF n).
Proof.
 intros m k q j K4 K Stop Ar U4 Lim.
 subst m j. subst k q.
 unfold lin3v15_faceg.lastPass. cbv zeta. intros U c Site.
 pose proof (lin3v21_four.site_tail_room n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST (lin3v21_four.room_of_lean n K Ar) Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3v21_four.four_reading_fold_lean n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 rewrite <-Len. exact At.
Qed.
Lemma grow_full k :
 let C:=rootDate k in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 S C<q ->
 growP d r (S C) (mk2 C) (S q)<=lin3f27_link.rowGrow d r C (S q) /\
 lin3f27_link.rowGrow d r (S C) (S q)+dP d+3=growP d r (S C) (mk2 C) (S q)+1.
Proof.
 intros C q d r Cq. unfold growP,lin3f27_link.rowGrow.
 rewrite lin3x47_root.mk_succ.
 replace (S q-S C) with (S (q-S C)) by lia. replace (S q-C) with (S (S (q-S C))) by lia.
 unfold lin3e716_iter.savedCount. replace (S C+(q-S C)) with q by lia. replace (C+S (q-S C)) with q by lia.
 pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
 pose proof (Nat.div_mod_eq (S C) 2). pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)).
 split;lia.
Qed.
Theorem full_guards_four n z X F U2 U3 U4 us :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let qe:=qeFourF n in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let gr:=growP d r (S C) (mk2 C) (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q ->
 lin3x47_face.guardsFP n z F1 qe (S C) (lin3e720_land.slots k C) (lin3x47_root.fullPay k) (S q) (mk2 C)
   (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C qe d r gr gs K Kz EX EF T Fl NF Fu Big Lq.
 destruct (lin3ex7_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 destruct (lin3ex7_c_w24_fold.four_window n) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 destruct (lin3w11_size.stop_sizes n z qe (18+4*q+3) (S q) Kz ltac:(fold k q;clear;lia) (conj (le_n _) (le_S _ _ (le_n _))) W1 W2)
   as (S1 & S2 & _).
 fold k q C in S1,S2. fold d r gs in S1,S2.
 destruct (lin3x47_root.full_layers k K Lq NF Fu) as (Cq & _). fold C d r q in Cq.
 destruct (grow_full k Cq) as (Ge & Gq). fold C q d r gr in Ge,Gq.
 pose proof (lin3w03_size.limit_up k z Kz) as Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (Ed:dP d=upperP k) by exact (lin3i08_join.root_scale k).
 apply (guards_full n z F1 qe);fold k C q d r.
 - exact K.
 - exact NF.
 - exact Fu.
 - exact Big.
 - exact Lq.
 - discriminate.
 - rewrite Ed. clear - S1 Rf. lia.
 - rewrite Ed in Gq|-*. clear - S2 Lu Ge Gq. lia.
 - unfold lin3v15_last.rowsG. cbv zeta. fold k gs gr. split;[|split;[|split]].
   + apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ (eq_ind_r (fun x=>lin3w03_size.rowsAll2 10 (Pnx (upperP k)) x _ _) (lin3ex7_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f) Fr)).
     * rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
     * fold gs. pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM. clear - S2 Lu LM Ge. lia.
   + apply le_n.
   + clear - S1. lia.
   + rewrite Fr. apply lin3ex7_c_w13_fold.last_front. exact Fl.
Qed.
Theorem fold_four_full_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossFour -> (13*2^pK k<=60*256*1021*1021*lin3e699_pin.measured k q)%Z -> (64<=pK k)%Z ->
 ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Edge P64 NF Fu Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 destruct (lin3x47_root.full_layers k K Lq NF Fu) as (Cq & _). fold C q in Cq.
 destruct (lin3ex7_c_w24_fold.four_window n) as (W1 & W2). cbv zeta in W1,W2. fold k q in W1,W2.
 destruct (lin3ex7_c_w16_fold.occ_sizes n z _ (18+4*q+3) Kz ltac:(fold k q;clear;lia) W1 W2) as (_ & _ & _ & Lim). fold k q in Lim.
 assert (N4:4<=n) by (unfold k,level in Kz;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 destruct (lin3v16_four.turns_any n 3 ltac:(lia)) as [T1 T2]. cbv zeta in T1,T2. fold (uFour n) in T1,T2.
 apply (full_step n0 z _ F1 (qeFourF n) (uFour n) src _ _ _ _ Kz Z1 Zb
   (last_four_fold_lean n K4 K Stop (lin3w24_room.lean_room n K Stop Edge) (lin3ex7_c_w24_fold.turns_four3 n z Kz)
      (Nat.le_trans _ _ _ (Nat.le_add_r _ 2) Lim))
   (conj NF (conj Fu (conj (Nat.lt_le_incl _ _ Cq) (conj Tl (lin3v10_gen.horizon_call k K)))))
   (lin3ex7_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_intror (or_introl Fu)))
   (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (full_guards_four n z X F U2 U3 U4 us K Kz EX EF T Fl NF Fu Big Lq));
  try (clear - T1 T2;lia); try exact Cap; try exact Start; try exact Nx.
 all: change (S n0) with n; fold k; fold q.
 1,2: clear - T1 T2;lia.
 all: unfold qeFourF; cbv zeta; subst k q; lia.
Qed.
End WidthS.
