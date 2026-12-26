From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e584_row lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e705_gate lin3e714_train lin3e716_iter lin3e787_stop lin3e83_law lin3e91_chain lin3f27_fold lin3f27_link lin3i08_pass lin3i22_rear lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_step lin3v06_coarse lin3v08_fold lin3v10_fold lin3v10_gen lin3v14_cross lin3v14_face lin3v14_size lin3w03_size lin3w11_size lin3w12_guards lin3w12_level lin3w13_fold lin3w18_pinch lin3w58_tight lin3w59_bridge lin3w59_read lin3w59_word.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e91_chain lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e705_gate lin3e716_iter.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3w12_level.levelT.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation profile := lin3e584_row.profile.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Definition uS n : nat := turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n))).
Lemma uS_uT n z : level n=z+7 -> lin3v08_fold.uT n=uS n+2.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (_ & _ & R). cbv zeta in R.
 assert (L:leftCount (S n)<=2) by (unfold leftCount;destruct (Nat.even _);lia).
 unfold lin3v08_fold.uT,uS,turnsLeft,lin3e705_gate.tailPairs.
 revert R L. generalize (lastTurn (level n)) (cntA (S n) false) (leftCount (S n)). intros q c l R L.
 replace (c-2*(18+4*q+2)-l) with ((c-2*(18+4*S q)-l)+2*2) by lia.
 rewrite Nat.div_add by lia. reflexivity.
Qed.
Lemma uS_four n z : level n=z+7 -> 4<=uS n.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (Nat.pow_nonzero 4 (5+z) ltac:(lia)) as P0.
 unfold uS,turnsLeft,leftCount,lin3e705_gate.tailPairs.
 revert R4 P0. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 P0.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even c);lia.
Qed.
Lemma qeSw_eq n : lin3w59_read.qeSw n=
 lin3e456_mar.sweep_size (S n)+5*PK (level n)+15+uS n*(PK (level n)+3)+(3+2*(lastTurn (level n)+2)).
Proof. reflexivity. Qed.
Theorem switch_sizes n z :
 level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 let qe:=lin3w59_read.qeSw n in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in
 let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T.
Proof.
 intros K k q C T qe gr gs.
 pose proof (uS_uT n z K) as E. unfold lin3v08_fold.uT,uS in E. fold k q in E.
 apply (lin3w11_size.stop_sizes n z qe (18+4*q+2) (S q) K);fold k q;[lia|lia| |];
  unfold qe;rewrite qeSw_eq;unfold uS;fold k q;rewrite E,Nat.mul_add_distr_r;
  generalize (turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)) (lin3e456_mar.sweep_size (S n));intros a b;lia.
Qed.
Theorem switch_room n z :
 level n=z+7 -> let k:=level n in let q:=lastTurn k in
 lin3w59_read.qeSw n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k).
Proof.
 intros K k q. destruct (switch_sizes n z K) as (_ & _ & A). cbv zeta in A. fold k q in A.
 pose proof (lin3w03_size.limit_up k z K) as L. pose proof (lin3w11_size.wide_half (lowD k 3) (lin3e504_hist.due k 0) q) as W.
 destruct (lin3v05_band.top_facts k z K) as (HF & _ & L1 & _ & _ & F1 & _). cbv zeta in HF,L1,F1.
 pose proof (lin3v06_coarse.dates_digits n z K) as (_ & _ & _ & D4). cbv zeta in D4. fold k q in D4.
 pose proof (Nat.Div0.mul_div_le q 2) as Q. pose proof (Nat.mul_le_mono_l 4 (2*P0K k+2) (4^(5+z)) ltac:(lia)) as M.
 revert A L W L1 D4 Q M F1. generalize (lin3w59_read.qeSw n) (wideMarker (lowD k 3) (lin3e504_hist.due k 0) q) (lin3e714_train.limit (upperP k)).
 generalize (dP (profile k (S z))) (4^(5+z)) (q/2) (4^(5+z)*(2*P0K k+2)). clearbody q. intros. lia.
Qed.
Theorem stop_pass_switch_pinch n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour -> lin3w59_read.switchBand k q ->
 4<=uS n -> Nat.even (uS n)=false -> 0<j ->
 lin3w59_read.qeSw n+j+1<=lin3e714_train.limit (upperP k) -> lin3w59_word.collideAt n q -> lin3v14_cross.rootF n ->
 lin3v14_face.stopPass n z (lin3i08_pass.startMeter m (Fb1R m)) lin3f27_link.FE (lin3w59_read.qeSw n) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K Stop Band U4 Ue J0 Lim Coll Rt.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 k U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (lin3w59_read.switch_reading n U c K4 K Stop Band U4 Ue J0 Lim Coll Site) as (mid & Run & At).
 exists mid. split;[exact Run|]. unfold lin3v14_face.passed. cbv zeta. subst m j. subst k. subst q C.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 replace (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (rootDate (level n))
   (mk2 (rootDate (level n))) (S (lastTurn (level n)-rootDate (level n))))
  with (wideMarker (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (lastTurn (level n)));[exact At|].
 unfold lin3e716_iter.savedCount.
 replace (rootDate (level n)+(lastTurn (level n)-rootDate (level n))) with (lastTurn (level n)) by lia. reflexivity.
Qed.
Theorem front_switch n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> lin3v14_face.guardsF n z lin3f27_link.FE (lin3w59_read.qeSw n) (S q) h lo hi HI fs ->
 lin3v14_face.frontF n z (lin3w59_read.qeSw n) (S q).
Proof.
 intros k q K Gd.
 pose proof (lin3w11_size.sweep_small n z K) as SW. pose proof (uS_uT n z K) as E.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 apply (lin3v14_size.front_band n z _ _ h lo hi HI fs (lin3v08_fold.uT n) K Gd);try lia;
  rewrite qeSw_eq,E,Nat.mul_add_distr_r;subst k q;revert SW EP;
  generalize (uS n*(PK (level n)+3)) (lin3e456_mar.sweep_size (S n));intros a b SW EP;lia.
Qed.
Theorem switch_guards n z X F U2 U3 U4 us :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in
 let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in let qe:=lin3w59_read.qeSw n in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3w12_level.fronts U4 us z=lin3f27_link.F1 ->
 lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3v14_face.guardsF n z lin3f27_link.FE qe (S q) (mk2 C) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C gr gs qe K Kz EX EF T Fl First Big Lq.
 destruct (lin3w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 pose proof (switch_sizes n z Kz) as Sz. cbv zeta in Sz.
 apply (lin3w12_guards.guards_free n z lin3f27_link.FE qe (lin3w13_fold.rowFs U2 U3 U4 us z) Kz First Big Lq).
 - discriminate.
 - exact Sz.
 - fold k C. rewrite Fr. exact (lin3w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f).
 - apply lin3w13_fold.last_front. exact Fl.
Qed.
Theorem pinch_switch_first_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour -> lin3w59_read.switchBand k q ->
 lin3w58_tight.tightB (2*PK k+2) (N.of_nat (lin3w59_word.restOf n q))=true ->
 Nat.even (turnsLeft (S n) (lin3e705_gate.tailPairs q))=false ->
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Band TB Ue J0 First Cq Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 assert (N4:4<=n) by (unfold k,level in Kz;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 destruct (lin3w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 pose proof (switch_guards n z X F U2 U3 U4 us K Kz EX EF T Fl First Big J0) as Gd.
 exact (lin3v14_face.face_step n0 z _ _ _ _ _ src _ _ _ _ Kz N4 Z1 Zb
   (lin3w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First))
   (lin3w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (stop_pass_switch_pinch n z K4 K Stop Band (uS_four n z Kz) Ue J0 (switch_room n z Kz)
      (lin3w59_bridge.collide_at n q TB) (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K)))))
   Gd (front_switch n z _ _ _ _ _ Kz Gd)
   (lin3v05_end.cap_step n (S z) ltac:(lia) O) Start Nx).
Qed.
