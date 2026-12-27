(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e105_to_e707_train e110_to_h08_path e115_to_e362_gate
 e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e185_to_e650_third e20_to_ex5_tie e224_to_e483_uniform e227_to_e335_child e229_to_e549_four
 e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e27_to_e28_merge e27_to_e38_up
 e27_to_xv8_fall e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e772_index e395_to_e761_measure e39_to_w08_pow
 e409_to_h50_bridge e40_to_e108_tow e426_to_f44_endv e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass
 e477_to_f03_head e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e547_to_h17_limit e565_to_exv_law e586_to_e762_edge e629_to_e636_short
 e630_to_e674_lift e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e714_to_x04_gap e715_to_v19_ctwo
 e732_to_v12_mid e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e775_to_xu2_fall
 e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step e89_to_e701_range f14_to_v07_marg f17_to_h93_rows i02_to_v14_face i03_to_v13_slot
 i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face i05_to_w59_pinchs i12_to_w12_guards i24_to_x05_three i47_to_v14_pinchs m1_to_m2_reent
 v04_band_to_bsite v14_to_v15_turn v15_to_x01_empty w12_to_w14_rootg w22_to_xh1_guard.
From L3 Require lin3f03_guard lin3v18_second lin3w11_size.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.

Module lin3v18_facew.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle
 lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition rowsW k z (w2:lin3f27_fold.rowD) : list lin3f27_fold.rowD :=
 w2::lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z.
End lin3v18_facew.

Module lin3x05_pass.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e437_six lin3e554_source lin3e668_law lin3e716_fields lin3e41_tow lin3e221_loop lin3r_rules
 lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition secondOcc k : lin3f27_fold.rowD :=
 let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let x:=lin3e653_start.horizonX k in
 (d,r,x,S (lin3e668_law.finalCall (S (rootDate k))),lin3e729_caller.returnFields d r x).
Lemma final_le C : lin3e668_law.finalCall C<=lin3e668_law.finalCall (S C)<=S (lin3e668_law.finalCall C).
Proof.
 unfold lin3e668_law.finalCall.
 pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.div_mod_eq (S C-12) 4).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C-12) 4 ltac:(lia)). lia.
Qed.
Lemma occ_grow k z : 6<=k ->
 lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))<=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)+4*Pnx (PK k)+rootDate k+20.
Proof.
 intro K. unfold rowsW,lin3v18_facew.rowsW,lin3i48_shape.rowsOf,secondOcc,lin3i48_shape.secondRow. cbv zeta.
 cbn [lin3f27_fold.rowsGrow].
 assert (E2:dP (lin3e437_six.secondD k)=4*Pnx (PK k)+8).
 { rewrite lin3i49_rows.dp2. change (upperP k) with (Pnx (PK k)). unfold Pnx. lia. }
 pose proof (final_le (rootDate k)) as F.
 pose proof (lin3v18_second.horizon_final k K) as Hx.
 assert (F4:lin3e668_law.finalCall (S (rootDate k))<=rootDate k).
 { unfold lin3e668_law.finalCall. apply Nat.Div0.div_le_upper_bound. lia. }
 unfold lin3f27_link.rowGrow.
 set (x:=lin3e653_start.horizonX k) in *. set (d:=lin3e437_six.secondD k) in *. set (r:=lin3e554_source.initialUpper k).
 set (m:=lin3e668_law.finalCall (rootDate k)) in *. set (m':=lin3e668_law.finalCall (S (rootDate k))) in *.
 assert (Sv:lin3e716_iter.savedCount d r x (x/2) (S m'-x)<=S m'/2).
 { replace (S m'-x) with (S (m'-x)) by lia. cbn [lin3e716_iter.savedCount].
   refine (Nat.le_trans _ _ _ (lin3v06_grow.wide_le d r (x+(m'-x))) _). apply Nat.Div0.div_le_mono. lia. }
 pose proof (Nat.div_mod_eq (S m') 2) as H2.
 pose proof (Nat.mul_le_mono_r (S m'-x) (S (S m-x)) (dP d+3) ltac:(lia)) as M. rewrite Nat.mul_succ_l in M.
 revert Sv H2 M. generalize (lin3e716_iter.savedCount d r x (x/2) (S m'-x)),(lin3e716_iter.savedCount d r x (x/2) (S m-x)),
  ((S m'-x)*(dP d+3)),((S m-x)*(dP d+3)),(S m'/2),(S m' mod 2),(x/2). intros. lia.
Qed.
End lin3x05_pass.

Module lin3x05_merge.
Import lin3e659_bound lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place
 lin3e368_origin lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space lin3e712_rest lin3e93_sweep.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem occ_merge_base n U c :
 let k:=level n in let q:=lastTurn k in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 6<=k -> chooseStop k q=MergeTwo ->
 (15*lin3e701_range.deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k))%Z ->
 occSite n U c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q (occRear k U) MergeTwo dst.
Proof.
 intros k q j d K Stop Max (_ & Test & Site).
 fold k q in Test,Site. rewrite Stop in Test,Site. cbn [selected] in Site.
 exact (lin3v04_tail.tail_merge_base n q _ c (lin3e700_space.room_to_cross n K) Test Max Site).
Qed.
Theorem occ_merge_band n U c :
 let k:=level n in let q:=lastTurn k in
 6<=k -> lin3v04_band.fullBand k q -> occSite n U c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q (occRear k U) MergeTwo dst.
Proof.
 intros k q K B Site.
 exact (occ_merge_base n U c K (lin3v04_band.full_stop _ _ B) (lin3v04_band.full_deficit k K B) Site).
Qed.
Theorem middle_root k :
 let C:=rootDate k in let x:=lin3x05_guard.contact k in
 6<=k -> C mod 2=1 -> lin3e774_residue.middle (dP (lowD k 3)) x -> lin3x05_three.mergePrice k C.
Proof.
 intros C x K Odd M.
 destruct (lin3x05_three.root_digit k C K (lin3e671_law.root_date k K) Odd) as [D _].
 apply (lin3x05_three.middle_price k C K Odd M).
 exact (lin3x05_good.first_good k x ltac:(lia) D M).
Qed.
End lin3x05_merge.

Module lin3x05_case.
Import lin3e257_measured lin3e41_tow lin3e671_law lin3e786_switch lin3e223_place lin3v09_root lin3e772_index.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e699_guard.lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Definition lowBand k : Prop :=
 rootDate k mod 2=1 /\ (15*chargeAt (dP (lowD k 3)) (contact k)<=112*4^Z.of_nat (dP (lowD k 3)))%Z.
Lemma low_price k : lowBand k -> occupiedPrice k (rootDate k).
Proof. intros [O R]. split;[exact O|]. left. exact R. Qed.
Theorem low_four k : lowBand k -> (contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros (_ & R). change (upperP k) with (dP (lowD k 3)). unfold chargeAt in R.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem case_one k : 6<=k -> rootDate k mod 4=1 -> lowBand k ->
 lin3x05_site.occCase k /\ (contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof. intros K M P. split;[left;exact (conj M (low_price k P))|exact (low_four k P)]. Qed.
End lin3x05_case.

Module lin3x05_last.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e41_tow lin3e221_loop lin3r_rules lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law
 lin3e786_switch lin3e223_cycle lin3e223_place lin3e221_blocks lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e137_cnt lin3e91_chain
 lin3e700_space.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem site_tailO n U c :
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 7<=k -> lin3f01_site.tailGuard n q mode -> occSite n U c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q (occRear k U) mode dst.
Proof.
 intros k q mode K Guard (_ & Test & Site).
 exact (lin3f01_site.selected_tail n q _ mode c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) Test Guard Site).
Qed.
End lin3x05_last.

Module lin3x05_shape.
Import lin3e659_bound lin3e257_measured lin3e41_tow lin3e221_loop lin3e699_guard lin3e671_law lin3e786_switch lin3e504_hist.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Lemma root_big n z : level n=z+7 -> 2*(8*level n+64)<=rootDate (level n).
Proof.
 intro K. destruct (lin3v06_coarse.coarse_root n z K) as [_ R2]. cbv zeta in R2.
 pose proof (lin3v06_grow.pow_lin z) as P. lia.
Qed.
End lin3x05_shape.

Module lin3w16_fold.
Import lin3e659_bound lin3e257_measured lin3e668_law lin3e41_tow lin3e221_loop lin3r_rules lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law
 lin3e223_cycle lin3e223_place lin3e221_blocks lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e137_cnt lin3e700_space
 lin3e716_iter.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem stop_facts n z : let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 k=z+7 -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3f01_site.tailGuard n q CrossTwo /\ partialSpace n q /\ 2*(18+4*q)+12<=cntA m false /\
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) /\ enables k j d /\ ~enables k (j+2) (S d) /\ 4<=turnsLeft m (S (18+4*q)) /\
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q.
Proof.
 intros m k q d j Kz Stop Ar. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 split;[exact (lin3f03_guard.four_guard n q CrossTwo Room Cnt (lin3f03_guard.arith_four _ q _ Ar))|]. split;[exact Room|]. split;[exact Cnt|].
 split;[exact (lin3i09_gate.gates_last k (PeanoNat.Nat.lt_le_incl _ _ K))|]. split;[exact (lin3i09_gate.enables_two k (PeanoNat.Nat.lt_le_incl _ _ K) Stop)|].
 split.
 { pose proof (lin3e787_stop.stop_exact k q (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl) as S0. rewrite Stop in S0.
   unfold lin3e787_stop.stopSpec in S0. cbv zeta in S0. destruct S0 as [_ Two]. unfold j,d,nextEight,twoExtra.
   replace (20+8*q+8+8+2) with (20+8*(q+2)+2) by (clear;lia).
   replace (S (S (S (S (3+2*q))))) with (3+2*(q+2)) by (clear;lia). exact Two. }
 split.
 - assert (N:n=z+3) by (unfold k,level in Kz;(clear - Kz;lia)).
   destruct (lin3v05_front.cnt_closed m) as [C1 _].
   pose proof (lin3v06_coarse.dates_digits n z Kz) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
   destruct (lin3w11_size.turns_near m q (S (18+4*q))) as (_ & T2).
   + pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+4) by (unfold m;(clear - N;lia)). revert C1 D4 FZ Em. generalize (4^(5+z)) (cntA m false). clear. intros. lia.
   + clear. lia.
   + pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+4) by (unfold m;lia). revert C1 D4 FZ Em T2. generalize (4^(5+z)) (cntA m false) (turnsLeft m (S (18+4*q))). clear. intros. lia.
 - apply (lin3i09_last.two_marker k q (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl).
   unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). assumption.
Qed.
Theorem occ_sizes n z qe h : level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in let T:=dP (profile k (S z)) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let u:=turnsLeft (S n) h in let gr:=lin3f27_link.rowGrow d r C (S q) in let gs:=lin3f27_fold.rowsGrow (rowsW k z (secondOcc k)) in
 18+4*q<=h<=18+4*q+4 ->
 PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe /\ qe+gr+gs+gs+4<=lin3e714_train.limit (Pnx (upperP k)) /\ qe+gr+3<=lin3e714_train.limit (upperP k) /\
 qe+wideMarker d r q+2<=lin3e714_train.limit (upperP k).
Proof.
 intros Kz k q C T d r u gr gs Hh Q1 Q2. assert (K:7<=k) by (unfold k;clear - Kz;lia).
 destruct (lin3w11_size.stop_sizes n z qe h (S q) Kz Hh (conj (le_n _) (le_S _ _ (le_n _))) Q1 Q2) as (A & B & B2). cbv zeta in A,B,B2. fold k q d r T in A,B,B2.
 pose proof (lin3x05_pass.occ_grow k z (PeanoNat.Nat.lt_le_incl _ _ K)) as G. fold gs in G.
 pose proof (lin3w03_size.limit_up k z Kz) as L. fold T in L.
 pose proof (lin3w03_size.root_floor k z) as F. fold T in F.
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4. fold k q in D1,D2,D3,D4.
 pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:((clear; lia)) ltac:(clear;lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (Cq:S (rootDate k)<q) by (revert D2 D3 F5;generalize (4^(5+z));clear;intros;(clear - D2 D3 F5 k q;lia)).
 assert (L2:2*lin3e714_train.limit (upperP k)<=lin3e714_train.limit (Pnx (upperP k))).
 { unfold lin3e714_train.limit. replace (4*Pnx (upperP k)+16) with (2*(2*(4*upperP k+16)-8)) by (unfold Pnx;(clear - k; lia)).
   generalize (upperP k). clear. intro p. rewrite !Nat.pow_2_r. nia. }
 assert (Eg:gr+(dP d+3)<=lin3f27_link.rowGrow d r (rootDate k) (S q)+1 /\ wideMarker d r q<=gr).
 { unfold gr,C,lin3f27_link.rowGrow.
   replace (S q-S (rootDate k)) with (S (q-S (rootDate k))) by (clear - Cq;lia).
   replace (S q-rootDate k) with (S (S (q-S (rootDate k)))) by (clear - Cq;lia).
   cbn [lin3e716_iter.savedCount].
   replace (S (rootDate k)+(q-S (rootDate k))) with q by (clear - Cq;lia).
   replace (rootDate k+S (q-S (rootDate k))) with q by (clear - Cq;lia).
   pose proof (Nat.div_mod_eq (rootDate k) 2) as E1. pose proof (Nat.div_mod_eq (S (rootDate k)) 2) as E2.
   pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(clear;lia)) as E3. pose proof (Nat.mod_upper_bound (S (rootDate k)) 2 ltac:(clear;lia)) as E4.
   rewrite (Nat.mul_succ_l (S (q-S (rootDate k)))).
   set (w:=S (q-S (rootDate k))*(dP d+3)). clearbody w. set (j:=wideMarker d r q). clearbody j. set (p:=dP d). clearbody p.
   set (a1:=rootDate k/2) in *. set (a2:=S (rootDate k)/2) in *. set (b1:=rootDate k mod 2) in *. set (b2:=S (rootDate k) mod 2) in *. clearbody a1 a2 b1 b2.
   clear - E1 E2 E3 E4. lia. }
 destruct Eg as (Eg & Ew). change (dP d) with (Pnx (PK k)) in Eg.
 assert (Pq:q<=Pnx (PK k)) by (unfold Pnx,PK;clear - Ls;lia).
 change (upperP k) with (Pnx (PK k)) in F. unfold Pnx at 1 in F.
 split;[exact A|].
 revert B B2 G L F L2 Eg Ew Cq Pq. fold k in q.
 generalize (lin3f27_link.rowGrow d r (rootDate k) (S q)) (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)) (wideMarker d r q)
  (lin3e714_train.limit (upperP k)) (lin3e714_train.limit (Pnx (upperP k))) (Pnx (PK k)) (rootDate k).
 clearbody gr gs T q. clear. intros. lia.
Qed.
End lin3w16_fold.

Module lin3w43_scan.
Import lin3e15_ucls lin3e41_tow lin3e276_trail lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv
 lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_merge lin3e30_carry lin3e30_lv2 lin3e32_lv2 lin3e34_tr lin3e525_tick
 lin3e257_gate lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz.
Local Open Scope Z_scope.
Definition highScan d r rs :=
 let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 tested (dcl d) P (dlo d) (AP P) r rs /\
 x mod mZ (dh d)=dc d /\ lin3e773_lower.retryPrice d x /\
 x=outR d r (length rs).
Lemma high_labels d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 highScan d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 mergeB (S P) a b h (dtsN P)=Some (E,rho,m) /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E (D & Reg & Gap & Paid & Res & Rng & _) S0 R.
 pose proof D as (HP & _ & Cl & LO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J).
 assert (K4:(4<=P)%nat) by (destruct Reg as [T _];unfold P;lia).
 fold P in Gap,Paid,Res,Rng,J.
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 fold P in Q,X,Z0,V. fold x in X,Z0.
 change (lastPaid P r rs) with x in Res,Rng.
 rewrite <-R in V.
 destruct Cl as (OK & Run & Bound).
 destruct (crossU_last (dcl d) P (gapsOf P rs) L s n G OK Run ltac:(lia) ltac:(lia) S0 V)
   as (Bs & a & b & HX & Hs1 & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite R in ERe,EU,EBl. rewrite Q in EBl. rewrite X in ERe,EU.
 assert (HL6:(126<=6*LpN P)%N) by (clear - K4;destruct P as [|[|p]];[lia|lia|];rewrite !LpN_S;pose proof (LpN_pos p);lia).
 assert (EL6:L=(6*LpN P)%N) by (unfold L;rewrite lin3e0_fastphi.LpF_eq;reflexivity).
 assert (CD:contactData P x (sixGap P-ue (dcl d)) a b).
 { change (sixGap P) with L. split;[exact Hs1|]. split;[rewrite EL6;clear - Bound HL6;lia|].
   split;[|exact EU]. unfold gz in ERe. revert ERe. rewrite EL6.
   generalize (bOf (S P) a). revert HL6 Bound. generalize (LpN P),(ue (dcl d)). clear. intros. lia. }
 destruct (lin3e773_retry.retry_merge d x s n G (gapsOf P rs++[L]) Bs a b D Reg Rng Res HX CD) as (j & jm & H & rho & m & HX2 & M & O & A).
 fold P in HX2,M,O,A.
 assert (EP:PEof P=E) by (unfold PEof,E;(clear - P;lia)). rewrite EP in M,A.
 exists Bs,j,jm,H,rho,m.
 split;[exact HX2|]. split;[exact M|]. split;[|exact (conj O A)].
 unfold left_labels. rewrite EBl,<-(KR_KU P ltac:(clear - K4 P;lia)). reflexivity.
Qed.
Theorem high_merge d r rs g z X :
 let P:=dP d in let x:=lastPaid P r rs in
 let A:=128*4^Z.of_nat P in let PE:=(2*S P+2)%nat in
 let OG:=OGc (S P) (KR P) true in let PEv:=PEc (S P) (KR P) true in
 highScan d r rs -> (4100<=g)%N -> 0<=(A+1)*x+OG ->
 A*x+PEv-psi (FE PE tE) 0+Z.of_nat (cOv PE)<=Z.of_N g-4 ->
 AscV P X r (lvOf P (rs,sixGap P,Some g,None)::z) (Z.to_N X)
  (lvOf P (removelast (newL P r rs),Z.to_N ((A+1)*x+OG),None,
     Some (Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))))::z).
Proof.
 intros P x A PE OG PEv Scan Hg Hown Hroom s n G Hs EX EG.
 assert (Er:Z.of_N G-Z.of_N (bOf (S P) s)=r) by (clear - EG;lia).
 destruct (high_labels d r rs s n G Scan Hs Er) as (Bs & s1 & n1 & h & rhoE & nE & HX & EM & EBl & OGe & PEe).
 fold P in HX,EM,EBl,OGe,PEe. fold PE in EM,PEe. change (last (newL P r rs) 0) with x in OGe,PEe.
 fold A OG in OGe. fold A PEv in PEe.
 destruct (mergeB_ok (S P) s1 n1 _ _ PE rhoE nE 4100 0inf 0inf EM ltac:(clear;lia)) as (_ & HrE & _).
 pose proof (used_psi (FE PE tE) rhoE rhoE (or_introl eq_refl)
               ltac:(change (maxSN (FE PE tE)) with (LpN PE-1)%N;clear - HrE;lia) ltac:(clear;lia)) as EU.
 rewrite N.sub_diag in EU.
 assert (Hroom':(usedFN (FE PE tE) rhoE rhoE+N.of_nat (cOv PE)<=g-4)%N).
 { revert Hroom EU PEe Hg. generalize (psi (FE PE tE) rhoE),(psi (FE PE tE) 0),(A*x),PEv,
     (usedFN (FE PE tE) rhoE rhoE),(cOv PE). clear. intros. lia. }
 pose proof (ascR_merge P s n G (gapsOf P rs++[sixGap P]) g z Bs s1 n1 h PE rhoE nE HX EM Hg Hroom') as HA.
 unfold left_labels in EBl.
 assert (EBl':map Z.of_N (rev Bs)++[Z.of_N (5+3*rhoE+nE)]=
    X::(map (fun v=>KR P+6-3*v) (removelast (newL P r rs))++[Z.of_N (5+3*rhoE+nE)])).
 { rewrite EBl,EX. reflexivity. }
 destruct (newGs_vals Bs (5+3*rhoE+nE)%N _ _ EBl') as [F1 F2].
 rewrite F2,map_app,map_map in HA. cbn [map] in HA.
 assert (EF:fst (newGs Bs (5+3*rhoE+nE)%N)=Z.to_N X) by (rewrite <-F1,N2Z.id;reflexivity).
 rewrite EF in HA.
 assert (EMp:map (fun v:Z=>Z.to_N (KR P+6-3*v-2)) (removelast (newL P r rs))=
    gapsOf P (removelast (newL P r rs))).
 { unfold gapsOf. apply map_ext. intro v. f_equal. lia. }
 rewrite EMp in HA.
 assert (E1:Z.to_N (Z.of_N (5+3*rhoE+nE)-2)=Z.to_N ((A+1)*x+OG)).
 { f_equal. revert OGe. generalize ((A+1)*x),OG. clear. intros. lia. }
 assert (E2:(g-4-usedFN (FE PE tE) rhoE rhoE-N.of_nat (cOv PE))%N=
    Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))).
 { revert EU PEe Hroom'. generalize (psi (FE PE tE) rhoE),(psi (FE PE tE) 0),(A*x),PEv,
     (usedFN (FE PE tE) rhoE rhoE),(cOv PE). clear. intros. lia. }
 rewrite E1,E2 in HA. exact HA.
Qed.
End lin3w43_scan.

Module lin3w43_root.
Import lin3e41_tow lin3e570_row lin3e548_cut lin3e504_hist lin3e257_measured lin3e9_unit lin3e504_class lin3e323_land lin3e594_prefix lin3e664_solid
 lin3e669_origin lin3e669_align lin3e544_head lin3e525_tick lin3e8_arith lin3e34_tr lin3e15_ucls lin3e9_inv lin3e11_inv lin3e530_ledger lin3e259_index
 lin3e573_order.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow
 lin3e653_start.horizonX lin3e653_start.horizonY rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate
 lin3e502_date.first_date lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg KR AP
 lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e675_turn.canTurn lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Definition highPrice k C :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 C mod 2=1 /\ lin3e773_lower.retryPrice d (valueAt d r C (markerAt 2 C)).
Lemma high_root_scan k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 6<=k -> lin3e548_cut.firstOver k C -> highPrice k C ->
 lin3w43_scan.highScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F [Odd Rng].
 destruct (bottom_ready k K) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact (proj1 (lin3e773_lower.retry_limits d x Reg Rng)).
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(clear - Age I MC m;lia) ltac:(clear - MC m;lia) ltac:(clear - Age MC m;lia) ltac:(clear - I m;lia)) XA). }
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. exact (Old i ltac:(lia)). }
 assert (Sol:intact d r C m).
 { unfold intact,solid. eapply Forall_impl;[|exact B]. intros v Hv. exact (Gap v Hv). }
 destruct (solid_record d r C m D Sol (proj1 MC)) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x).
 { unfold lastPaid. rewrite NL,trR_last. exact Last. }
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
   replace (S C-1) with C by lia. reflexivity. }
 assert (Ne:newL P a rs<>[]).
 { rewrite NL. intro Z0. pose proof (trR_length (KR P) (List.map gz (passGaps d r C m)) a) as Len.
   rewrite Z0 in Len. discriminate. }
 assert (T:Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (newL P a rs)).
 { rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split.
   - rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
     replace (S C-1) with C by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     split;[exact (Now i ltac:(clear - I m;lia))|].
     exact (bottom_land k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_land k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP. split;[|split;[exact Rng|]].
   + unfold x,d,r. rewrite bottom_price by lia.
     exact (proj2 (marker_class k (S C) m ltac:(clear - K;lia) ltac:(clear - MC m;lia)) ltac:(clear - Age MC m;lia)).
   + unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
End lin3w43_root.

Module lin3w43_face.
Import lin3e221_loop lin3r_rules lin3e671_law lin3e786_fields lin3e787_stop lin3e787_site lin3e700_space.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition enterOcc n : Prop :=
 forall U c,lin3e786_fields.atRoot n U c -> exists dst,c -[tm]->+ dst /\ occSite n U dst.
End lin3w43_face.

Module lin3w43_level.
Import lin3e257_measured lin3e668_law lin3e41_tow lin3e221_loop lin3r_rules lin3e9_unit lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e504_hist lin3e669_origin.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Definition highBand k : Prop := let A:=lin3e772_index.chargeAt (dP (lowD k 3)) (lin3x05_guard.contact k) in let P:=dP (lowD k 3) in
 (8*4^Z.of_nat P+3*Z.of_nat P+12<=A /\ A<=16*4^Z.of_nat P)%Z.
Theorem high_facts k : 6<=k -> rootDate k mod 4=1 -> highBand k ->
 lin3w43_root.highPrice k (rootDate k) /\ (lin3x05_guard.contact k<=AP (dP (lowD k 3)))%Z /\ (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K M [Lo Hi]. pose proof (proj1 (lin3e669_origin.bottom_ready k K)) as V.
 assert (Odd:rootDate k mod 2=1).
 { clear - M. pose proof (Nat.div_mod_eq (rootDate k) 4). pose proof (Nat.div_mod_eq (rootDate k) 2). pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia)). lia. }
 pose proof (proj1 (proj2 V)) as Reg.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(lia) ltac:(lia)) as Pw.
 assert (X0:(0<=lin3x05_guard.contact k)%Z).
 { pose proof (lin3w22_mid.upper_big k K) as G. change (upperP k) with (dP (lowD k 3)) in G. change (2^20)%Z with 1048576%Z in G. unfold lin3e772_index.chargeAt in Lo. clear - Lo G. lia. }
 assert (Pr:lin3e773_lower.retryPrice (lowD k 3) (lin3x05_guard.contact k)).
 { split;[exact X0|]. right. cbv zeta. split;[exact Lo|]. clear - Hi Pw. lia. }
 split;[exact (conj Odd Pr)|]. split;[exact (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr))|].
 change (upperP k) with (dP (lowD k 3)). unfold lin3e772_index.chargeAt in Hi. clear - Hi. lia.
Qed.
End lin3w43_level.
