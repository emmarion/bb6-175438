(* lin3xy6_olds (stage lin3xy6): THE GROWTH OF THE OLD ROWS FROM ROW THREE UP, whatever row three does.
   olds k z  : the growth of the rows 3.. as quiet rows (lin3xu0_level.oldV).   old_cap : lin3v22_cap.rear_grow for it, with no test on row three.   old_limit : lin3z07_rows22.rear_limit for it, same proof.
   rear_le   : the rows of the end's size (lin3f34_entry.rearRows, whose shape depends on row three) grow at most by one extra turn of row four more.   No level cap. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e38_lvl lin3e41_tow lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e699_guard lin3e714_train lin3e768_choose lin3f27_fold lin3f34_entry lin3v05_band lin3v06_coarse lin3v19_hbot lin3v22_cap.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e714_train.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_entry lin3e584_row.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e768_choose lin3f34_entry lin3f27_fold lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f34_entry lin3v19_hbot.
Local Open Scope nat_scope.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
From L3 Require Import lin3f34_rows.
From L3 Require lin3e572_depth lin3e572_real lin3e565_tail lin3e565_seed lin3e767_fund lin3e570_slots lin3e570_row lin3e769_test lin3e775_choice lin3w11_size lin3i49_final lin3e437_six lin3e257_measured lin3xu0_level lin3xu0_row lin3i48_shape lin3i49_rows lin3v06_grow lin3v05_step lin3xe2_rows lin3f34_rows lin3xw1_rows.
Lemma square_third P : (4*(16*P+40)+16)*(4*(16*P+40)+16)=4096*(P*P)+(176*128)*P+176*176.
Proof.
 replace (4*(16*P+40)+16) with (16*(4*P+11)) by lia.
 assert (E:(4*P+11)*(4*P+11)=16*(P*P)+88*P+121) by ring.
 revert E. generalize (P*P),(4*P+11). intros a b E.
 replace (16*b*(16*b)) with (16*(16*(b*b))) by ring. rewrite E. lia.
Qed.
Local Transparent lin3f27_link.rowGrow horizonX horizonY.
Local Notation oldV := lin3xu0_level.oldV.
Definition olds (k z:nat) : nat := rowsGrow (List.map (oldV k) (List.seq 1 (2+z))).
Lemma grow_cons (w:rowD) ws : rowsGrow (w::ws)=rowsGrow [w]+rowsGrow ws.
Proof. change (w::ws) with ([w]++ws). apply lin3xe2_rows.grow_app. Qed.
Theorem old_cap n z : let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T2:=S (m-x) in
 k=z+7 -> T2*(P2+3)+x/2+3*P2+10+olds k z<=(S (S q)-C)*(P+3)+8*dP (lin3e584_row.profile k (S z)).
Proof.
 intros k q C P P2 m x T2 Kz. assert (K:7<=k) by lia.
 pose proof (lin3v06_grow.grow_all n z Kz) as G. unfold lin3v05_step.growCap in G. cbv zeta in G. fold k in G.
 destruct (lin3e668_law.final_bounds k (rootDate k) K (lin3e671_law.root_date k K)) as [XF _]. cbv zeta in XF.
 assert (Eq:List.map (oldV k) (List.seq 0 (3+z))=oldV k 0::List.map (oldV k) (List.seq 1 (2+z))) by reflexivity.
 rewrite (lin3xu0_level.old_rows k z K),Eq in G. clear Eq.
 rewrite (grow_cons (lin3i48_shape.rootRow k)),(grow_cons (oldV k 0)) in G. fold (olds k z) in G. set (rest:=olds k z) in *.
 unfold lin3i48_shape.rootRow,lin3xu0_level.oldV in G. cbv zeta in G. cbn [lin3f27_fold.rowsGrow] in G.
 change (dP (lin3e257_measured.lowD k 3)) with (upperP k) in G. change (lin3xu0_row.rD k 0) with (lin3e437_six.secondD k) in G. change (lin3xu0_row.rU k 0) with (horizonX k) in G. change (lin3xu0_row.rM k 0) with (S (finalCall (rootDate k))) in G.
 unfold lin3f27_link.rowGrow in G. rewrite lin3i49_rows.dp2 in G.
 fold C q P m x in G,XF. fold m x in XF. replace (S m-x) with T2 in G by (unfold T2;lia).
 revert G. fold P2. generalize (T2*(P2+3)),((S (S q)-C)*(P+3)). clearbody rest. clear. intros. lia.
Qed.
Theorem old_limit n z :
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (lin3e584_row.profile k (S z)) in
 k=z+7 ->
 hi3+olds k z+3*D+Pnx D+40<=limit (PL k 3).
Proof.
 intros k C P P2 m x T hi hi3 D K. unfold hi3,hi.
 pose proof (old_cap n z K) as RG. cbv zeta in RG. fold k C P P2 m x T D in RG.
 assert (Hq:8*lastTurn k+38<=2*(19+4*lastTurn k)) by lia.
 pose proof (lin3v22_cap.base_cap n z (19+4*lastTurn k) K Hq) as BC. cbv zeta in BC. fold k C P D in BC.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT1 & HT2 & HT3 & Hz & FL & _). cbv zeta in HF,HT1,HT2,HT3. fold D in HT1,HT2,HT3.
 destruct (lin3v06_coarse.dates_digits n z K) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 assert (M2:m/2<=m) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (E3:PL k 3=16*P+40) by (change (PL k 3) with (Pnx (Pnx (upperP k)));fold P;unfold Pnx;lia).
 unfold limit. rewrite !Nat.pow_2_r. rewrite E3.
 assert (FM:4^(5+z)*(2*P0K k+5)<=P0K k*(2*P0K k+5)) by (apply Nat.mul_le_mono_r;lia).
 rewrite (square_third P).
 replace ((4*P+16)*(4*P+16)) with (16*(P*P)+128*P+256) by ring.
 assert (PP:P*P=64*(P0K k*P0K k)+256*P0K k+256) by (rewrite EP;ring).
 replace (P0K k*(2*P0K k+5)) with (2*(P0K k*P0K k)+5*P0K k) in FM by ring.
 unfold Pnx in *.
 set (W2:=T*(4*P+8+3)) in *. set (RP:=(S (S (lastTurn k))-C)*(P+3)) in *.
 set (rg:=olds k z) in *. set (bh:=lin3v19_hbot.baseH n (19+4*lastTurn k)) in *.
 set (FT:=4^(5+z)*(2*P0K k+5)) in *. set (F:=4^(5+z)) in *. set (p0:=P0K k) in *. set (x2:=x/2) in *. set (m2:=m/2) in *.
 set (PPv:=P*P) in *. set (ppv:=p0*p0) in *.
 clearbody W2 RP rg bh FT F p0 x2 m2 D m C PPv ppv P.
 clear -RG BC CH C12 M2 HF HT3 FM PP EP. lia.
Qed.
Theorem rear_le n z : let k:=level n in k=z+7 -> rowsGrow (rearRows k z)<=olds k z+lin3xu0_level.cost k 2 true.
Proof.
 intros k Kz. assert (K:7<=k) by lia.
 assert (MP:finalCall (rootDate k)+4<=upperP k).
 { destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k in CH. destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
   assert (EP:upperP k=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   unfold lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (rootDate k-12) 4). lia. }
 pose proof (proj1 (lin3xu0_row.date_stop k 0 K)) as D0. pose proof (proj1 (lin3xu0_row.date_stop k 1 K)) as D1.
 assert (Yh:horizonY k<=upperP k).
 { change (lin3xu0_row.rM k 0) with (S (finalCall (rootDate k))) in D0. change (lin3xu0_row.rM k 1) with (lin3e565_tail.thirdLength (lin3xu0_row.rU k 0)) in D1. change (lin3xu0_row.rU k 1) with (horizonY k) in D1.
   unfold lin3e565_tail.thirdLength in D1. pose proof (Nat.Div0.mul_div_le (lin3xu0_row.rU k 0-9) 4). lia. } destruct (lin3e768_choose.extra k) eqn:Ex; [|rewrite (lin3xw1_rows.rear_old k z K Kz Ex);apply Nat.le_add_r].
 assert (T:behindRows k z++shiftRows k z (k-7-z)=List.map (oldV k) (List.seq 3 z)).
 { replace (k-7-z) with 0 by lia. unfold shiftRows. rewrite List.app_nil_r,lin3v22_cap.behind_above. exact (lin3xu0_level.old_above k z). }
 assert (O:olds k z=rowsGrow [oldV k 1]+(rowsGrow [oldV k 2]+rowsGrow (List.map (oldV k) (List.seq 3 z)))) by (unfold olds;cbn [Nat.add List.seq List.map];rewrite (grow_cons (oldV k 1)),(grow_cons (oldV k 2));reflexivity).
 assert (J:horizonY k<lin3e565_tail.thirdLength (horizonX k)).
 { unfold lin3e768_choose.extra,lin3e768_choose.missing in Ex. cbv zeta in Ex. apply andb_true_iff in Ex. destruct Ex as (Ex & _). apply andb_true_iff in Ex. destruct Ex as (Ex & _). apply Nat.ltb_lt. exact Ex. }
 assert (R3:forall v,rowsGrow [(lin3e572_depth.desc (lin3e572_real.thirdData k 0),lin3e572_depth.base (lin3e572_real.thirdData k 0),S (horizonY k),lin3e565_tail.thirdLength (horizonX k),v)]<=rowsGrow [oldV k 1]).
 { intro v. rewrite (lin3i49_final.third_base k K). unfold oldV. cbn [lin3f27_fold.rowsGrow]. rewrite !Nat.add_0_r.
   change (lin3xu0_row.rD k 1) with (lin3e572_depth.desc (lin3e572_real.thirdData k 0)). change (lin3xu0_row.rU k 1) with (horizonY k). change (lin3xu0_row.rM k 1) with (lin3e565_tail.thirdLength (horizonX k)).
   destruct (Nat.eq_dec (S (horizonY k)) (lin3e565_tail.thirdLength (horizonX k))) as [E|E].
   - rewrite <-E. unfold lin3f27_link.rowGrow. rewrite Nat.sub_diag,Nat.sub_succ_l,Nat.sub_diag by lia. cbn [lin3e716_iter.savedCount Nat.mul]. pose proof (lin3w11_size.wide_half (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3xu0_row.rR k 1) (horizonY k)) as W. pose proof (Nat.Div0.div_le_mono (horizonY k) (S (horizonY k)) 2 ltac:(lia)). pose proof (Nat.div_mod_eq (horizonY k) 2). pose proof (Nat.div_mod_eq (S (horizonY k)) 2). pose proof (Nat.mod_upper_bound (horizonY k) 2). pose proof (Nat.mod_upper_bound (S (horizonY k)) 2). assert (Dz:dP (lin3e572_depth.desc (lin3e572_real.thirdData k 0))=Pnx (Pnx (upperP k))) by reflexivity. rewrite Dz. unfold Pnx. lia.
   - apply lin3xu0_level.step_grow. lia. }
 rewrite O. unfold rearRows. cbv zeta. rewrite Ex,T. destruct (lin3e775_choice.takeShort k);[apply Nat.le_0_l|]. destruct (lin3e768_choose.needsCarry k).
 - destruct (lin3e769_test.bandCheck k);[apply Nat.le_0_l|]. rewrite (grow_cons (extraRow k)),(grow_cons (extraFourth k)).
   assert (A:rowsGrow [extraRow k]<=rowsGrow [oldV k 1]) by exact (R3 _).
   assert (B:rowsGrow [extraFourth k]<=rowsGrow [oldV k 2]+lin3xu0_level.cost k 2 true).
   { change (lin3f27_link.rowGrow (lin3xu0_row.rD k 2) (lin3xu0_row.rR k 2) (lin3xu0_row.rU k 2) (S (lin3xu0_row.rM k 2))+0<=lin3f27_link.rowGrow (lin3xu0_row.rD k 2) (lin3xu0_row.rR k 2) (lin3xu0_row.rU k 2) (lin3xu0_row.rM k 2)+0+lin3xu0_level.cost k 2 true).
     rewrite !Nat.add_0_r. unfold lin3xu0_level.cost. apply lin3xu0_level.raise_grow. exact (proj1 (lin3xu0_row.date_stop k 2 K)). }
   lia.
 - rewrite (grow_cons (paidRow k)),(grow_cons (fourthRow k)). change (rowsGrow [fourthRow k]) with (rowsGrow [oldV k 2]).
   assert (A:rowsGrow [paidRow k]<=rowsGrow [oldV k 1]) by exact (R3 _). lia.
Qed.
