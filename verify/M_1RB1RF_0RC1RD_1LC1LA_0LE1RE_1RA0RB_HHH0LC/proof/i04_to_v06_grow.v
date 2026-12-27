(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget
 e30_to_e40_chk e313_to_e593_input e343_to_e695_law e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e499_to_e512_hit e549_to_i12_two e565_to_exv_law e585_to_e684_depth e586_to_e762_edge e644_to_e648_wide e648_to_x93_return
 e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e685_to_e687_link e742_to_v05_band e74_to_e196_spill e786_to_v10_fold e83_to_e89_tokj
 f17_to_h93_rows v06_to_v06_dates.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v05_front.
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3e699_guard lin3e671_law lin3e137_cnt.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Definition coarseW n z : Prop :=
 let k:=level n in let m:=S n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 3*C+k+30<=10*4^(5+z) /\ 2*4^(5+z)<=C /\ C<=q /\ 2*(18+4*q)+12<=cntA m false /\
 lin3f27_fold.rowsGrow (lin3i48_shape.rootRow k::lin3i48_shape.rowsOf k z)<=(S (S q)-C)*(dP (lowD k 3)+3)+8*T.
Lemma cnt_closed m :
 46*4^(m+2)<=6*cntA m false+3*m+22 /\ 6*cntA m false+3*m+19<=46*4^(m+2).
Proof.
 unfold cntA. destruct (Nat.even m) eqn:E.
 - pose proof (lin3e137_cnt.kL_ev m E) as H. assert (EP:(4^Z.of_nat (m+2))%Z=Z.of_nat (4^(m+2))) by (rewrite Nat2Z.inj_pow;reflexivity). rewrite EP in H. clear EP.
   revert H. generalize (lin3e137_cnt.kL m),(4^(m+2)). intros a b H. lia.
 - pose proof (lin3e137_cnt.kL_od m E) as H. assert (EP:(4^Z.of_nat (m+2))%Z=Z.of_nat (4^(m+2))) by (rewrite Nat2Z.inj_pow;reflexivity). rewrite EP in H. clear EP.
   revert H. generalize (lin3e137_cnt.kL m),(4^(m+2)). intros a b H. lia.
Qed.
Lemma lin_lo (u d X Y F T:nat) :
 2*F+2<=u+4*d -> T+3<=F*X -> Y+1=4*X -> 2*T+6+2*X<=u*X+d*Y+d.
Proof.
 intros A B E. pose proof (Nat.mul_le_mono_r _ _ X A) as M.
 assert (E2:u*X+d*Y+d=(u+4*d)*X) by nia.
 rewrite E2. refine (Nat.le_trans _ _ _ _ M). nia.
Qed.
Lemma lin_hi (u d X Y F T:nat) :
 3*(u+4*d)<=22*F -> F*X<=T+3*F -> Y+1=4*X -> 3*(u*X+d*Y)<=22*T+66*F.
Proof.
 intros A B E. pose proof (Nat.mul_le_mono_r _ _ X A) as M.
 assert (E2:u*X+d*Y+d=(u+4*d)*X) by nia. nia.
Qed.
End lin3v05_front.

Module lin3v06_coarse.
Import lin3e221_loop lin3e699_guard lin3e671_law lin3e83_law lin3e35_kap lin3e137_cnt.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Local Transparent pK.
Lemma level_system6 n z :
 level n=z+6 ->
 let k:=level n in let p:=Z.of_nat (P0K k) in let F:=Z.of_nat (4^(4+z)) in
 let C:=Z.of_nat (rootDate k) in let q:=Z.of_nat (lastTurn k) in let c:=Z.of_nat (cntA (S n) false) in
 let zz:=Z.of_nat z in
 (3*p+11=368*F /\ 256*(zz+1)<=F /\
  73983*(C-2)+2000*(2*(zz+6)+158)<=2000*p /\ 2000*p<=73984*(C+1)+2000*(2*(zz+6)+171) /\
  35991*(q+1)+1000*(2*(zz+6)+129)<1000*p /\ 1000*p<=35992*(q+2)+1000*(2*(zz+6)+132) /\
  184*F<=6*c+3*(zz+3)+22 /\ 6*c+3*(zz+3)+19<=184*F)%Z.
Proof.
 intro K. cbv zeta. assert (K7:6<=level n) by lia.
 pose proof (lin3v06_dates.root_hi (level n) K7) as RH. pose proof (lin3v06_dates.root_lo (level n) K7) as RL.
 pose proof (lin3v06_dates.turn_hi (level n) K7) as TH. pose proof (lin3v06_dates.turn_lo (level n) K7) as TL.
 pose proof (lin3v05_band.p0_pow (level n) ltac:(lia)) as PP.
 pose proof (lin3v06_dates.pow4_lin (level n) K7) as PL4. pose proof (lin3v06_dates.pow4_base (level n) K7) as PB4.
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 assert (EN:S n+2=S (4+z)) by (unfold level in K;lia).
 rewrite EN,Nat.pow_succ_r' in C1,C2.
 pose proof (Nat2Z.inj_pow 4 (level n)) as EP. change (Z.of_nat 4) with 4%Z in EP. rewrite <-EP in PL4,PB4. clear EP.
 assert (E4:4^level n=16*4^(4+z)).
 { rewrite K. replace (z+6) with (2+(4+z)) by lia. rewrite Nat.pow_add_r. reflexivity. }
 rewrite E4 in PP,PL4,PB4. unfold pK in RH,RL,TH,TL.
 assert (EK:Z.of_nat (level n)=(Z.of_nat z+6)%Z) by lia.
 assert (EM:Z.of_nat (S n)=(Z.of_nat z+3)%Z) by (unfold level in K;lia).
 revert RH RL TH TL PP PL4 PB4 C1 C2 EM EK.
 generalize (P0K (level n)),(4^(4+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),(S n),(level n).
 intros p F C q c m k RH RL TH TL PP PL4 PB4 C1 C2 EM EK.
 split;[clear -PP;lia|]. split;[clear -PL4 PB4 EK;lia|]. split;[clear -RH EK;lia|]. split;[clear -RL EK;lia|]. split;[clear -TH EK;lia|]. split;[clear -TL EK;lia|].
 split;[clear -C1 C2 EM;lia|clear -C1 C2 EM;lia].
Qed.
Lemma level_system n z :
 level n=z+7 ->
 let k:=level n in let p:=Z.of_nat (P0K k) in let F:=Z.of_nat (4^(5+z)) in
 let C:=Z.of_nat (rootDate k) in let q:=Z.of_nat (lastTurn k) in let c:=Z.of_nat (cntA (S n) false) in
 let zz:=Z.of_nat z in
 (3*p+11=368*F /\ 1024*(zz+1)<=F /\
  73983*(C-2)+2000*(2*(zz+7)+158)<=2000*p /\ 2000*p<=73984*(C+1)+2000*(2*(zz+7)+171) /\
  35991*(q+1)+1000*(2*(zz+7)+129)<1000*p /\ 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) /\
  184*F<=6*c+3*(zz+4)+22 /\ 6*c+3*(zz+4)+19<=184*F)%Z.
Proof.
 intro K. cbv zeta. assert (K7:7<=level n) by lia.
 pose proof (lin3v06_dates.root_hi (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as RH. pose proof (lin3v06_dates.root_lo (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as RL.
 pose proof (lin3v06_dates.turn_hi (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as TH. pose proof (lin3v06_dates.turn_lo (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as TL.
 pose proof (lin3v05_band.p0_pow (level n) ltac:(lia)) as PP.
 pose proof (lin3v06_dates.pow4_lin (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as PL4.
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 assert (EN:S n+2=S (5+z)) by (unfold level in K;lia).
 rewrite EN,Nat.pow_succ_r' in C1,C2.
 pose proof (Nat2Z.inj_pow 4 (level n)) as EP. change (Z.of_nat 4) with 4%Z in EP. rewrite <-EP in PL4. clear EP.
 assert (E4:4^level n=16*4^(5+z)).
 { rewrite K. replace (z+7) with (2+(5+z)) by lia. rewrite Nat.pow_add_r. reflexivity. }
 rewrite E4 in PP,PL4. unfold pK in RH,RL,TH,TL.
 assert (EK:Z.of_nat (level n)=(Z.of_nat z+7)%Z) by lia.
 assert (EM:Z.of_nat (S n)=(Z.of_nat z+4)%Z) by (unfold level in K;lia).
 revert RH RL TH TL PP PL4 C1 C2 EM EK.
 generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),(S n),(level n).
 intros p F C q c m k. intros. lia.
Qed.
Theorem coarse_root n z : level n=z+7 -> lin3v05_step.rootBand n z.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S.
 unfold lin3v05_step.rootBand. cbv zeta. rewrite K at 2.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem coarse_turn6 n z :
 level n=z+6 ->
 let k:=level n in
 2*4^(4+z)+8*lastTurn k+60<=cntA (S n) false /\ rootDate k<=lastTurn k /\
 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof.
 intro K. pose proof (level_system6 n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(4+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem coarse_turn n z :
 level n=z+7 ->
 let k:=level n in
 2*4^(5+z)+8*lastTurn k+60<=cntA (S n) false /\ rootDate k<=lastTurn k /\
 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem dates_digits6 n z :
 level n=z+6 ->
 let k:=level n in let F:=4^(4+z) in
 1000*lastTurn k<=3412*F.
Proof.
 intro K. pose proof (level_system6 n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(4+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem dates_digits n z :
 level n=z+7 ->
 let k:=level n in let F:=4^(5+z) in
 331*F<=100*rootDate k /\ 100*rootDate k<=332*F /\ 340*F<=100*lastTurn k /\ 1000*lastTurn k<=3412*F.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem coarse_grow n z : level n=z+7 -> lin3v05_step.growCap n z -> lin3v05_front.coarseW n z.
Proof.
 intros K G. destruct (coarse_root n z K) as [R1 R2]. destruct (coarse_turn n z K) as (_ & Cq & Cn).
 unfold lin3v05_front.coarseW. cbv zeta. split;[exact R1|]. split;[exact R2|]. split;[exact Cq|]. split;[exact Cn|exact G].
Qed.
End lin3v06_coarse.

Module lin3i04_rows.
Import lin3e41_tow lin3e227_upper lin3e570_row lin3e653_start lin3e584_row lin3e584_plan lin3e565_tail lin3e641_seed lin3e687_link lin3e763_facts
 lin3e648_wide lin3e586_orbit lin3e318_ratio lin3e641_band lin3e641_begin lin3e573_order lin3e586_gain lin3e647_price lin3e653_find lin3e653_site
 lin3e38_lvl.
Local Open Scope Z_scope.
Lemma pin_deadline d r m h :
 (m<=S h)%nat -> (forall u,(u<=h)%nat -> rowPrice d r u<=dM d) -> limitAt d r m=m.
Proof.
 intros B H. destruct (limit_spec d r m) as (L & [A|A] & _);[exact A|].
 destruct (Nat.eq_dec (limitAt d r m) m) as [J|J];[exact J|].
 specialize (H (limitAt d r m) ltac:(lia)). lia.
Qed.
Lemma account_capital k z a : (1<=z)%nat -> (z+a+6=k)%nat ->
 totalR (accountAt k z)=capital (profile k z) (amount k z).
Proof.
 intros L E. destruct (ready_all k z a ltac:(lia) L E) as (_ & _ & (_ & _ & _ & W)). exact W.
Qed.
Theorem pin_credit k z a m :
 (1<=z)%nat -> (z+a+6=k)%nat -> (m<=S (bound_age a))%nat ->
 limitAt (profile k z) (amount k z) m=m.
Proof.
 intros L Ek B. assert (K:(7<=k)%nat) by lia.
 pose proof (proj1 (profiles k z (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia))) as D.
 pose proof (generated_facts k z a L ltac:(lia)) as F.
 apply (pin_deadline _ _ m (bound_age a) B). intros u U.
 exact (credit_high k _ _ _ a u ltac:(lia) (proj1 (proj1 F)) D eq_refl U).
Qed.
End lin3i04_rows.

Module lin3v06_grow.
Import lin3e659_bound lin3e257_measured lin3e437_six lin3e554_source lin3e668_law lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law
 lin3e223_place lin3e35_kap lin3e570_row lin3e504_hist lin3e716_iter.
Local Notation profile := lin3e584_row.profile.
Local Notation PL := lin3e38_lvl.PL.
Local Notation amount := lin3e584_plan.amount.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation fourthAge := lin3e653_site.fourthAge.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalCall := lin3e668_law.finalCall.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation aboveRows := lin3i48_shape.aboveRows.
Local Opaque lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Transparent lin3f27_link.rowGrow lin3e716_iter.savedCount lin3e653_find.limitAt lin3e765_back.indexAge lin3e764_clock.ordinary
 lin3e653_site.fourthAge lin3e653_start.horizonY lin3e565_tail.thirdLength lin3e668_law.finalCall.
Definition topAge k z :=
 match z with 0=>fourthAge k | S i=>limitAt (profile k (S i)) (amount k (S i)) (indexAge k i) end.
Lemma limit_le d r m : limitAt d r m<=m.
Proof. unfold lin3e653_find.limitAt. exact (proj1 (lin3e653_find.boundary_spec _ m)). Qed.
Lemma wide_le d r u : lin3e659_bound.wideMarker d r u<=u/2.
Proof. unfold lin3e659_bound.wideMarker. exact (proj1 (lin3e653_find.boundary_spec _ (u/2))). Qed.
Lemma half_sum u m : u<=m -> m/2+u/2<=m.
Proof.
 intro H. pose proof (Nat.div_mod_eq m 2). pose proof (Nat.div_mod_eq u 2).
 revert H0 H1. generalize (m/2),(m mod 2),(u/2),(u mod 2). intros. lia.
Qed.
Lemma third_four x : 4*thirdLength x<=x.
Proof.
 unfold lin3e565_tail.thirdLength. pose proof (Nat.div_mod_eq (x-9) 4) as E.
 revert E. generalize ((x-9)/4),((x-9) mod 4). intros. lia.
Qed.
Lemma row_cap d r u m : u<=m -> rowGrow d r u m<=m/2+(m-u)*(dP d+3)+u/2+3*dP d+10.
Proof.
 intro H. unfold lin3f27_link.rowGrow.
 assert (S:lin3e716_iter.savedCount d r u (u/2) (m-u)<=m/2).
 { unfold lin3e716_iter.savedCount. destruct (m-u) as [|a] eqn:E.
   - apply Nat.Div0.div_le_mono. exact H.
   - refine (Nat.le_trans _ _ _ (wide_le d r (u+a)) _). apply Nat.Div0.div_le_mono. lia. }
 revert S. generalize (lin3e716_iter.savedCount d r u (u/2) (m-u)),((m-u)*(dP d+3)),(m/2),(u/2). intros. lia.
Qed.
Lemma tele_step (t m u W W':nat) : 4*m<=t -> u<=m -> W'<=4*W -> (m-u)*W'+u*W'<=t*W.
Proof.
 intros A B C. rewrite <-Nat.mul_add_distr_r. replace (m-u+u) with m by lia.
 pose proof (Nat.mul_le_mono_l _ _ m C) as X. pose proof (Nat.mul_le_mono_r _ _ W A) as Y.
 rewrite Nat.mul_assoc,(Nat.mul_comm m 4) in X. lia.
Qed.
Lemma row_step d r u m t P :
 u<=m -> 4*m<=t -> dP d+3<=4*(P+3) -> rowGrow d r u m+u*(dP d+3)<=t*(P+3)+m+3*dP d+10.
Proof.
 intros A B C. pose proof (row_cap d r u m A) as R. pose proof (tele_step t m u (P+3) (dP d+3) B A C) as X.
 pose proof (half_sum u m A) as HS.
 revert R X HS. generalize (rowGrow d r u m),((m-u)*(dP d+3)),(u*(dP d+3)),(t*(P+3)),(m/2),(u/2). intros. lia.
Qed.
Lemma index_top k i : indexAge k i=thirdLength (topAge k i).
Proof.
 destruct i as [|j];[reflexivity|].
 unfold topAge,lin3e765_back.indexAge. cbn [lin3e764_clock.ordinary].
 destruct (lin3e764_clock.ordinary k j) as [m s]. reflexivity.
Qed.
Lemma grow_app ws1 : forall ws2,rowsGrow (ws1++ws2)=rowsGrow ws1+rowsGrow ws2.
Proof.
 induction ws1 as [|[[[[d r] u] m] v] ws1 IH];intro ws2;[reflexivity|].
 cbn [List.app lin3f27_fold.rowsGrow]. rewrite IH. lia.
Qed.
Lemma pl_next k j : PL k (S j)=4*PL k j+8.
Proof. change (PL k (S j)) with (Pnx (PL k j)). unfold Pnx. lia. Qed.
Lemma above_tele k z :
 rowsGrow (aboveRows k z)+topAge k z*(PL k (4+z)+3)+4*PL k 4<=
  fourthAge k*(PL k 4+3)+z*(fourthAge k+10)+4*PL k (4+z) /\ topAge k z<=fourthAge k.
Proof.
 induction z as [|i [IH TA]].
 - cbn [lin3i48_shape.aboveRows lin3f27_fold.rowsGrow topAge]. rewrite Nat.add_0_r. split;lia.
 - cbn [lin3i48_shape.aboveRows]. rewrite grow_app. unfold lin3i48_shape.aboveRow. cbv zeta.
   cbn [lin3f27_fold.rowsGrow]. change (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i)) with (topAge k (S i)).
   set (u:=topAge k (S i)). set (d:=profile k (S i)). set (r:=amount k (S i)).
   assert (U:u<=indexAge k i) by (apply limit_le).
   pose proof (third_four (topAge k i)) as TF. rewrite <-(index_top k i) in TF.
   assert (DP:dP d=4*PL k (4+i)+8).
   { unfold d. rewrite lin3e684_depth.price_at. replace (4+S i) with (S (4+i)) by lia. apply pl_next. }
   pose proof (row_step d r u (indexAge k i) (topAge k i) (PL k (4+i)) U TF ltac:(lia)) as RS.
   replace (4+S i) with (S (4+i)) by lia. rewrite (pl_next k (4+i)). rewrite DP in RS.
   split;[|lia].
   assert (E:S i*(fourthAge k+10)=i*(fourthAge k+10)+fourthAge k+10) by lia. rewrite E.
   revert IH RS U TF TA.
   generalize (rowsGrow (aboveRows k i)). generalize (rowGrow d r u (indexAge k i)).
   generalize (topAge k i*(PL k (4+i)+3)). generalize (u*(4*PL k (4+i)+8+3)).
   generalize (fourthAge k*(PL k 4+3)). generalize (i*(fourthAge k+10)).
   intros. lia.
Qed.
Lemma close_arith g1 g2 g3 g4 gA R CW XW YW UW TW hq hc C q X Y u4 m2 m3 m4 P1 P2 P3 P4 A T F p z :
 g1<=hq+R+hc+3*P1+10 -> g2+XW<=CW+m2+3*P2+10 -> g3+YW<=XW+m3+3*P3+10 -> g4+UW<=YW+m4+3*P4+10 ->
 gA+TW+4*P4<=UW+z*(u4+10)+4*A ->
 hq<=q+1 -> hc<=C -> P2=4*P1+8 -> P3=4*P2+8 -> P4=4*P3+8 -> T=4*A+8 -> P1=8*p+16 ->
 4*m2<=C -> 4*m3<=X -> X<=m2 -> 4*m4<=Y -> Y<=m3 -> u4<=m4 ->
 CW=C*(P1+3) -> 26*(A+3)<=TW -> F*(2*p+2)<=T -> 100*C<=332*F -> 1000*q<=3412*F ->
 368*F=3*p+11 -> 1024*(z+1)<=F ->
 g1+(g2+(g3+(g4+gA)))<=R+8*T.
Proof.
 intros H1 H2 H3 H4 HA Hq Hc E2 E3 E4 ET E1 M2 M3 XM M4 YM UM EC TT FT CF QF PF ZF.
 subst CW P2 P3 P4 T P1.
 assert (UC:u4<=C) by lia.
 pose proof (Nat.mul_le_mono_r _ _ (8*p+16+3) CF) as N1.
 pose proof (Nat.mul_le_mono_l _ _ z UC) as N2.
 pose proof (Nat.mul_le_mono_l _ _ z CF) as N3.
 assert (PZ:8*z+200<=p) by (clear - PF ZF;lia).
 pose proof (Nat.mul_le_mono_l _ _ F PZ) as N4.
 lia.
Qed.
Lemma dp_third k : dP (lin3e572_depth.desc (lin3e572_real.thirdData k 0))=PL k 3.
Proof. reflexivity. Qed.
Lemma pow_lin z : 1024*(z+1)<=4^(5+z).
Proof.
 induction z as [|z IH];[apply Nat.eq_le_incl;reflexivity|].
 replace (5+S z) with (S (5+z)) by lia. rewrite Nat.pow_succ_r'. lia.
Qed.
Theorem grow_top n z :
 level n=z+7 -> 26<=topAge (level n) z -> lin3v05_step.growCap n z.
Proof.
 intros K TOP. unfold lin3v05_step.growCap. cbv zeta.
 destruct (lin3v06_coarse.coarse_root n z K) as [_ R2]. destruct (lin3v06_coarse.coarse_turn n z K) as (_ & Cq & _).
 destruct (lin3v06_coarse.dates_digits n z K) as (_ & CH & _ & QH). cbv zeta in R2,Cq,CH,QH.
 set (k:=level n) in *. assert (K7:7<=k) by lia.
 destruct (lin3v05_band.top_facts k z K) as (HF & _ & L2 & _). cbv zeta in HF,L2.
 pose proof (pow_lin z) as PZ.
 destruct (lin3e668_law.final_bounds k (rootDate k) (PeanoNat.Nat.lt_le_incl _ _ K7) (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K7))) as [XF _].
 destruct (above_tele k z) as [AT TA].
 set (C:=rootDate k) in *. set (q:=lastTurn k) in *.
 assert (E1:dP (lowD k 3)=8*P0K k+16) by (change (dP (lowD k 3)) with (Pnx (PK k));unfold Pnx,PK;lia).
 assert (E2:dP (lin3e437_six.secondD k)=4*dP (lowD k 3)+8).
 { rewrite lin3i49_rows.dp2. change (dP (lowD k 3)) with (Pnx (PK k)). change (upperP k) with (Pnx (PK k)). unfold Pnx. clear - k;lia. }
 assert (E3:PL k 3=4*dP (lin3e437_six.secondD k)+8).
 { rewrite lin3i49_rows.dp2. change (PL k 3) with (Pnx (Pnx (upperP k))). generalize (upperP k). intro w. unfold Pnx. lia. }
 assert (E4:PL k 4=4*PL k 3+8) by (apply pl_next).
 assert (ET:dP (profile k (S z))=4*PL k (4+z)+8).
 { rewrite lin3e684_depth.price_at. replace (4+S z) with (S (4+z)) by (clear;lia). apply pl_next. }
 assert (C12:4*S (finalCall C)<=C).
 { unfold lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as E.
   revert E. generalize ((C-12)/4),((C-12) mod 4). intros. clear - C E PZ R2;lia. }
 pose proof (row_cap (lowD k 3) (lin3e504_hist.due k 0) C (S (S q)) ltac:(clear - C Cq q;lia)) as H1.
 pose proof (row_step (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (horizonX k) (S (finalCall C)) C
   (dP (lowD k 3)) ltac:(clear - C XF k;lia) C12 ltac:(clear - E2 k;lia)) as H2.
 pose proof (row_step (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0))
   (horizonY k) (thirdLength (horizonX k)) (horizonX k) (dP (lin3e437_six.secondD k))
   (limit_le _ _ _) (third_four _) ltac:(rewrite dp_third;(clear - E3 k;lia))) as H3.
 pose proof (row_step (profile k 0) (amount k 0) (fourthAge k) (thirdLength (horizonY k)) (horizonY k) (PL k 3)
   (limit_le _ _ _) (third_four _) ltac:(change (dP (profile k 0)) with (PL k 4);(clear - E4 k;lia))) as H4.
 rewrite dp_third in H3. change (dP (profile k 0)) with (PL k 4) in H4.
 pose proof (third_four (horizonX k)) as M3. pose proof (third_four (horizonY k)) as M4.
 assert (YM:horizonY k<=thirdLength (horizonX k)) by exact (limit_le _ _ (thirdLength (horizonX k))).
 assert (UM:fourthAge k<=thirdLength (horizonY k)) by exact (limit_le _ _ (thirdLength (horizonY k))).
 assert (TT:26*(PL k (4+z)+3)<=topAge k z*(PL k (4+z)+3)) by (apply Nat.mul_le_mono_r;exact TOP).
 unfold lin3i48_shape.rootRow,lin3i48_shape.rowsOf,lin3i48_shape.secondRow,lin3i48_shape.thirdRow,lin3i48_shape.fourthRow.
 cbv zeta. cbn [lin3f27_fold.rowsGrow]. fold C q.
 assert (HQ:S (S q)/2<=q+1).
 { pose proof (Nat.div_mod_eq (S (S q)) 2) as E. revert E. generalize (S (S q)/2),(S (S q) mod 2). intros. clear - C C12 Cq E M3 M4 TA TOP UM XF YM k q;lia. }
 assert (HC:C/2<=C) by (apply Nat.Div0.div_le_upper_bound;(clear - C;lia)).
 exact (close_arith _ _ _ _ _ _ _ _ _ _ _ _ _ C q (horizonX k) (horizonY k) (fourthAge k)
   (S (finalCall C)) (thirdLength (horizonX k)) (thirdLength (horizonY k))
   (dP (lowD k 3)) (dP (lin3e437_six.secondD k)) (PL k 3) (PL k 4) (PL k (4+z)) (dP (profile k (S z))) (4^(5+z)) (P0K k) z
   H1 H2 H3 H4 AT HQ HC E2 E3 E4 ET E1 C12 M3 ltac:(clear - C XF k;lia) M4 YM UM eq_refl TT L2 CH QH HF PZ).
Qed.
Local Notation bound_age := lin3e641_seed.bound_age.
Lemma boundary_mono ok m : lin3e653_find.boundary_at ok m<=lin3e653_find.boundary_at ok (S m).
Proof. cbn [lin3e653_find.boundary_at]. destruct (ok (lin3e653_find.boundary_at ok m));lia. Qed.
Lemma limit_mono d r m m' : m'<=m -> limitAt d r m'<=limitAt d r m.
Proof.
 intro H. induction H as [|m H IH];[apply le_n|].
 refine (Nat.le_trans _ _ _ IH _). unfold lin3e653_find.limitAt. apply boundary_mono.
Qed.
Lemma limit_floor d r m h :
 S h<=m -> (forall u,u<=h -> (lin3e570_row.rowPrice d r u<=dM d)%Z) -> S h<=limitAt d r m.
Proof.
 intros M Safe. rewrite <-(lin3i04_rows.pin_deadline d r (S h) h (le_n _) Safe) at 1.
 exact (limit_mono d r m (S h) M).
Qed.
Theorem fourth_floor k z : k=z+7 -> S (bound_age (S z))<=fourthAge k.
Proof.
 intro K. assert (K7:7<=k) by lia.
 pose proof (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K7)) as X. pose proof (lin3e653_start.computed_third k (PeanoNat.Nat.lt_le_incl _ _ K7)) as Y.
 destruct (lin3e641_early.third_room k z _ _ K X Y) as [_ M].
 unfold lin3e653_site.fourthAge. apply (limit_floor _ _ _ _ M). intros u U.
 exact (lin3e641_band.credit_high k 3 _ _ (S z) u ltac:(lia) (lin3e641_begin.fourth_credit k z K)
   (proj1 (lin3e648_wide.profiles k 0 (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(lia))) eq_refl U).
Qed.
Theorem age_floor k z j : k=z+7 -> j<=z -> S (bound_age (S z-j))<=topAge k j.
Proof.
 intros K J. induction j as [|i IH].
 - rewrite Nat.sub_0_r. exact (fourth_floor k z K).
 - specialize (IH ltac:(lia)). replace (S z-i) with (S (z-i)) in IH by lia.
   apply lin3e641_early.room_next in IH. rewrite <-(index_top k i) in IH.
   replace (S z-S i) with (z-i) by lia.
   change (topAge k (S i)) with (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i)).
   rewrite <-(lin3i04_rows.pin_credit k (S i) (z-i) (S (bound_age (z-i))) ltac:(lia) ltac:(lia) (le_n _)) at 1.
   exact (limit_mono _ _ _ _ IH).
Qed.
Theorem top_age k z : k=z+7 -> 49<=topAge k z.
Proof.
 intro K. pose proof (age_floor k z z K (le_n _)) as H.
 replace (S z-z) with 1 in H by lia. exact H.
Qed.
Theorem grow_all n z : level n=z+7 -> lin3v05_step.growCap n z.
Proof.
 intro K. apply (grow_top n z K). pose proof (top_age (level n) z K). lia.
Qed.
Theorem coarse_all n z : level n=z+7 -> lin3v05_front.coarseW n z.
Proof. intro K. exact (lin3v06_coarse.coarse_grow n z K (grow_all n z K)). Qed.
End lin3v06_grow.
