(* 22 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e107_to_e472_return e110_to_e766_turn
 e111_conv_to_int e112_to_e216_room e115_to_e211_gate e121_to_e202_path e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e137_to_e293_walk
 e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e206_to_e618_low e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows
 e326_to_e326_convert e331_to_e709_stage e33_to_e108_tow e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin
 e39_to_w48_pow e407_to_e490_ten e445_to_i49_final e450_end_to_trail e478_to_e478_gen e478_to_f03_fits e488_to_e607_rise e494_to_h10_route e495_to_e498_short
 e516_to_e581_gate e51_to_e107_sweep e54_to_e90_res e556_to_i44_tape e708_to_v21_tight e741_to_v07_marg e74_to_e96_ind e77_to_e98_inst e83_to_e105_model
 e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi f01_to_f03_head f10_to_f10_stage r_to_t_count v07_to_xw2_touch.
From L3 Require lin3f14_gap lin3xs8_ladcell lin3x75_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e771_walk.
Import lin3e41_tow lin3e318_three lin3e570_row lin3e664_solid lin3e766_roll lin3e716_turn lin3e103_asc lin3e20_zone lin3e672_lean lin3e716_rear
 lin3e716_iter lin3e664_prefix lin3e695_drop lin3e594_prefix.
Local Open Scope nat_scope.
Local Opaque rowIn.
(* After the first turn the next marker is supplied by the row.
   Only the starting date needs an initial intactness proof. *)
Lemma intact_at d r u m b : viable d r -> u<=b -> (u=b -> intact d r u m) ->
 intact d r b (savedCount d r u m (b-u)).
Proof.
 intros V J Initial. destruct (b-u) as [|t] eqn:U.
 - replace b with u by lia. apply Initial. lia.
 - cbn [savedCount]. replace b with (S (u+t)) by lia. exact (proj1 (proj2 (usable _ _ (u+t) V))).
Qed.
Lemma next_pass d r u m b B :
 viable d r -> rapid d -> linedUp d -> u<=b -> (u=b -> intact d r u m) ->
 (forall t,canKeep d r (u+t) (savedCount d r u m t)) ->
 walks (dP d) (rowIn d r b) [] (afterPasses d r u m b B) [] (afterPasses d r u m (S b) B).
Proof.
 intros V Rap Line J Initial Keep.
 assert (E:u+(b-u)=b) by lia.
 specialize (Keep (b-u)). rewrite E in Keep. destruct Keep as (M & Fit & F & Dig & Permit).
 unfold afterPasses. replace (S b-u) with (S (b-u)) by lia.
 cbn [savedCount rearAfter]. rewrite E.
 exact (turn_kept d r b _ _ V Rap Line Permit (intact_at _ _ _ _ _ V J Initial) M Fit F Dig).
Qed.
Import lin3r_rules lin3e666_tail lin3e674_clock.
Theorem run_kept A d r u m R z c B b :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) b A ->
 viable d r -> rapid d -> linedUp d ->
 (forall a,canKeep d r (u+a) (savedCount d r u m a)) ->
 A R u z c -> kept d r u m R z B -> u<=b ->
 exists dst,c -[tm]->* dst /\ A (afterPasses d r u m b B) b [] dst /\
 kept d r b (savedCount d r u m (b-u)) (afterPasses d r u m b B) [] (rearAfter d r u m (b-u) B).
Proof.
 intros Flex Walk V Rap L Next H [I Eq] E.
 destruct (walk_interval A _ _ u u b (fun j=>afterPasses d r u m j B) c Walk E
   (fun j J=>next_pass d r u m j B V Rap L (proj1 J) (fun _=>I) Next))
   as (dst & Run & End & _).
 - exists c. split;[constructor|]. split;[|lia]. unfold afterPasses. rewrite Nat.sub_diag. exact (Flex _ _ _ _ _ [] H Eq).
 - exists dst. exact (conj Run (conj End (conj (intact_at _ _ _ _ _ V E (fun _=>I)) eq_refl))).
Qed.
End lin3e771_walk.

Module lin3e771_retry.
(* A paid row can retain its original marker on the first turn. *)
Import lin3e41_tow lin3e227_upper lin3e570_row lin3e695_edge lin3e716_iter lin3e729_row.
Local Open Scope nat_scope.
Local Opaque rowPrice tollL.
Lemma paid_keep d r u :
 lin3e664_prefix.viable d r -> readyRow d r u ->
 (tollL (dP d)<=rowPrice d r u)%Z ->
 forall t,canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 intros V Rd Tl. pose proof (lands _ _ _ V Rd) as Long.
 destruct Rd as (_ & Rap & _ & Dig). pose proof (proj2 (first_iff d r u V Rap) Tl) as Fit.
 exact (keep_later d r u u (u/2) V Rap Long Dig (le_n _) (proj1 (lin3e664_prefix.usable d r u V))
   ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) Fit (forced_fit _ _ _ Rap Fit)).
Qed.
End lin3e771_retry.

Module lin3e695_law.
Definition rootFirst := lin3h68_root.rootFirstL false.
End lin3e695_law.

Module lin3e696_last.
(* Only the extra marker pays. Both initial masses have the same
   criterion, which itself forces the date to be odd. *)
Import lin3e41_tow lin3e573_order lin3e257_measured lin3e259_index lin3e669_align
 lin3e227_upper lin3e9_unit lin3h68_root lin3e664_prefix.
Local Open Scope nat_scope.
Local Notation seed b k := (@lin3h15_e504_hist.due b k 0).
Definition extraAt b k C :=
 let d:=lowD k 3 in ~rootFirstL b k C /\
 (tollL (dP d)<=valueAt d (seed b k) C (markerAt 2 C))%Z.
Lemma extra_half b k C : extraAt b k C -> C mod 2=1 /\ markerAt 2 C=S (C/2).
Proof.
 intros (N & Paid). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.div_mod_eq (C+1) 2).
 pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
 destruct (Nat.eq_dec (C mod 2) 0) as [E|E];[|unfold markerAt;lia].
 exfalso. apply N. left. replace (markerAt 2 C) with (C/2) in Paid by (unfold markerAt;lia). exact Paid.
Qed.
Lemma extra_bounds b k C :
 let d:=lowD k 3 in let r:=seed b k in
 viable d r -> extraAt b k C ->
 forall i,i<markerAt 2 C -> (dlo d<=valueAt d r C i<=AP (dP d))%Z.
Proof.
 intros d r V E i I. destruct (extra_half b k C E) as (Odd & J). rewrite J in I.
 pose proof (Nat.Div0.mul_div_le C 2).
 split;[exact (floor_value d r C i V ltac:(lia))|].
 refine (Z.le_trans _ _ _ (mark_order d r C i C (C/2) (proj1 V) (proj1 (proj2 (proj2 V)))
   ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) _).
 apply Z.nlt_ge. intro Past. apply (proj1 E). right. exact (conj Odd Past).
Qed.
End lin3e696_last.

Module lin3e786_fields.
(* Read the row without any assumption on the remaining tape B. *)
Import List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3e20_zone lin3e34_tr lin3e41_tow lin3e530_ledger lin3e594_prefix lin3e664_solid
 lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e514_deficit lin3e548_cut lin3e669_origin lin3e669_entry
 lin3e551_read lin3e720_land lin3e786_clock ListNotations.
Local Open Scope nat_scope.
Local Opaque slotsO.
Theorem landed_fields o n C c B :
 let k:=level n in let d:=lowD k 3 in let r:=@lin3h15_e504_hist.due o k 0 in let m:=markerAt 2 C in
 let rs:=saved d r C m in
 4<=k -> lin3h68_root.firstOverL o k C -> arrivedO o n C B c ->
 exists G a b,slotsO o k C=(m,G,a,b) /\
 @lin3h15_e505_step.fundsAt o k C (m,G,a,b) /\ intact d r C m /\
 lin3h05_origin.freeAtO o n B C [lvOf (dP d) (rs,G,a,b)] c.
Proof.
 intros k d r m. cbv zeta.
 intros K F (O & Funds & H). fold k in O,Funds,H.
 destruct (slotsO o k C) as [[[j G] a] b]. pose proof (proj2 O) as E. change (j=m) in E. subst j.
 assert (Age:2<=C).
 { apply Nat.nlt_ge. intro L. exact (proj2 F (lin3h68_root.origin_early o k C K ltac:(lia))). }
 exists G,a,b. split;[reflexivity|]. split;[exact Funds|]. split.
 - exact (proj2 (lin3e719_init.initial_marks o k C K Age (proj1 F))).
 - unfold d,r. rewrite origin_writes by lia. exact H.
Qed.
End lin3e786_fields.

Module lin3e716_seed.
Import lin3e41_tow lin3e573_order lin3e664_prefix lin3e663_drift lin3e257_measured lin3e259_index lin3e669_origin lin3e675_zero
 lin3e695_edge lin3e570_row lin3e227_upper lin3e318_three lin3e665_align lin3e669_align lin3e9_unit lin3h68_root lin3h70_root
 lin3e716_iter lin3e695_turn lin3e679_cfz.
Local Open Scope nat_scope.
Local Opaque rowPrice valueAt.
(* The count at the cutoff is fixed. On the next visit any count
   between the half-row marker and the row length works. *)
Theorem root_retain b k C u m :
 let d:=lowD k 3 in let r:=@lin3h15_e504_hist.due b k 0 in
 let j:=markerAt 2 C in
 4<=k -> firstOverL b k C ->
 ((rootFirstL b k C /\ u=C /\ m=j) \/ (u=S C /\ j<=m<=S C)) ->
 C<=u<=S C /\ forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros d r j K F Start. destruct (origin_ready b k K) as [V A]. fold d r in V. fold d in A.
 assert (Half:j=S C/2) by (unfold j,markerAt;rewrite Nat.add_1_r;reflexivity).
 pose proof (marker_bound C) as M. fold j in M.
 assert (Range:C<=u<=S C /\ u/2<=m<=u).
 { pose proof (Nat.Div0.div_le_mono C (S C) 2 ltac:(lia)). destruct Start as [(_ & -> & ->)|(-> & Size)];lia. }
 assert (Price:(tollL (dP d)<=rowPrice d r u)%Z \/
              (u/2<m /\ (AP (dP d)<rowPrice d r u)%Z)).
 { destruct Start as [([T|[Odd T]] & -> & ->)|(-> & _)].
   - left. exact T.
   - right. split;[|exact T]. pose proof (Nat.div_mod_eq C 2).
     pose proof (Nat.div_mod_eq (S C) 2). pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). lia.
   - left. change (tollL (dP d)<=valueAt d r (S C) (S C/2))%Z. rewrite <-Half.
     apply (lin3e766_growth.next_toll d r C j V (lin3e669_origin.turn_rate 0) A M).
     apply Z.nle_gt. intro N. exact (proj2 F (proj2 (limit_marker b k C K) N)). }
 assert (Initial:fitsRow d r u m /\ forced d r u).
 { destruct Price as [T|[More T]].
   - pose proof (proj2 (first_iff d r u V A) T) as X. split;[|exact (forced_fit d r u A X)].
     destruct X as [X|[X P]];[left;lia|right;split;[lia|exact P]].
   - destruct (reached_bar d r u (u/2) (le_n _) T) as [P U]. split;[left;lia|exact P]. }
 pose proof (root_marked b k C K F u ltac:(lia)) as R.
 split;[exact (proj1 Range)|]. exact (keep_later d r u u m V A
   (durable_marked d r u (proj1 V) (bottom_wide k K) R) R (le_n _) (proj1 (usable d r u V))
   (proj2 (proj2 Range)) (proj1 Initial) (proj2 Initial)).
Qed.
End lin3e716_seed.

Module lin3e787_after.
Import Individual62 lin3r_rules lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_cycle lin3e223_place
 lin3e223_token lin3e368_origin lin3e369_cycle lin3e36_res lin3e36_resK lin3e221_place lin3e222_child lin3e222_five lin3e222_pair lin3e448_cross
 lin3e220_choice lin3e787_stop lin3e93_sweep lin3e221_cross lin3e368_carry.
Local Open Scope nat_scope.
Definition afterFirst n irr k t W l r mode dst :=
 let ka:=level n in let N:=cntA (S n) irr in let i:=firstIndex irr k in
 let g:=cycleRear ka i t W in let rest:=olderGap ka g r in
 let funded:=(p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z in
 match mode with
 | CrossOne=>False
 | CrossTwo=>placed_slot n irr (S k) (S t) W l r dst
 | MergeTwo=>arrival_data ka (i+2) (S t) /\
   dst=before_merge ka (i+2) (S t) W (restAt ka irr N (S (S k)) l) r
 | CrossThree=>let m:=countM ka (i+2) (S (2+t)) in
    funded /\ sufficient ka m /\ slot n irr (S (S k)) (S t) (m+3) l rest dst
 | CrossFour=>funded /\ placed_slot n irr (S (S (S k))) (S (S t)) (produced ka i t) l rest dst
 | MergeFour=>funded /\ arrival_data ka (i+6) (S (S t)) /\
   dst=before_merge ka (i+6) (S (S t)) (produced ka i t)
     (restAt ka irr N (fourMore k) l) rest
 end.
Theorem run_after_first n irr k nn t W l r c mode :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 stopSpec ka i t mode -> enables ka i t -> (2*p4 (upperP ka)<=Z.of_nat W)%Z ->
 placed_slot n irr (S k) (S t) W l r c ->
 exists dst,c -[tm]->* dst /\ afterFirst n irr k t W l r mode dst.
Proof.
 intros ka N b i J F Y Test Enabled R H.
 assert (K:4<=ka) by (unfold ka,level;lia).
 assert (U:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 pose proof (fits_cycle ka irr k nn F Y) as Fit. fold i in Fit.
 destruct (split_cycle ka irr N k l J) as (L1 & L2 & L3). fold i in L1,L2,L3.
 pose proof H as Src. unfold placed_slot,slot in Src. rewrite slot_index in Src. destruct Src as (_ & E).
 fold ka i N in E. rewrite L1 in E.
 destruct mode.
 { contradiction (Test Enabled). }
 { exists c. exact (conj (evstep_refl _ _) H). }
 { destruct Test as (_ & Two & _).
   destruct (arrive_placed ka i (S t) W (restAt ka irr N (S (S k)) l) r K
     (late_cross ka _ _ (Fit (i+2) ltac:(lia)) Two)) as (Data & Run).
   rewrite E. eexists. split;[exact (progress_evstep _ _ _ Run)|exact (conj Data eq_refl)]. }
 all: destruct Test as (_ & B & More);
   destruct (through_slots ka i (S t) W (restAt ka irr N (S (S (S k))) l) r (upperP ka) K
     (late_merge ka _ _ (Fit (i+2) ltac:(lia)) B) U R) as ((_ & Bound) & M & Path & Next);
   rewrite E,L2.
 { eexists. split;[exact (progress_evstep _ _ _ Path)|]. split;[exact Bound|].
   split;[exact M|]. unfold slot. rewrite slot_index. fold ka N. rewrite L2.
   replace (firstIndex irr (S k)) with (i+2) by (unfold i,firstIndex;lia).
   split;[exact (proj2 (enable_down ka _ _ (1+S t) ltac:(lia) (proj1 B) ltac:(lia)))|].
   fold i. rewrite <-Nat.add_assoc, (Nat.add_comm _ (3+2)). reflexivity. }
 all: destruct More as (C & Last);
   destruct (Next (late_cross ka _ _ (Fit (i+4) ltac:(lia)) C)) as (_ & Run).
 - eexists. split;[exact (progress_evstep _ _ _ Run)|]. split;[exact Bound|].
   unfold placed_slot,slot. rewrite slot_index.
   replace (firstIndex irr (S (S k))) with (i+4) by (unfold i,firstIndex;lia).
   exact (conj (proj2 C) eq_refl).
 - pose proof (late_cross ka _ _ (Fit (i+6) ltac:(lia)) (proj1 Last)) as D.
   replace (i+6) with (i+4+2) in D by lia.
   destruct (arrive_placed ka (i+4) (S (S t)) (produced ka i t)
     (restAt ka irr N (fourMore k) l) (olderGap ka (cycleRear ka i t W) r) K D) as (Data & End).
   replace (i+4+2) with (i+6) in Data,End by lia. rewrite L3 in Run |- *.
   eexists. split;[exact (progress_evstep _ _ _ (progress_trans _ _ _ _ Run End))|].
   exact (conj Bound (conj Data eq_refl)).
Qed.
End lin3e787_after.

Module lin3e787_shift.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e9_ret lin3e20_asc lin3e20_zone lin3e223_place lin3e525_bridge lin3e526_path lin3e700_space lin3e223_cycle
 lin3e224_rear lin3e91_chain lin3e699_guard lin3e699_bound lin3e669_entry lin3e671_law lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque upperP lastTurn previousGaps.
Definition beforeShift n q rear c :=
 lin3i39_tail.beforeShiftO false n q
   (den (trailRuns (previousGaps (level n) q) rear) 0inf) c.
(* The last visit depends only on the row at that date. In particular it
   can be the first visit at or after the root date, as it is at level four. *)
Import lin3e257_measured lin3e504_hist lin3e669_origin lin3e666_tail lin3e695_base lin3e699_close lin3e716_iter lin3e716_rear
 lin3e716_seed lin3e716_turn.
Local Opaque rootDate.
Theorem visit_now n q m R z B c :
 let k:=level n in let d:=lowD k 3 in let r:=due k 0 in
 lin3e502_date.first_date k<=q -> canKeep d r q m -> onRoot n R q z c -> kept d r q m R z B ->
 exists dst,c -[tm]->+ dst /\ beforeShift n q (putRear d r q m B) dst.
Proof.
 intros k d r Lq (M & Fit & Force & Digit & Land) At I.
 assert (K:4<=k) by (unfold k,level;lia).
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 pose proof (turn_kept d r q m B V Rap L Land (proj1 I) M Fit Force Digit) as W.
 pose proof (free_flexible false n R q z c _ [] At (proj2 I)) as H.
 cbv zeta in W. unfold d,r in W. rewrite (bottom_cash k q K),lin3e525_plan.amount_at in W.
 exact (lin3i39_tail.shift_first false n _ q [] c _ [] Lq H W).
Qed.
(* Start from any saved row. The number of earlier visits is q-u. *)
Theorem visits_to_shift n u m B R z c :
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> u<=q -> (forall t,canKeep d r (u+t) (savedCount d r u m t)) ->
 onRoot n R u z c -> kept d r u m R z B ->
 exists dst,c -[tm]->+ dst /\ beforeShift n q (rearAfter d r u m (S (q-u)) B) dst.
Proof.
 intros k q d r K U Ready Start Old. set (t:=q-u).
 assert (D:u+t=q) by (unfold t;lia).
 destruct (bottom_ready k (lin3r_rules.le_4_6 _ K)) as [V Rap].
 destruct (lin3e771_walk.run_kept (onRoot n) d r u m R z c B q (free_flexible false n)
   (root_walker n K) V Rap (root_lined k (lin3r_rules.le_4_6 _ K)) Ready Start Old U)
   as (mid & Path & At & I).
 pose proof (Ready t) as Pay. rewrite D in Pay.
 destruct (visit_now n q _ _ _ _ mid (proj1 (room_to_cross n K)) Pay At I) as (dst & Run & End).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Path Run)|].
 cbn [rearAfter]. rewrite D. exact End.
Qed.
End lin3e787_shift.

Module lin3v20_arrive.
(* Both origins shift from date Q into the same first placement.
   The stop test determines how much further the tape advances. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e227_relay lin3h05_origin lin3e221_loop lin3e221_blocks lin3e137_cnt lin3e36_res lin3e36_resK lin3e93_sweep
 lin3e96_ind lin3e368_origin lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e787_stop lin3e787_after
 lin3e526_path lin3r_round lin3e13_turn lin3e20_asc lin3h07_shift.
Local Open Scope nat_scope.
Local Opaque upperP.
Definition afterShift o n Q Rr j d mode dst :=
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 gates ka b u /\ exists s x,carryData ka b u s x /\
 let w:=lowerGap ka j d (bigToken s x) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 afterFirst n o (pairsO o Q) d w (Lres (S n)) (den Rr 0inf) mode dst.
Theorem stop_arrival o n Q Rr mode c :
 let ka:=level n in let k:=pairsO o Q in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 let j:=nextEight b in let d:=twoExtra u in
 2*fourMore k<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d mode -> enables ka j d -> lin3i39_tail.beforeShiftO o n Q (den Rr 0inf) c ->
 exists dst,c -[tm]->+ dst /\ afterShift o n Q Rr j d mode dst /\ firstIndex o k=j.
Proof.
 intros ka k b u j d Count F Test En (A & s & x & Bs & a & R & C & G & Ge & Gap & ->).
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat (a-2)) _) in Gap.
 destruct (shift_placeO o n Q s x Bs (repeat Tp (S (N.to_nat (a-2)))) (den R 0inf) _
   Count F A En C G eq_refl Gap) as (Bound & mid & Move & Placed).
 pose proof (shift_pair o Q) as Ej. fold k in Ej. fold b j in Ej. rewrite <-Ej in Test,En.
 destruct (run_after_first n o k _ d _ _ _ mid mode Count F (le_n _) Test En Bound Placed) as (dst & Run & After).
 exists dst. split.
 - refine (progress_evstep_trans _ _ _ _ _ Run).
   unfold Walk,lin3w_wipe.CHr in *.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a-2))) [] (den R 0inf)) as V.
   rewrite app_nil_r in V. rewrite V in Move.
   replace (N.to_nat a) with (S (S (N.to_nat (a-2)))) by lia. exact Move.
 - split;[|exact Ej]. split;[exact A|]. exists s,x. exact (conj C (conj Bound After)).
Qed.
End lin3v20_arrive.

Module lin3e787_site.
Import lin3h05_origin lin3e227_relay.
Lemma ordinary_date q :
 nextEight (indexO false q+8)=20+8*(q+2) /\ twoExtra (S (S (countO false q)))=3+2*(q+2).
Proof. rewrite index_regular,count_regular. unfold nextEight,twoExtra. lia. Qed.
End lin3e787_site.

Module lin3f15_child.
Import lin3b2_rle lin3e20_zone lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3f01_enter lin3e77_real lin3e734_hold
 lin3e51_wakef lin3e93_sweep.
Local Open Scope nat_scope.
Lemma older_item k g Rr :
 den (olderRuns k g Rr) 0inf=Bword (PK k) (N.of_nat g) (den Rr 0inf).
Proof.
 rewrite older_runs. unfold olderGap,sizeM.
 replace (PEof (PK k)) with (S (2*PK k+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 unfold Bword. cbn. rewrite Nat2N.id. reflexivity.
Qed.
Definition rearPrice k cr :=
 bchk (2*PK k+3) (N.of_nat cr)=true /\
 (p4 (upperP k)<=Z.of_N (N.of_nat cr-bneed (2*PK k+3))<=64*p4 (upperP k))%Z.
End lin3f15_child.

Module lin3f16_price.
Import lin3e0_fastphi lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e42_fast lin3e223_place lin3e237_value lin3e105_skel
 lin3e123_chk lin3e724_tok lin3e724_save lin3e229_hit lin3e288_reserve lin3e227_upper lin3e221_blocks lin3e221_full lin3e223_cycle lin3e223_token
 lin3e224_rear lin3e224_balance lin3e92_inv lin3e92_crossz lin3e35_wok lin3e11_inv lin3e115_entry lin3f14_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma merged_rem k i t :
 (3<=k)%nat -> mergeOK k i t ->
 let x:=remT k i (2+t) in 0<=x /\ 4*x<=4^Z.of_nat (PK k) /\ x mod 4=1.
Proof.
 intros K ((V & C) & B) x.
 destruct (remT_range k K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia) C) as (A1 & _).
 unfold bandR in B. apply Z.leb_le in B. fold x in A1,B.
 fold x in A1,B. split;[lia|]. split;[lia|].
 exact (lin3e492_rem.rem_four k i (2+t) K ltac:(lia) ltac:(unfold expOK,valOKh in *;lia)).
Qed.
(* The last remainder gives the same price ceiling for an ordinary
   carry and for the full fourth merge. Only the floor uses its band. *)
Theorem child_price k i t s m :
 (3<=k)%nat -> mergeOK k i t -> mergeOK k (i+2) (S t) ->
 enables k (i+4) (S t) -> carryData k i t s m ->
 let y:=remT k (i+6) (2+S (S t)) in let z:=Z.of_N (bigToken s m)-2 in
 y<=6*4^Z.of_nat (PK k) ->
 z<=32*p4 (upperP k) /\ z mod 4=3 /\
 (4*y<=4^Z.of_nat (PK k) -> 4*p4 (upperP k)<=z).
Proof.
 intros K G M2 E3 C y z x1.
 pose proof (merge_exp _ _ _ G) as E.
 destruct (data_at k i t s m K E C) as (Eq & _).
 destruct (three_direct k i t K E) as (B1 & B2 & B3).
 destruct (merged_rem k _ _ K M2) as (b0 & b1 & b2).
 pose proof (enabled_rem k _ _ K E3) as c0.
 assert (Ey:expOK (i+6) (2+S (S t))) by (unfold expOK in *;lia).
 pose proof (lin3e492_rem.rem_four k (i+6) (2+S (S t)) K ltac:(lia) Ey) as x2.
 pose proof (rem_nonneg k (i+6) (2+S (S t)) K ltac:(lia) Ey) as x0.
 unfold y in *. change (2+S t)%nat with (S (2+t)) in *.
 change (2+S (S t))%nat with (S (S (2+t))) in *.
 rewrite B1 in b0,b1,b2. rewrite B2 in c0. rewrite B3 in x0,x1,x2 |- *.
 set (x:=remT k i (2+t)) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 destruct (contact_line (PK k) _ _ _ z R (scale_four k K)
   b0 b1 c0 (conj x0 x1) ltac:(lia)) as (U & D & L & _).
 - unfold z. replace (Z.of_N (bigToken s m)-2-4) with (Z.of_N (bigToken s m)-6) by lia.
   rewrite Eq. unfold outputPsi,outputMass,deltaIn,hitCost,tollL,pc3. ring.
 - exact (conj U (conj D L)).
Qed.
Theorem carried_token k i t s m :
 (3<=k)%nat -> gates k i t -> carryData k i t s m ->
 let z:=Z.of_N (bigToken s m)-2 in
 4*p4 (upperP k)<=z<=32*p4 (upperP k) /\ z mod 4=3.
Proof.
 intros K (A & B & C & D) G.
 destruct (merged_rem _ _ _ K D) as (_ & L & _).
 destruct (child_price _ _ _ _ _ K A B C G ltac:(lia)) as (U & R & F).
 exact (conj (conj (F L) U) R).
Qed.
Import lin3e723_word lin3e131_tgw lin3e51_wakef lin3e213_pair lin3e220_choice lin3f15_child lin3e93_sweep.
Theorem rear_price_at k i t j d s m :
 (3<=k)%nat -> gates k i t -> carryData k i t s m ->
 enables k j d -> enables k (j+2) (S d) ->
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s m)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof.
 intros K G C M1 M2 cr.
 destruct (carried_token k i t s m K G C) as ((T1 & T2) & T3).
 set (X:=bigToken s m) in *. set (z:=Z.of_N X-2) in *.
 destruct (enabled_rem _ _ _ K M1) as (a0 & a1).
 destruct (enabled_rem _ _ _ K M2) as (b0 & b1).
 set (a:=remT k j (2+d)) in *. set (b:=remT k (j+2) (2+S d)) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M. pose proof (proj1 R) as L.
 pose proof (A_big _ L) as A. pose proof (lin3e213_train.four_pos (upperP k)) as Y.
 assert (Hold:hold (PK k) (Z.to_N z) a=N.of_nat (lowerGap k j d X)).
 { unfold hold,gz,tollL,lowerGap. rewrite Z2N.id by lia.
   rewrite (KR_R _ L),(UK_R _ L). unfold z,a. lia. }
 assert (Saved:save (PK k) (Z.to_N z) a b=N.of_nat cr).
 { unfold save. rewrite Hold. unfold cr,cycleRear,residueM,lin3e220_branches.remain,signedM,
     lin3e220_merge.billM,lin3e212_merge.debit,sizeM,PEof.
   replace (2*PK k+4)%nat with (2*S (PK k)+2)%nat by lia.
   change (2+S d)%nat with (S (2+d)) in b. unfold b. lia. }
 destruct (word_charges (PK k)) as (_ & Pay & U & D). specialize (D M).
 destruct (save_costed (PK k) a b z (bneed (2*PK k+3)) R M a0 a1 ltac:(lia) ltac:(change (5*p4 (upperP k)<=4*z<=128*p4 (upperP k) /\ z mod 4=3);lia)
   ltac:(split;lia)) as (Pr & Digit).
 rewrite Saved in Pr,Digit. change (Pnx (PK k)) with (upperP k) in Pr.
 split;[split|exact Digit].
 - apply bchk_fz;[exact (child_length _ (proj1 (proj2 R)))|lia|lia].
 - lia.
Qed.
End lin3f16_price.

Module lin3v04_gain.
Import lin3e20_zone lin3e35_kap lin3e38_sz lin3e38_lvl lin3e42_fast lin3e223_place lin3e722_cap lin3e722_gap lin3e105_skel lin3e92_inv lin3f14_gap
 lin3e220_merge lin3e220_choice lin3e93_sweep lin3e221_blocks lin3e92_crossz.
Local Open Scope Z_scope.
Local Opaque p4.
Theorem gain_res k i t :
 (3<=k)%nat -> enables k i t ->
 let g:=N.of_nat (countM k i (2+t)+3) in
 rN g=3%nat /\ 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g<=64*p4 (upperP k).
Proof.
 intros K E g. destruct (lin3f14_gap.enabled_rem _ _ _ K E) as (Lo & Hi).
 pose proof (lin3e492_rem.rem_four k i (2+t) K ltac:(lia)
    ltac:(destruct E;unfold expOK,valOK in *;lia)) as Digit.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 destruct (lin3e722_place.gain_band _ _ R Lo) as (J & L & H & M).
 specialize (H ltac:(lia)). specialize (M (scale_four k K)).
 pose proof (paid_space (PK k) ltac:(pose proof (proj1 (proj1 R));lia)) as Sp.
 rewrite p4_eq in Sp. change (Pnx (PK k)) with (upperP k) in Sp.
 rewrite p4_eq. unfold g,countM,gainM.
 split;[|lia]. apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod.
 change (Z.of_N 4) with 4. change (Z.of_nat 3) with 3. lia.
Qed.
End lin3v04_gain.

Module lin3v21_three.
Import lin3e221_loop lin3r_rules lin3d28_dd lin3e36_res lin3e83_law lin3e35_kap lin3f01_tight lin3e705_end.
Local Open Scope nat_scope.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
Definition leanHead n h t : Prop :=
 let m:=S n in let k:=level n in let v:=turnsLeft m h-1 in
 t<firstCount k (tailOffset m) (tailSeed m) v+2 /\ firstTag k (tailOffset m) (tailSeed m) v<>None.
Lemma end_obj (gl:N) z : lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] gl] z=Dd *> [S0]^^(N.to_nat gl) *> z.
Proof. reflexivity. Qed.
End lin3v21_three.

Module lin3xt6_gap.
(* The room estimate depends on the two indices and the size of Yq.
   It applies to the last contact of level four as well as later routes. *)
Import lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e220_choice.
Local Open Scope Z_scope.
Section Gap.
Variables (k i t:nat).
Hypothesis K : (3<=k)%nat.
Hypothesis Vh : valOKh k i (2+t).
Hypothesis Cap : capK k<=tokJ k i (2+t).
Let g := N.of_nat (countM k i (2+t)+3).
Lemma gap_any : 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g.
Proof.
 exact (proj1 (proj2 (lin3v04_gain.gain_res k i t K (conj Vh Cap)))).
Qed.
Hypothesis T1 : (1<=t)%nat.
Hypothesis Low : 2^pK k<=1280*Yq k i (2+t).
Theorem room_any : lin3v09_head.exactRoom k i t g /\ p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k i t g).
Proof.
 pose proof (lin3x75_room.refused_token k i t K T1 (valOKh_exp k K _ _ Vh) Low) as C.
 rewrite lin3x75_room.cap_small in C. pose proof gap_any as G.
 unfold lin3v09_head.exactRoom,lin3v21_three.leanGap.
 pose proof (Z.mul_div_le (tokJ k (i+2) (t+2)-14) 3 ltac:(lia)) as D.
 pose proof (lin3e216_room.compare_p4 (P0K k) (PK k) ltac:(unfold PK;lia)) as U.
 assert (F4:4096<=p4 (PK k)).
 { pose proof (lin3e216_room.compare_p4 6 (PK k) ltac:(unfold PK;pose proof (proj1 (lin3e707_token.large_scale k K));lia)) as V. change (p4 6) with 4096 in V. exact V. }
 assert (Bg:11*p4 (PK k)+64+p4 (P0K k)<=Z.of_N g) by (clear - G F4 U;nia).
 pose proof (proj1 (proj2 (lin3e707_token.large_scale k K))) as F0. clear - C D Bg F4 U F0. split;[lia|]. rewrite Z2N.id by lia. lia.
Qed.
Theorem pay_any : (L6K k<=g)%N.
Proof.
 pose proof gap_any as Hg. destruct (lin3e707_token.last_gap k K) as (Br & _). destruct Br as (_ & Br).
 destruct (lin3e707_token.large_scale k K) as (_ & B1 & B2).
 clear - Hg B1 B2 Br. nia.
Qed.
End Gap.
Import lin3e787_stop lin3e308_test lin3e224_class lin3e221_blocks.
Local Open Scope nat_scope.
(* The enabled second token pays for its own closing gap. The
   refusal two columns later bounds the size of the lean head. *)
Lemma third_gap ka j d :
 let i:=j+2 in let t:=S d in let g:=N.of_nat (countM ka i (2+t)+3) in
 3<=ka -> largeExp ka j d -> stopSpec ka j d CrossThree ->
 expOK i (2+t) /\ (2^pK ka<=1280*Yq ka i (2+t))%Z /\
 (capK ka<=tokJ ka i (t+1))%Z /\ (L6K ka<=g)%N /\
 lin3v09_head.exactRoom ka i t g /\ (p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i t g))%Z.
Proof.
 intros i t g K Lg (_ & (En & _) & Bad).
 pose proof (four_valid _ _ _ Lg) as V.
 assert (V2:valOKh ka i (2+t)) by (apply V;unfold i,t;lia).
 pose proof (valOKh_exp ka K _ _ V2) as Ex.
 replace (j+4) with (i+2) in Bad by (unfold i;lia).
 pose proof (lin3f01_enter.cross_fail ka i t K ltac:(apply V;unfold i,t;lia) Ex Bad) as P.
 split;[exact Ex|]. split;[exact P|]. split;[exact (proj2 (enable_down _ _ _ (t+1) K En ltac:(unfold t;lia)))|].
 split;[exact (pay_any ka i t K V2 (proj2 En))|].
 exact (room_any ka i t K V2 (proj2 En) ltac:(unfold t;lia) P).
Qed.
End lin3xt6_gap.

Module lin3xm9_tail.
Import lin3r_rules lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv
 lin3e83_law lin3f01_enter lin3e221_blocks lin3e224_class lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* A refused merge has enough room at the head for any closing
   gap of at least L6K, on either origin. *)
Theorem finish_merge o n l h t g R c :
 let ka:=level n in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o -> 1<=t ->
 expOK i (2+t) -> (2^pK ka<=160*Yq ka i (2+t))%Z -> (L6K ka<=g)%N ->
 TrL ka a t g [] R (restAt ka o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l h a t g R dst.
Proof.
 intros ka a i A X N T Ex P.
 pose proof (lin3h96_stop.stop_fits o n h t A X N T Ex P) as Fits.
 pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)) as Pos.
 exact (lin3v09_head.cross_core o n l h a t g R c A T X N Ex ltac:(fold ka i;lia) (or_introl Fits)).
Qed.

Import lin3b2_rle lin3e220_choice lin3e221_full lin3e223_place lin3e450_end lin3e448_cross lin3e450_trail
 lin3e787_stop lin3e787_after lin3e93_sweep.
(* A full second merge leaves a frozen word in front of the old
   suffix. Only the proof of fullMerge depends on the price range. *)
Theorem full_second o n k j d w l R c :
 let ka:=level n in let h:=S (S k) in let a:=trailIndexO ka o h in
 let g:=N.of_nat (countM ka (j+2) (2+S d)+3) in
 firstIndex o k=j -> i0K ka+4<=firstIndex o k -> 2*k+8<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) -> largeExp ka j d ->
 enables ka (j+2) (S d) -> ~mergeOK ka (j+2) (S d) ->
 (3<=ka -> valOKh ka (j+2) (2+S d) -> arrival_data ka (j+2) (S d) -> fullMerge ka (j+2) (S d)) ->
 (2*p4 (upperP ka)<=Z.of_nat w)%Z -> afterFirst n o k d w l (den R 0inf) MergeTwo c ->
 exists Rt dst,c -[tm]->+ dst /\ (L6K ka<=g)%N /\
   den Rt 0inf=frozenM ka (j+2) (S d) w (den R 0inf) /\ tailAtO o n l h a (S d) g Rt dst.
Proof.
 intros ka h a g Ej I N F Lg En No Guard Bound After.
 cbv beta iota zeta delta [afterFirst] in After. rewrite Ej in After. destruct After as (Data & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Xh:firstIndex o h=j+4) by (unfold h,firstIndex in *;lia).
 destruct (slot_indexO ka o h ltac:(lia)) as (A4 & X & _ & Ei). fold a in A4,X,Ei.
 assert (Ea:a<=pairBase ka o k+10) by (unfold pairBase;lia).
 assert (E:j+2=i0K ka+(a-2)) by lia.
 pose proof (lin3e308_test.four_valid _ _ _ Lg (j+2) (S d) ltac:(lia)) as V.
 destruct (full_truncated ka (pairBase ka o k+10) a (j+2) (S d) w
   (restAt ka o (cntA (S n) o) h l) R K F (conj A4 Ea) E ltac:(lia)
   V En (Guard K V Data) Data Bound) as (Pay & _ & Rt & HR & Path & Start).
 pose proof (valOKh_exp ka K _ _ V) as Ex. pose proof (proj2 (lin3h96_stop.stop_price ka _ _ K V No)) as Price.
 rewrite E in Ex,Price.
 destruct (finish_merge o n l h (S d) g Rt _ A4 X ltac:(unfold h;lia) ltac:(lia) Ex Price Pay Start)
   as (dst & Run & End).
 exists Rt,dst. exact (conj (progress_evstep_trans _ _ _ _ Path Run) (conj Pay (conj (eq_sym HR) End))).
Qed.
Import lin3e223_cycle.
Theorem finish_three o n k j d w l R c :
 let ka:=level n in let h:=S (S k) in let a:=trailIndexO ka o h in
 let g:=N.of_nat (countM ka (j+2) (2+S d)+3) in
 firstIndex o k=j -> i0K ka+4<=firstIndex o k -> 2*k+8<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) -> largeExp ka j d -> stopSpec ka j d CrossThree ->
 afterFirst n o k d w l (den R 0inf) CrossThree c ->
 exists dst,c -[tm]->* dst /\ (L6K ka<=g)%N /\
   tailAtO o n l h a (S d) g (olderRuns ka (cycleRear ka j d w) R) dst.
Proof.
 intros ka h a g Ej I N F Lg Test After.
 cbv beta iota zeta delta [afterFirst] in After. rewrite Ej in After.
 destruct After as (_ & M & After). rewrite <-older_runs in After.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Xh:firstIndex o h=j+4) by (unfold h,firstIndex in *;lia).
 destruct (slot_indexO ka o h ltac:(lia)) as (A4 & X & _ & Ei). fold a in A4,X,Ei.
 assert (Ea:a<=pairBase ka o k+10) by (unfold pairBase;lia).
 assert (E:j+2=i0K ka+(a-2)) by lia.
 destruct Test as (_ & (Two & _) & Bad).
 assert (I1:i0K ka+4<=firstIndex o h) by lia.
 refine (lin3x75_tail.tail_slot o n _ j d h (S d) g _ l c I1 F Ea ltac:(lia)
   ltac:(unfold h;lia) Lg ltac:(lia) ltac:(rewrite Xh;exact Bad) _ _).
 - intro V. split;[exact (lin3e326_convert.ample_trail _ _ K M)|].
   exact (lin3h94_placed.slot_trailO o n h (S d) _ l _ c _ I1 F Ea ltac:(lia) V After).
 - intros Ex P _. right. fold ka a in P |- *. rewrite <-E in P |- *.
   pose proof (four_valid _ _ _ Lg (j+2) (S d) ltac:(lia)) as V.
   exact (proj1 (lin3xt6_gap.room_any ka (j+2) (S d) K V (proj2 Two) ltac:(lia) P)).
Qed.
End lin3xm9_tail.

Module lin3h96_series.
Import lin3e221_loop lin3e137_cnt lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Lemma count_smallO o n : cntA (S n) o<=P0K (level n).
Proof.
 pose proof (lin3e477_index.last_margin (S n) o) as J. cbv zeta in J. replace (S n+3) with (level n) in J by (unfold level;lia).
 unfold pK,lin3e134_tok.expZ,lin3e477_index.last_index in J. destruct (Nat.even (S n));lia.
Qed.
(* the sizes that every reading behind a walk of u turns uses *)
Import lin3e20_zone lin3e93_sweep lin3e216_room lin3e223_place lin3e707_token lin3e707_train.
Lemma scales k u : 3<=k -> 4<=u<=P0K k ->
 (211<=P0K k /\ (64<=p4 (P0K k)<=p4 (PK k))%Z) /\ PK k=2*P0K k+2 /\ upperP k=4*PK k+8 /\ u*(PK k+3)<=P0K k*(2*P0K k+5) /\
 4*(PK k+3)<=u*(PK k+3) /\ 211*P0K k<=P0K k*P0K k /\ P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k /\
 lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256.
Proof.
 intros K (U4 & Ub). pose proof (lin3e707_token.large_scale k K) as Big. assert (PKe:PK k=2*P0K k+2) by reflexivity.
 split;[exact Big|]. split;[exact PKe|]. split;[unfold upperP,Pnx;lia|].
 split;[rewrite PKe;pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub) as H;clear - H;lia|].
 split;[apply Nat.mul_le_mono_r;exact U4|]. split;[apply Nat.mul_le_mono_r;exact (proj1 Big)|]. split;[clear;lia|].
 unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. clear;lia.
Qed.
End lin3h96_series.

Module lin3e457_read.
Import lin3b2_rle lin3e9_inv lin3e20_zone lin3e26_step lin3e35_kap lin3e92_inv lin3e94_reg lin3e108_l1s lin3e452_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma read_full ka i t G R : 3<=ka -> expOK i (t+1) ->
 remaining_side ka i t G R=trailR (GsT ka i t G) (den R 0inf).
Proof.
 intros K E. unfold remaining_side,GsT,rzT.
 rewrite trailR_app,map_map. cbn [trailR]. f_equal. apply map_ext_in. intros j J. apply in_seq in J.
 cbv beta. unfold fB. pose proof (tok_div3 ka K i j ltac:(lia)
   ltac:(unfold expOK in *;lia)). unfold PK in *. lia.
Qed.
End lin3e457_read.

Module lin3i05_pinch.
Import lin3r_rules lin3e36_res lin3e137_cnt lin3e368_origin lin3e96_ind lin3e477_index lin3e705_end lin3e706_shape lin3e221_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma pair_index n h a :
 let m:=S n in let k:=level n in
 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false -> leftCount m=2 ->
 a+2*turnsLeft m h=nnL m-1 /\ 5<=nnL m /\ i0K k+(nnL m-3)+2=last_index m false.
Proof.
 intros m k A4 I N Two. destruct (lin3h94_tail.turns_specO false m h N) as (U1 & T).
 pose proof (stack_eqO false m) as Z. change (S m+2) with k in Z.
 change (1<=turnsLeft m h) in U1.
 change (cntA m false=2*h+2*turnsLeft m h+leftCount m) in T.
 unfold firstIndex,origin,last_index in *. lia.
Qed.
End lin3i05_pinch.

Module lin3xt6_core.
(* Route-free.  The register's pass over a trail whose head is a lean unit (lin3v21_tight.seriesT), that unit's death end, and the frozen word behind it, for the registers of all routes at once.
   x = the head digit of lin3x04_series.phaseX. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret
 lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3i03_meter lin3e331_unit lin3e105_skel.
Export lin3x04_series.
Import lin3e51_wakef lin3e213_train lin3e216_room lin3e223_place lin3e734_hold lin3e17_law lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
(* A lean unit and a head shortened by falls have the same tail.
   Each displaced marker adds one step here and removes one at the rear. *)
Definition headed k G n t u extra (path:list run -> list run) :=
 exists pre ts tail,lin3f11_walk.seriesL k n t u pre /\ head_train k (PK k+1+extra) ts /\
  (forall R,path R=runsL k pre (tail R)) /\
  (forall R,den (tail R) 0inf=lin3d25_train.trainR (map N.to_nat ts)
    (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Lemma lean_head k G n t u os : 3<=k -> seriesT k G n t u os ->
 headed k G n t u 0 (runsL k os).
Proof.
 intros K (p & tt & pre & -> & _ & P & T & L).
 exists pre,(fast_lean p (PK k-p-1) tt++dtsN p),(runsL k [OLean p (PK k-p-1) tt G []]).
 rewrite Nat.add_0_r. split;[exact L|]. split;[apply lean_train;assumption|].
 split;[apply runsL_snoc|]. pose proof (proj1 (large_scale k K)).
 intro R. cbn [runsL trailRuns]. unfold leanRuns.
 rewrite trailRuns_den,trRuns_den,endRuns_den,lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
Qed.
Theorem head_walk r k G n t u extra path x : x<=1 -> rOK r -> 3<=k -> headed k G n t u extra path ->
 forall f q s,(x=0 -> f=false) -> 64<=q -> q+u*(PK k+3)+n+extra<=lin3e707_train.ceiling k+t+1 -> phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phaseQ r (p4 (PK k)) x b w 2 d /\
  w+2+t=q+u*(PK k+3)+n+extra /\
  (forall R,den (path R) 0inf=obj (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Proof.
 intros X01 R0 K (pre & ts & tail & L & T & Path & Den) f q s Xf Q C F b.
 destruct (words_walk x r k _ _ _ _ X01 R0 K L f q s Q ltac:(unfold PK in *;lia) (start_phase _ _ _ _ _ _ Xf F)) as (d & w & obj & len & St & A & W & I & Eq). fold b in A.
 pose proof (phase_bounds x b w X01) as (Wq & _).
 destruct (head_read_r r k (if b then KE else K1) (if b then x else 1-x) (startQ x b w) d (PK k+1+extra) ts
   R0 K ltac:(destruct b;discriminate) ltac:(lia) ltac:(lia) T A) as (e & V & P).
 replace (startQ x b w+(PK k+1+extra)) with (startQ x b (w+PK k+1+extra)) in P by (unfold startQ;lia).
 exists e,(w+PK k+1+extra). do 2 eexists. split;[exact (StepM_trans _ _ _ _ _ _ _ St (trainM_ok _ _ _ V))|].
 split;[exact P|]. split;[clear - I;lia|]. intro R. rewrite Path,Eq,Den. reflexivity.
Qed.
Theorem lean_close r k x f w0 t u n gl os d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (upperP k))%Z -> lin3e105_skel.rN gl=3 ->
 phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists q obj len e,StepM d0 obj len e /\ q+t+x=w0+u*(PK k+3)+n+(if b then 2 else 1) /\
  66<=q /\ q+2*PK k+4<=lin3e707_train.ceiling k /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) (if b then KV else KE) x q 3 e /\
  (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X01 Xf R0 (R1 & Rc) K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) (Lr & Gl1) Gl2 D0 b.
 destruct (lin3h96_series.scales k u K (conj U4 Ub)) as ((Big & B1 & B2) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
 destruct (head_walk r k gl n _ u 0 _ x X01 R0 K (lean_head _ _ _ _ _ _ K Ser) f w0 d0 Xf W0l ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 fold b in Ph.
 destruct (phase_bounds x b w1 X01) as (Start & End).
 pose proof (small_cost (P0K k) (startQ x b w1) ltac:(lia) ltac:(change (startQ x b w1<=lin3e707_train.ceiling k);lia)).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 destruct (close_gap (r+1) (p4 (upperP k)) x b w1 d1 gl X01 R1 ltac:(lia) ltac:(lia) ltac:(lia)) as (d2 & E2 & Mf).
 { apply (lift_reserve r (p4 (PK k)));[exact (proj1 R0)|lia|lia|apply lin3xs6_rel.liftR_ok;lia|exact Ph]. }
 rewrite Gl2 in Mf.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (fullM_motion _ [] _ _ E2)) as Run.
 exists (endQ x b w1). do 2 eexists. exists d2. split;[exact Run|].
 split;[unfold endQ;destruct b;lia|]. split;[lia|]. split;[lia|]. split;[exact Mf|].
 intros R. cbv beta. rewrite lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
(* over the folded word of the older train, behind a frozen word or a gap *)
Theorem older_dead r k x (b:bool) q s g :
 let p:=2*PK k+3 in x<=1 -> lin3f10_guard.rOK r -> 3<=k -> 66<=q -> q+p+1<=lin3e707_train.ceiling k -> bchk p g=true -> (p4 (P0K k)<=Z.of_N (g-bneed p)<=64*p4 (upperP k))%Z ->
 (if b then lin3e714_reserve.margin r (p4 (upperP k)) KE x q 3 else lin3e714_reserve.margin r (p4 (upperP k)) KV x q 3) s ->
 exists a,BRead s (PK k) g a /\
  lin3e714_reserve.margin r (p4 (upperP k)) K1 (1-x) (q+p+(if b then 2+x else 1+x)) (lin3e105_skel.rN (g-bneed p)) a.
Proof.
 intros p X01 R0 K Q C Bc (Lo & Hi) D. destruct (large_scale k K) as (Big & B1 & B2). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Bq:forall x,x<=q+p+1 -> (lin3e111_marg.BQ x<=p4 (P0K k))%Z) by (intros y Hy;apply small_cost;unfold lin3e707_train.ceiling in C;lia).
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(lia)) as Cp. pose proof (compare_p4 p (upperP k) ltac:(lia)) as Cu.
 set (y:=if b then q+x else q+x-1).
 pose proof (Bq q ltac:(lia)) as V0. pose proof (Bq (y+p) ltac:(unfold y;destruct b;lia)) as V1.
 assert (Lm:y+p<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r in C |- *. rewrite UPe,PKe. unfold y. destruct b;nia. }
 replace (q+p+(if b then 2+x else 1+x)) with (y+p+2) by (unfold y;destruct b;lia).
 apply (lin3f14_frozen.frozen_E r (upperP k) (PK k) b x q 3 s g r (p4 (upperP k)));fold p y;
   [exact X01|exact R0|lia|lia|lia|exact Lm|lia|lia|exact Bc|left;auto|lia|destruct b;auto].
Qed.
(* The lean unit's dead end (the closing gap reduced to gl) and the frozen word: on whatever side the register arrives, it leaves in K1 with head digit
   1-x and the residue of the word. The exit size does not depend on x or on the side. *)
Theorem lean_word r k x f w0 t u n gl os cr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (upperP k))%Z -> lin3e105_skel.rN gl=3 ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepM d0 obj len e /\ q+t=w0+u*(PK k+3)+n+p+3 /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) K1 (1-x) q (lin3e105_skel.rN (cr-bneed p)) e /\
  (forall R Rr,den R 0inf=Bword (PK k) cr (den Rr 0inf) -> den (runsL k os R) 0inf=obj (den Rr 0inf)).
Proof.
 intros p X01 Xf R0 R1 K Ser U N T8 W0 G Gl2 Bc (Clo & Chi) D0.
 destruct (lean_close r k x f w0 t u n gl os d0 X01 Xf R0 R1 K Ser U N T8 W0 G Gl2 D0)
   as (q & obj & len & d & Step & Q & Q66 & C & M & Eq).
 set (b:=lastSide f u) in *.
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;lia)) as Up.
 destruct (older_dead (r+1) k x (negb b) q d cr X01 (proj1 R1) K Q66 ltac:(fold p;unfold p;lia) Bc
   ltac:(fold p;lia) ltac:(destruct b;exact M)) as (e & E & Mf).
 fold p in Mf. eexists. do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Step E)|]. split;[|split;[exact Mf|]].
 - destruct b;cbn [negb] in *;lia.
 - intros R Rr HR. cbv beta. rewrite <-HR,<-Eq. reflexivity.
Qed.
End lin3xt6_core.

Module lin3v21_fser.
Import lin3e36_res lin3e83_law.
Local Open Scope nat_scope.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
End lin3v21_fser.

Module lin3xw2_fold.
(* The two contacts on the first blank. KE starts at residue zero.
   K1 can wake at either even residue. *)
Import Individual62 lin3t_round lin3e88_dec lin3e90_dig lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3c3_marker lin3d25_train
 lin3e0_fastphi lin3e17_val lin3e51_wake lin3e107_cfold lin3e93_sweep lin3v07_zero lin3w58_desc lin3f79_pot lin3xt6_core lin3xs8_lad lin3xs8_ladcell
 lin3xw2_touch lin3xw2_tail lin3e107_frzv lin3e126_foldz.
Local Open Scope nat_scope.
(* i counts the markers between the first contact and refreezing.
   For i=0 the first blank was already the gap X. *)
Definition rung_marks w i (X:N) : list N :=
  match i with O => [] | S j => hsL w j ++ [X] end.

Lemma rung_behind w P e i g Y r :
  Z.to_nat (gapYn w P (N.to_nat e)) = N.to_nat Y ->
  lnxt w P (N.to_nat e) (N.to_nat g) i r =
  tailO (rung_marks w i (3*e+20)) w Y P g r.
Proof.
  intro E. destruct i as [|j]; cbn [lnxt rung_marks]; unfold tailO.
  - unfold lend. cbn [List.map trainR]. rewrite E. reflexivity.
  - rewrite lbeh_train, List.map_app, lin3d31_child.trainR_app.
    cbn [List.map trainR]. unfold tbeh. rewrite E.
    replace (N.to_nat (3*e+20)) with (3*N.to_nat e+20) by lia. reflexivity.
Qed.
Lemma trainR_L6 hs : forall r, trainR (List.map N.to_nat hs) r = List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) hs *> r.
Proof. induction hs as [|h t IH]; intro r; [reflexivity|]. cbn [List.map trainR List.flat_map]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Lemma flat6_len hs : length (List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) hs) = tlenN hs.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [List.flat_map tlenN]. rewrite !length_app, lpow_length, IH. change (length mk6) with 6. cbn [length]. lia. Qed.
Lemma tailO_list ms w Y P g : exists M, (forall r, tailO ms w Y P g r = M *> r) /\ length M = tailC ms w Y P g.
Proof.
  exists (List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) ms ++ fzBL w (N.to_nat Y) ++ fbL P (N.to_nat g)). split.
  - intro r. unfold tailO. rewrite trainR_L6, fbehind_L, fzB_L, !Str_app_assoc. reflexivity.
  - unfold tailC. rewrite !length_app, flat6_len. lia.
Qed.
End lin3xw2_fold.
