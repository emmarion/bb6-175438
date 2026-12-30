(* 29 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e107_to_e472_return e110_to_e766_turn e111_conv_to_int
 e112_to_e216_room e121_to_e202_path e126_to_e402_gate e131_to_f79_base e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e252_to_e620_drop e270_to_e615_leaf e27_to_e38_up
 e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge
 e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e407_to_e490_ten e478_to_e478_gen e494_to_h10_route e495_to_e498_short e516_to_e581_gate
 e540_to_e559_prefix e595_to_e595_mass e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi h17_to_x17_mark.
From L3 Require lin3e679_early lin3e705_end lin3h94_tail lin3w11_mass.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e573_scan.
Import lin3e41_tow lin3e34_tr lin3e530_ledger lin3e570_row lin3e15_ucls lin3e503_direct lin3e573_order.
Lemma row_markers d r u :
 LvD d ->
 newL (dP d) (rowIn d r u) (rowList d r u)=
  map (valueAt d r u) (seq 0 (S (u/2))).
Proof.
 intro D. unfold rowIn,rowList. rewrite rewrite_ledger by
   (exact (proj1 (proj2 D)) || (pose proof (Nat.Div0.mul_div_le u 2);lia)).
 unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.
End lin3e573_scan.

Module lin3e587_inside.
Import lin3e41_tow lin3e530_ledger lin3e573_order lin3e570_row lin3e573_scan lin3e42_fast lin3e567_order lin3e525_pass lin3e587_edge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma mark_in_range d r m u j :
 LvD d -> (0<=capital d r)%Z -> inRange d r m -> u<=m -> j<=u/2 ->
 (dlo d<=valueAt d r u j<=dM d)%Z.
Proof.
 intros D B [L U] H J. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (mark_order d r 0 0 u j D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ L V).
 - pose proof (Nat.Div0.mul_div_le m 2).
   refine (Z.le_trans _ _ _ (mark_order d r u j m (m/2) D B ltac:(lia) ltac:(lia) H _) U).
   transitivity (u/2);[exact J|apply Nat.div_le_mono;lia].
Qed.
(* For a row with nonnegative capital, one price controls the
   entire ledger. Current markers and all retained markers lie
   between the initial amount and that price. *)
Lemma fund_inside d r m u :
 LvD d -> RegA (dP d) -> (0<=capital d r)%Z -> inRange d r m ->
 u<=m ->
 (forall j,j<=u/2 -> let v:=valueAt d r u j in
   (dlo d<=v<=dM d)%Z ->
   lin3e15_ucls.LandG (dcl d) (dP d) (Z.to_N v) /\ lin3e503_direct.merge_test (dP d) (dD0 d) v) ->
 rowFund d r u.
Proof.
 intros D R B F H A.
 assert (T:forall j,j<=u/2 -> (dlo d<=valueAt d r u j<=dM d)%Z).
 { intros j J. exact (mark_in_range d r m u j D B F H J). }
 split.
 - split;[exact D|]. split;[pose proof (proj1 (proj1 R));lia|].
   unfold tested. rewrite (row_markers _ _ _ D).
   unfold rowList,ledger,tagged. rewrite !Forall_map,!Forall_forall.
   split;intros j J;apply in_seq in J.
   + apply (mark_in_range d r m (u-1) j D B F ltac:(lia)).
     pose proof (Nat.div_mod (u-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-1) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le u 2). lia.
   + pose proof (T j ltac:(lia)) as X. exact (conj X (proj1 (A j ltac:(lia) X))).
 - rewrite (proj1 (price_position d r u (proj1 (proj2 D)))).
   exact (proj2 (A _ (le_n _) (T _ (le_n _)))).
Qed.
End lin3e587_inside.

Module lin3e644_floor.
Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e302_positive lin3e39_inst lin3e39_sz lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e42_fast lin3e20_zone
 lin3e305_room lin3e311_kappa lin3e550_scale lin3e15_ucls lin3e586_gain.
Local Open Scope Z_scope.
Local Opaque factor lamNext lamT kapT row_scale.
(* Applying the common input estimate at the minimum price shows
   that a single unit of incoming mass already suffices. *)
Lemma level_floor k i n V c r :
 (4<=k)%nat -> 0<V -> 0<=n -> ub c=3%N ->
 vL (lamT (S i)) (kapT k (S i)) r=
   factor (PL k (S i)) (lamT i)*(muL (lamT i)*(lamT i^n*V)) ->
 Z.of_N (RloG c (PL k (S (S i))))<=r.
Proof.
 intros K B N C E. pose proof (lamT_ge i) as L. pose proof (lamNext_ge _ L) as A.
 apply (proj2 (price_order _ (kapT k (S i)) _ _ (lamT_ge (S i)))).
 rewrite E,(PL_S k (S i)). unfold RloG. rewrite C.
 eapply Z.le_trans;[eapply small_input;[lia|exact (lin3i23_rows.all_constant _ _ K)|lia]|].
 rewrite lamT_S. eapply Z.le_trans with (factor (PL k (S i)) (lamT i)).
 - eapply Z.le_trans;[|exact (proj1 (opening_band _ _ L))].
   set (x:=4^Z.of_nat (PL k (S i))).
   assert (X:1<=x) by (unfold x;apply (Z.pow_le_mono_r 4 0);lia).
   assert (M:1<=muL (lamT i)^3) by (apply (Z.pow_le_mono_r _ 0);unfold muL;lia).
   rewrite Z.mul_comm,!Z.mul_assoc. apply Z.mul_le_mono_nonneg;[lia| |lia|nia].
   replace (90*x) with (90*x^1*1) by ring.
   apply Z.mul_le_mono_nonneg;[lia| |lia|nia].
   apply Z.mul_le_mono_nonneg;try lia. apply Z.pow_le_mono_r;lia.
 - apply Z.le_mul_diag_r;[pose proof (factor_pos (PL k (S i)) _ L);lia|].
   assert (0<lamT i^n) by (apply Z.pow_pos_nonneg;lia).
   assert (0<muL (lamT i)) by (unfold muL;lia). nia.
Qed.
End lin3e644_floor.

Module lin3e641_rate.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e304_many lin3e305_room lin3e566_weight lin3e555_order lin3e598_upper lin3e641_seed
 lin3e641_cost.
Local Open Scope Z_scope.
Local Opaque lamT childWeight.
(* Row j has k-4-j rows above it. Its starting mass is enough to
   price all the visits before the tenth one at the top. *)
Import lin3w11_mass.
Lemma budget k j : (4<=k)%nat -> (j+4<=k)%nat ->
 covers k (S j) (massR k j) (bound_age (k-4-j)).
Proof.
 intro K. induction j as [|j IH];intro J.
 - rewrite Nat.sub_0_r. exact (covers_all k K).
 - split;[exact (massR_pos k (S j) K)|].
   destruct (IH ltac:(lia)) as [B H].
   set (a:=(k-4-S j)%nat). replace (k-4-j)%nat with (S a) in H by (unfold a;lia).
   set (u:=Z.of_nat (bound_age a)).
   apply (price_transfer k (S j) (massR k j) u ltac:(lia) ltac:(lia)).
   replace (4*u+12) with (Z.of_nat (bound_age (S a))) by (unfold u;cbn [bound_age];lia).
   exact H.
Qed.
Theorem covered_price k i V h j :
 (3<=k)%nat -> covers k i V h -> (j<=h)%nat ->
 gainAt (lamT i) j (j/2)*V<threshold k i.
Proof.
 intros K [B H] J. pose proof (lamT_ge i) as L.
 assert (Q:0<16) by lia. apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 eapply Z.le_lt_trans;[|exact (threshold_room k i K)].
 rewrite Z.mul_assoc. eapply Z.le_trans;[|exact H].
 apply Z.mul_le_mono_nonneg_r;[lia|].
 apply Z.mul_le_mono_nonneg_l;[lia|].
 refine (Z.le_trans _ _ _ (gain_order _ j (j/2) h h L J ltac:(apply Nat.div_le_upper_bound;lia)) _).
 unfold gainAt. rewrite Nat.sub_diag, Nat2Z.inj_0, Z.pow_0_r, Z.mul_1_r.
 apply Z.pow_le_mono_l. unfold muL;lia.
Qed.
End lin3e641_rate.

Module lin3e653_start.
(* Search only through the caller's deadline. For row two this is
   the successor of the last complete root call. *)
Import lin3e39_inst lin3e555_order lin3e565_tail lin3e653_find lin3e304_many.
Local Open Scope nat_scope.
(* Both stacks use ordinary units of mass. A line row has 1/16336
   of the ordinary mass, so it compares against 16336 ceilings. *)
Definition worth k j u t := (gainAt (lamT (S j)) u t*lin3w11_mass.massR k j)%Z.
Definition affordable k c j u := (worth k j u (u/2) <? c*threshold k (S j))%Z.
Fixpoint dueAt k c m j :=
 match j with
 | 0=>S m
 | S i=>thirdLength (boundary_at (affordable k c i) (dueAt k c m i))
 end.
Definition stopAt k c m j := boundary_at (affordable k c j) (dueAt k c m j).
Lemma stop_spec k c m j :
 let u:=stopAt k c m j in let d:=dueAt k c m j in
 u<=d /\ (u<d -> (c*threshold k (S j)<=worth k j u (u/2))%Z) /\
 forall t,t<u -> (worth k j t (t/2)<c*threshold k (S j))%Z.
Proof.
 intros u d. destruct (boundary_spec (affordable k c j) d) as (B & Stop & Paid).
 split;[exact B|]. split.
 - intro L. destruct Stop as [E|H];[exact (False_rect _ (Nat.lt_neq _ _ L E))|apply Z.ltb_ge;exact H].
 - intros t T. apply Z.ltb_lt,Paid,T.
Qed.
End lin3e653_start.

Module lin3e669_origin.
Import lin3e549_bounds lin3e570_row lin3e38_lvl lin3e573_order lin3e653_start lin3e664_prefix lin3e548_cut lin3e668_law lin3e323_land lin3e504_hist
 lin3e504_class lin3e504_band lin3e505_pay lin3e502_date lin3e257_measured lin3e318_ratio lin3e318_three lin3e305_room lin3e530_ledger
 lin3e594_prefix lin3e504_update.
Local Open Scope nat_scope.
Local Opaque first_date.
(* Every row, including the root, has the same rate estimate. *)
Lemma turn_rate i : (50<=lin3e39_inst.lamT i)%Z.
Proof. pose proof (lin3w11_mass.lam_big i) as G. change (2^20)%Z with 1048576%Z in G. lia. Qed.
Lemma level_rapid k i d :
 3<=k -> lin3e41_tow.dlam d=lin3e39_inst.lamT i -> lin3e41_tow.dkap d=lin3e39_inst.kapT k i ->
 lin3e41_tow.dP d=PL k (S i) -> lin3e41_tow.dM d=lin3e586_gain.ceiling (PL k (S i)) ->
 rapid d.
Proof.
 intros K L A P M. unfold rapid. rewrite L,A,P,M. split;[pose proof (turn_rate i);lia|].
 exact (conj (kap_all k i K) (toll_ratio _ (regPL k _ K))).
Qed.
(* The two origins differ only in the initial payment. *)
Section Origin.
Variable b : lin3h15_base.Line.
Local Notation cash := (@lin3h15_e504_hist.due b).
Local Notation label := (@lin3h15_e504_update.mark b).
Lemma origin_cash k u :
 4<=k -> rowIn (lowD k 3) (cash k 0) u=cash k u.
Proof.
 exact (@lin3h15_e504_hist.starting_at b k u).
Qed.
Lemma origin_price k u j :
 4<=k -> valueAt (lowD k 3) (cash k 0) u j=label k (S u) j.
Proof.
 intro K. symmetry. exact (f_equal (fun f=>f j) (@lin3h15_e504_hist.written_price b k u K)).
Qed.
Lemma origin_writes k u m :
 4<=k -> 0<u -> saved (lowD k 3) (cash k 0) u m= @lin3h15_e504_class.writes b k u m.
Proof.
 intros K U. exact (@lin3h15_e504_update.root_ledger b k u m K ltac:(lia)).
Qed.
Lemma origin_ready k :
 4<=k -> viable (lowD k 3) (cash k 0) /\ rapid (lowD k 3).
Proof.
 intro K. destruct (@lin3h15_e504_band.due_band b k 0 ltac:(lia) ltac:(lia)) as [Lo [_ B]].
 pose proof (regPL k 1 ltac:(lia)) as Reg. split.
 - exact (conj (proj1 (bottom_ledger k 3 ltac:(lia))) (conj Reg (conj B Lo))).
 - apply (level_rapid k 0);[lia|reflexivity..].
Qed.
End Origin.
Notation bottom_cash := (origin_cash false).
Notation bottom_price := (origin_price false).
Notation bottom_ready := (origin_ready false).
Lemma bottom_age k C :
 4<=k -> lin3e548_cut.firstOver k C -> 2*first_date k+2<=C.
Proof.
 intros K F. destruct (final_bounds k C K F) as [J L].
 pose proof (lin3e641_seed.age_floor (k-4)).
 pose proof (proj2 (correct_date k k) ltac:(lia)).
 unfold callDate in L. lia.
Qed.
End lin3e669_origin.

Module lin3e699_bound.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e547_amount lin3e548_count lin3e653_find lin3e699_guard
 lin3e671_law lin3e669_origin lin3e502_date.
Local Open Scope Z_scope.
Local Opaque Yq pK P0K rootDate lastTurn.
Import lin3e547_rate.
Local Transparent pK.
(* The opening charge contributes 129 to 134 bits beyond 2k at
   every level. Thereafter each turn adds the same plain factor. *)
Lemma turn_bits k q :
 if turnsOK k q then
   2000*(2*Z.of_nat k+129)+71983*Z.of_nat (q+2)<2000*pK k
 else
   2000*pK k<=2000*(2*Z.of_nat k+134)+71984*Z.of_nat (q+2).
Proof.
 assert (M:2^35<=160*1021*256*1021<=2^36) by lia.
 assert (S:0<=2*Z.of_nat k+129<=2*Z.of_nat k+134) by lia.
 assert (B:2^(2*Z.of_nat k+129)<=160*1021*256*1021*Yq k 20 5<=2^(2*Z.of_nat k+134)).
 { replace (2*Z.of_nat k+129) with (35+(2*Z.of_nat k+94)) by lia.
   replace (2*Z.of_nat k+134) with (36+(2*Z.of_nat k+98)) by lia.
   rewrite (Z.pow_add_r 2 35),(Z.pow_add_r 2 36) by lia.
   destruct (firstY k) as [L U].
   split;apply Z.mul_le_mono_nonneg;try lia;apply Z.pow_nonneg;lia. }
 unfold turnsOK,charge. rewrite Z.mul_assoc.
 exact (band_cut _ _ _ (pK k)
   (band_mul _ _ _ _ _ _ (band_of _ _ _ S B)
     (band_pow _ _ _ (Z.of_nat (q+2)) plain ltac:(lia))) ltac:(unfold pK;lia)).
Qed.
Lemma charge_late k q :
 turnsOK k q=true -> (35*(q+2)+2*k+129<P0K k)%nat.
Proof. intro H. pose proof (turn_bits k q) as L. rewrite H in L. unfold pK in L. lia. Qed.
Local Transparent lastTurn.
Lemma turn_cut k : turnsOK k (lastTurn k)=false /\
 forall q,(q<lastTurn k)%nat -> turnsOK k q=true.
Proof.
 destruct (boundary_spec (turnsOK k) (P0K k)) as (L & E & B).
 fold (lastTurn k) in *. split;[|exact B].
 destruct E as [E|E];[|exact E]. destruct (turnsOK k (lastTurn k)) eqn:A;[|reflexivity].
 pose proof (charge_late k _ A). lia.
Qed.
Local Opaque lastTurn.
Theorem root_margin10 k : (6<=k)%nat -> (rootDate k+10<=lastTurn k)%nat.
Proof.
 intro K. pose proof (root_date k ltac:(lia)) as F.
 pose proof (bottom_age k _ ltac:(lia) F).
 pose proof (ceiling_bound k (rootDate k-1) K (proj1 F (rootDate k-1)%nat ltac:(lia))) as C.
 pose proof (turn_bits k (lastTurn k)) as D. rewrite (proj1 (turn_cut k)) in D.
 lia.
Qed.
Corollary root_before_stop k : (6<=k)%nat -> (rootDate k<lastTurn k)%nat.
Proof. intro K. pose proof (root_margin10 k K). lia. Qed.
Theorem turn_spec k :
 (6<=k)%nat -> (first_date k+10<=lastTurn k)%nat /\
 turnsOK k (lastTurn k)=false /\ forall q,(q<lastTurn k)%nat -> turnsOK k q=true.
Proof.
 intro K. split;[|exact (turn_cut k)].
 pose proof (root_margin10 k K).
 pose proof (bottom_age k _ ltac:(lia) (root_date k ltac:(lia))). lia.
Qed.
End lin3e699_bound.

Module lin3e699_pin.
Import lin3e27_geo lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay lin3e547_amount lin3e699_guard lin3e699_bound
 lin3e308_factor lin3e134_tok lin3e221_full lin3e221_blocks lin3e92_inv.
Local Open Scope Z_scope.
Local Opaque Yq pK lastTurn.
Definition measured k q := Yq k 20 5*lam2^Z.of_nat (q+2).
Lemma charge_rise k i j :
 (i<j)%nat -> lam2*charge k i<=charge k j.
Proof.
 intro L. unfold charge.
 replace (lam2*(160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (i+2)))) with
  (160*1021*256*1021*(Yq k 20 5*(lam2*lam2^Z.of_nat (i+2)))) by ring.
 apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l.
 - refine (Z.le_trans _ _ _ _ (proj1 (firstY k))). apply Z.pow_nonneg;lia.
 - rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;[unfold lam2;lia|lia].
Qed.
(* Each charge grows by at least lam2. The range of a single
   charge therefore identifies its first unaffordable turn. *)
Lemma priced_turn (price:nat->Z) A t q :
 (forall i j,(i<j)%nat -> lam2*price i<=price j) ->
 ((price t<?A)=false /\ forall i,(i<t)%nat -> (price i<?A)=true) ->
 A<=price q<lam2*A -> t=q.
Proof.
 intros Rise [Stop Earlier] H. apply Z.ltb_ge in Stop.
 destruct (Nat.lt_trichotomy t q) as [D|[D|D]];[|exact D|].
 - specialize (Rise _ _ D). unfold lam2 in *. lia.
 - specialize (Earlier q D). apply Z.ltb_lt in Earlier. lia.
Qed.
Definition fourthFailure k i t :=
 mergeOK k i t /\ mergeOK k (i+2) (S t) /\ enables k (i+4) (S t) /\
 enables k (i+6) (S (S t)) /\ ~mergeOK k (i+6) (S (S t)).
End lin3e699_pin.

Module lin3e700_space.
Import lin3e35_kap lin3e36_resK lin3e83_law lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e368_origin lin3e502_date lin3e548_count lin3e699_guard
 lin3e36_res lin3e699_bound lin3h05_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastTurn.
Lemma last_limit k : 4<=k -> 35*(lastTurn k+1)+2*k+129<P0K k.
Proof.
 intro K. destruct (Nat.eq_dec (lastTurn k) 0) as [E|N].
 - pose proof (lin3e641_seed.budget_size k K). unfold pK in *. lia.
 - pose proof (charge_late k _ (proj2 (turn_cut k) (lastTurn k-1) ltac:(lia))). lia.
Qed.
(* Both starts have at least 24 entries left after the pairs of the turn,
   including the four pairs that may still be crossed. *)
Lemma turn_limits o n q :
 let k:=level n in 35*q+2*k+129<P0K k ->
 2*pairsO o q+24<=cntA (S n) o /\ fitsK k (pairBase k o (pairsO o q)+10).
Proof.
 intros k H. pose proof (stack_size n) as C. fold k in C.
 pose proof (lin3e641_seed.budget_size k ltac:(unfold k,level;lia)) as D.
 pose proof (lin3e641_seed.age_floor (k-4)). unfold pK in *.
 unfold cntA,pairsO in *. split.
 - destruct o;cbn [origin];destruct (Nat.even (S n));lia.
 - unfold fitsK,PbK,pairBase,firstIndex,i0K.
   pose proof (Nat.Div0.mul_div_le k 2). destruct o;cbn [origin];split;lia.
Qed.
Lemma space_turnsO o m t h : 2*t+24<=cntA m o ->
 h<=t+4 -> 4<=lin3h94_tail.turnsLeftO o m h.
Proof.
 intros N H. unfold lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even _);lia.
Qed.
Definition partialSpace n q :=
 let k:=level n in
 first_date k<=q /\ 2*(18+4*q)+24<=cntA (S n) false /\
 fitsK k (pairBase k false (18+4*q)+10).
(* Passing the preceding turn buys both the current turn and
   at least four more pairs beyond any of its exits. *)
Lemma turn_space n q :
 let k:=level n in
 first_date k<=q -> 35*(q+1)+2*k+129<P0K k -> partialSpace n q.
Proof.
 intros k L H. split;[exact L|]. apply (turn_limits false n q). fold k. lia.
Qed.
Theorem space_turns n q h : partialSpace n q ->
 h<=18+4*q+4 -> 4<=lin3e705_end.turnsLeft (S n) h.
Proof. intros (_ & N & _). exact (space_turnsO false (S n) _ h N). Qed.
Theorem room_to_cross n :
 let k:=level n in 6<=k -> partialSpace n (lastTurn k).
Proof.
 intros k K. apply turn_space.
 - pose proof (proj1 (turn_spec k K)). fold k. lia.
 - exact (last_limit k ltac:(lia)).
Qed.
End lin3e700_space.

Module lin3e704_size.
Import Individual62 lin3e20_zone lin3e223_place lin3e35_kap lin3e216_room lin3e37_lean lin3e0_fastphi lin3e93_sweep.
Local Open Scope nat_scope.
Lemma big_gap k X :
 (3*p4 (upperP k)<=Z.of_N X)%Z -> (L6K k<=X-2)%N.
Proof.
 intro H. rewrite LpF_eq.
 pose proof (lin3e17_law.LpN_Z (PK k)) as L.
 rewrite <-p4_eq in L.
 pose proof (compare_p4 (S (PK k)) (upperP k) ltac:(unfold upperP,Pnx;lia)).
 lia.
Qed.
End lin3e704_size.

Module lin3e705_gate.
Import lin3e368_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tailWait q := S (S (3+2*(q+2))).
Definition tailPairs q := 18+4*S q.
End lin3e705_gate.

Module lin3e712_rest.
Import Individual62 lin3r_rules lin3e257_measured lin3e504_hist lin3e659_bound lin3e594_prefix.
Local Open Scope nat_scope.
Local Opaque wideMarker.
Definition previousGaps k q :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in passGaps d r (S q) (wideMarker d r q).
End lin3e712_rest.

Module lin3e715_saved.
Import lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order
 lin3e669_origin lin3e9_unit lin3e659_bound lin3e665_align lin3e105_skel lin3e20_zone lin3e714_train lin3e664_prefix lin3e11_inv
 lin3e594_prefix lin3e530_ledger lin3e712_rest lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque valueAt wideMarker.
Definition taggedGap P g := ranged P g /\ rN g=3.
Lemma tagged_price P x :
 RegSz P -> P mod 4=0 -> (0<=x<=AP P)%Z -> (x mod 4=3)%Z ->
 taggedGap P (Z.to_N (KR P+4-3*x)).
Proof.
 intros R M X D. rewrite (AP_R _ R) in X. rewrite (KR_R _ R).
 pose proof (L_A _ R) as A. pose proof (lin3e38_sz.A_big _ R).
 split.
 - unfold ranged. rewrite p4_eq. lia.
 - apply Nat.mod_divide in M;[|lia]. destruct M as [w M]. apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
End lin3e715_saved.

Module lin3e669_align.
Import lin3e41_tow lin3e664_prefix lin3e665_align lin3e548_cut lin3e323_land lin3e504_hist lin3e504_class lin3e257_measured lin3e259_index
 lin3e530_ledger lin3e594_prefix lin3e544_head lin3e669_origin lin3e664_solid lin3e653_find lin3e9_unit lin3e15_ucls lin3e573_order lin3e594_pass
 lin3e567_order.
Local Open Scope nat_scope.
Lemma marker_bound C : markerAt 2 C<=C.
Proof. unfold markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. Qed.
Definition floor_value := lin3e664_prefix.floor_at.
End lin3e669_align.

Module lin3e717_cap.
Import lin3e27_geo lin3e41_tow lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin lin3e38_fin lin3e669_align lin3e555_order.
Local Open Scope Z_scope.
Local Opaque valueAt.
Definition mark_across := lin3e652_bound.adjacent.
Lemma floor_root k u j :
 (4<=k)%nat -> (j<=u)%nat -> 0<=valueAt (lowD k 3) (due k 0%nat) u j.
Proof.
 intros K J. pose proof (floor_value _ _ _ _ (proj1 (bottom_ready k K)) J) as H.
 change (lo2K k<=valueAt (lowD k 3) (due k 0%nat) u j) in H. unfold lo2K in H. lia.
Qed.
End lin3e717_cap.

Module lin3e717_digits.
Import lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist
 lin3e548_count lin3e549_bounds lin3e573_order lin3e641_seed lin3e653_start lin3e665_align lin3e668_law lin3e669_origin lin3e671_law.
Local Open Scope Z_scope.
Local Opaque rootDate valueAt kap2K.
Definition clearanceExp k := (8*k+64)%nat.
Lemma room_digits k u j :
 (6<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat ->
 (j+clearanceExp k<=u /\ 2*clearanceExp k<=PbK k /\ clearanceExp k<=upperP k)%nat.
Proof.
 intros K A J.
 destruct (final_bounds k _ ltac:(lia) (root_date k ltac:(lia))) as [X L].
 pose proof (lin3e550_first.age_six k K).
 pose proof (budget_size k ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le (u+1) 2).
 unfold clearanceExp,callDate,upperP,Pnx,PbK,pK in *.
 unfold PK. lia.
Qed.
End lin3e717_digits.

Module lin3e717_paid.
Import lin3e20_zone lin3e38_lvl lin3e38_sz lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e105_skel lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition endBounds P y g :=
 BQ y<=Z.of_N g<=64*p4 P /\ rN g=3%nat.
Lemma toll_digit k : (4<=k)%nat -> tollL (upperP k) mod 4=0.
Proof.
 intro K. unfold tollL. rewrite (UK_R (upperP k) (regPL k 1 ltac:(lia))).
 unfold upperP,Pnx. lia.
Qed.
Lemma end_form P y g :
 BQ y<=g<=64*p4 P -> g mod 4=3 -> endBounds P y (Z.to_N g).
Proof.
 intros G D. pose proof (BQ_ge y). split;[lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4. lia.
Qed.
End lin3e717_paid.

Module lin3h68_root.
Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured
 lin3e259_index lin3e546_gate lin3e547_product lin3e547_unit lin3e547_bounds lin3e570_row lin3e573_order lin3e653_find lin3e671_law
 lin3e555_order lin3e92_crossz lin3h15_base lin3h15_e504_hist lin3h17_e546_gate lin3h17_limit.
Local Open Scope Z_scope.
Notation startMassL := lin3h17_e546_gate.startMassL.
Definition limitL (b:Line) ka Q := @lin3h17_e546_gate.rootLimit b ka Q.
Definition firstOverL (b:Line) k C := (forall q, (q<C)%nat -> limitL b k q) /\ ~limitL b k C.
(* The line can buy at most one more visit. Test just the price
   at the ordinary stopping date. *)
Definition rootDateL (b:Line) k :=
 let C:=rootDate k in nextCut C (increase C*startMassL b k<=?limitMass k)%Z.
Definition rootFirstL (b:Line) k C :=
 let d:=lowD k 3 in let x:=rowPrice d (@lin3h15_e504_hist.due b k 0%nat) C in
 tollL (dP d)<=x \/ ((C mod 2=1)%nat /\ AP (dP d)<x).
Definition rootEmptyL (b:Line) k C :=
 (C mod 2=0)%nat /\ valueAt (lowD k 3) (@lin3h15_e504_hist.due b k 0%nat) C (markerAt 2 C)<=AP (upperP k).
Theorem full_limitL b ka Q :
 limitL b ka Q <-> increase Q*startMassL b ka<=limitMass ka.
Proof. reflexivity. Qed.
Definition seedFactor (b:Line) : Z := if b then 16336 else 1.
Lemma mass_scale b ka : (4<=ka)%nat -> startMass ka=seedFactor b*startMassL b ka.
Proof.
 intro K. destruct b.
 - exact (seed_scale ka K).
 - unfold seedFactor. rewrite Z.mul_1_l. reflexivity.
Qed.
Lemma factor_range b : 1<=seedFactor b<=16336.
Proof. destruct b;unfold seedFactor;lia. Qed.
Lemma start_positive b ka : (4<=ka)%nat -> 0<startMassL b ka.
Proof.
 intro K. pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as P.
 rewrite (mass_scale b ka K) in P. pose proof (factor_range b). nia.
Qed.
Lemma increase_step Q : 0<=increase Q /\ lam2*increase Q<=increase (S Q).
Proof.
 set (m:=markerAt 2 Q). set (n:=markerAt 2 (S Q)).
 assert (M:(m<=Q)%nat) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 assert (L:(m<=n)%nat) by (unfold m,n,markerAt;apply Nat.add_le_mono_l,Nat.Div0.div_le_mono;lia).
 split.
 - unfold increase. cbv zeta. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL,lam2;lia.
 - refine (Z.le_trans _ _ _ _ (gain_order lam2 (S Q) m (S Q) n ltac:(unfold lam2;lia) (le_n _) L)).
   change (increase Q) with (gainAt lam2 Q m). unfold gainAt.
   replace (S Q-m)%nat with (S (Q-m)) by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   apply Z.eq_le_incl. ring.
Qed.
Lemma cost_window b k Q : (4<=k)%nat ->
 increase Q*startMassL b k<=increase Q*startMass k<=increase (S Q)*startMassL b k.
Proof.
 intro K. rewrite (mass_scale b k K),Z.mul_assoc.
 destruct (increase_step Q) as [N Step]. unfold lam2 in Step.
 pose proof (factor_range b). pose proof (start_positive b k K).
 split;apply Z.mul_le_mono_nonneg_r;nia.
Qed.
Theorem origin_early b k q : (4<=k)%nat -> (q<=47)%nat -> limitL b k q.
Proof.
 intros K Q. exact (Z.le_trans _ _ _ (proj1 (cost_window b k q K)) (lin3e550_scale.safe_early k q K Q)).
Qed.
Theorem root_dateL b k : (4<=k)%nat -> firstOverL b k (rootDateL b k).
Proof.
 intro K. destruct (root_date k K) as [Paid Stop].
 refine (next_stop (limitL b k) (rootDate k) _ _ _ (Z.leb_le _ _)).
 - intros i I. exact (Z.le_trans _ _ _ (proj1 (cost_window b k i K)) (Paid i I)).
 - intro H. exact (Stop (Z.le_trans _ _ _ (proj2 (cost_window b k _ K)) H)).
Qed.
Theorem date_window b k : (rootDate k<=rootDateL b k<=S (rootDate k))%nat.
Proof. apply next_span. Qed.
End lin3h68_root.

Module lin3e725_tag.
Import Arith List ZArith NArith Lia Individual62 ES_v3 lin3e9_unit lin3e9_inv lin3e20_zone lin3e41_tow lin3e223_place lin3e573_order lin3e659_bound
 lin3e664_prefix lin3e715_saved lin3e594_prefix lin3e39_inst lin3e669_align lin3e530_ledger lin3e11_inv lin3e437_six
 lin3e653_start lin3e40_w3 lin3e41_fin lin3e665_align ListNotations.
Local Open Scope nat_scope.
Local Opaque valueAt wideMarker.
Definition plainRow d r :=
 viable d r /\ dP d mod 4=0 /\
 (forall x,(dlam d*x+dkap d) mod 4=3)%Z.
Lemma plain_digit d r u j : plainRow d r -> j<u ->
 (valueAt d r u j mod 4=3)%Z.
Proof.
 intros [[D _] [_ B]] H. destruct u as [|u];[lia|].
 rewrite aged_mark by (exact D||lia). apply B.
Qed.
Definition pricesFit d r u m :=
 length (passGaps d r u m)=m /\ Forall (taggedGap (dP d)) (passGaps d r u m).
Lemma tags_before d r u m :
 plainRow d r -> m<=u ->
 (forall j,j<m -> (valueAt d r u j<=AP (dP d))%Z) ->
 pricesFit d r (S u) m.
Proof.
 intros R M H. pose proof R as [V [D _]]. pose proof V as [A [L _]].
 unfold pricesFit,passGaps,gapsOf,saved,ledger,tagged. replace (S u-1) with u by lia.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 change (taggedGap (dP d) (Z.to_N (KR (dP d)+4-3*valueAt d r u i))).
 apply tagged_price;[exact L|exact D| |exact (plain_digit d r u i R ltac:(lia))].
 split;[|apply H;lia].
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 A)))) (floor_value d r u i V ltac:(lia))).
Qed.
Lemma emitted_tags d r u :
 plainRow d r -> pricesFit d r (S u) (wideMarker d r u).
Proof.
 intro P. destruct (usable _ _ u (proj1 P)) as [H [_ B]].
 apply tags_before;[exact P|pose proof (Nat.Div0.mul_div_le u 2);lia|].
 intros j J. exact (proj2 (B _ J)).
Qed.
End lin3e725_tag.

Module lin3e735_plain.
Import Individual62 lin3e20_zone lin3e38_lvl lin3e725_tag lin3e41_fin lin3e653_start lin3e27_geo lin3e39_inst.
Local Open Scope nat_scope.
Lemma tier_residue k i : 4<=k ->
 forall x,((lamT i*x+kapT k i) mod 4=3)%Z.
Proof.
 intros K x.
 rewrite (res_auto 4 _ _ (cT k i) x ltac:(lia) (lin3e579_speed.lam_four i)).
 - exact (cT_mod4 k ltac:(lia) i).
 - apply (res_tower k 0 i ltac:(lia)). pose proof (Hj9 k ltac:(lia));lia.
Qed.
Import lin3e725_tag lin3e669_origin lin3e257_measured lin3e504_hist lin3e35_kap lin3e41_tow
 lin3e712_rest lin3e715_saved lin3e659_bound lin3e223_place.
(* The root has the same simple residue as every later level. Its
   stored gaps therefore satisfy the ordinary row theorem. *)
Lemma plain_root b k : 4<=k -> plainRow (lowD k 3) (@lin3h15_e504_hist.due b k 0).
Proof.
 intro K. split;[exact (proj1 (origin_ready b k K))|].
 split.
 - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold Pnx. lia.
 - intro x. exact (tier_residue k 0 K x).
Qed.
Theorem saved_gaps k q :
 let d:=lowD k 3 in let r:=due k 0 in
 4<=k -> length (previousGaps k q)=wideMarker d r q /\
 Forall (taggedGap (upperP k)) (previousGaps k q).
Proof.
 intros d r K. exact (emitted_tags d r q (plain_root false k K)).
Qed.
End lin3e735_plain.

Module lin3e717_lean.
Import lin3e9_unit lin3e38_sz lin3e227_upper lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma lean_cost P x z :
 RegSz P -> AP P<x<tollL P -> 0<=3*z<=x ->
 let D:=tollL P-x in let g:=KR P+4-3*z in
 0<=g /\ 0<=3*D+12<=64*p4 P /\ p4 P<=g-4*D-12<=64*p4 P.
Proof.
 intros A H V D g. unfold g,D,tollL in *. rewrite (AP_R _ A),(UK_R _ A) in H.
 rewrite (KR_R _ A),(UK_R _ A),p4_eq.
 pose proof (L_A _ A). pose proof (n_A _ A). pose proof (A_big _ A). lia.
Qed.
End lin3e717_lean.

Module lin3e716_fields.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e323_base lin3e594_prefix lin3e659_bound lin3e664_solid lin3e716_rear lin3e223_place
 lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e505_clock lin3e558_quiet lin3e668_law.
Local Open Scope nat_scope.
Local Opaque wideMarker.
Lemma root_kept d r C m G a b T :
 intact d r C m ->
 kept d r C m T [lvOf (dP d) (saved d r C m,G,a,b)]
  (trailRuns [G] (runsA (dP d) a (runsB (dP d) b T))).
Proof. intro I. split;[exact I|]. cbn [lvOf runsZ]. rewrite split_trail. reflexivity. Qed.
End lin3e716_fields.

Module lin3e718_object.
Import Individual62 lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e331_unit lin3e93_sweep.
Local Open Scope nat_scope.
Lemma view_unit gs p g R :
 1<=p -> den (trailRuns gs (runsA p (Some g) R)) 0inf =
 objsV [OA (gs++dtsN p) g] (den R 0inf).
Proof.
 intro H. rewrite trailRuns_den.
 exact (packed_unit gs p g R H).
Qed.
End lin3e718_object.

Module lin3e679_cfz.
Import Individual62 lin3e316_wide lin3e38_win lin3e257_measured lin3e669_origin.
Local Open Scope nat_scope.
Theorem bottom_wide k :
 4<=k -> wide (lowD k 3).
Proof.
 intro K. split;[exact (proj1 (proj2 (proj1 (bottom_ready k K))))|].
 split;[change (0<=4<=1000)%Z;lia|]. exact (wok2_K k ltac:(lia)).
Qed.
End lin3e679_cfz.

Module lin3e695_base.
Import Individual62 lin3b1_jump lin3e9_unit lin3e9_inv lin3e38_sz lin3e35_kap lin3e35_hcr lin3e269_low lin3e270_range lin3e695_drop lin3e257_measured
 lin3e679_early lin3e269_middle lin3e38_k2 lin3e38_lvl lin3e679_cfz.
Local Open Scope nat_scope.
Local Opaque LpN mZ PL AP.
Definition firstTarget k := (-3*Z.of_nat (PL k 1)-9-c2z k)%Z.
Lemma room_first k : 4<=k -> room (PL k 1) (k+5) (firstTarget k).
Proof.
 intro K. unfold room,firstTarget,c2z.
 pose proof (width_small k 0 K) as B. change (2*(k+9)<=PK k) in B.
 pose proof (P_u k ltac:(lia)) as A. pose proof (lK_Z k ltac:(lia)) as D.
 rewrite powZ_plus. change (powZ 4 5) with 1024%Z. unfold powZ.
 change (PL k 1) with (4*PK k+8). lia.
Qed.
Lemma root_lined k : 4<=k -> linedUp (lowD k 3).
Proof.
 intro K. split;[exact (bottom_wide k K)|]. split;[change (1<=k+5);lia|].
 destruct (width_div (k+5) (PL k 1) ltac:(pose proof (width_small k 1 K);lia)) as [a A].
 exists (firstTarget k),(2*a+c2z k/mZ (k+5))%Z. split;[exact (room_first k K)|].
 change (AP (PL k 1)-(c2z k mod mZ (k+5)-3)=firstTarget k+(2*a+c2z k/mZ (k+5))*mZ (k+5))%Z.
 rewrite (AP_R _ (regPL k 1 ltac:(lia))). unfold firstTarget.
 pose proof (pow4_L (PL k 1)) as G. change (mZ (PL k 1)=3*Z.of_N (LpN (PL k 1))+1)%Z in G.
 rewrite A in G. pose proof (Z.div_mod (c2z k) (mZ (k+5)) ltac:(pose proof (mZ_pos (k+5));lia)).
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc,(Z.mul_comm (_ / _)). lia.
Qed.
End lin3e695_base.

Module lin3h70_root.
Import lin3e9_unit lin3e41_tow lin3e573_order lin3e257_measured lin3e259_index lin3e669_origin lin3e671_law lin3e669_align
 lin3e695_turn lin3e323_land lin3e502_date lin3h68_root lin3e15_ucls lin3e9_inv.
Local Open Scope nat_scope.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Opaque lin3h15_e504_hist.due.
Definition bottom_cashL b k u (K:5<=k) := origin_cash b k u (Nat.lt_le_incl 4 _ K).
Definition bottom_priceL b k u j (K:5<=k) := origin_price b k u j (Nat.lt_le_incl 4 _ K).
Definition bottom_readyL b k (K:5<=k) := origin_ready b k (Nat.lt_le_incl 4 _ K).
Lemma first_dateL (b:lin3h15_base.Line) k : @lin3h15_base.first_date b k<=S (first_date k).
Proof.
 apply (@lin3h15_base.correct_date b).
 pose proof (proj1 (correct_date k (first_date k)) (le_n _)).
 pose proof (@lin3h15_base.origin_range b). lia.
Qed.
Lemma origin_age (b:lin3h15_base.Line) k C :
 4<=k -> firstOverL b k C -> 2* @lin3h15_base.first_date b k<=C.
Proof.
 intros K F. assert (W:rootDate k<=C).
 { apply Nat.nlt_ge. intro L. apply (proj2 F).
   exact (Z.le_trans _ _ _ (proj1 (cost_window b k C ltac:(lia))) (proj1 (root_date k ltac:(lia)) _ L)). }
 pose proof (bottom_age k _ K (root_date k K)). pose proof (first_dateL b k). lia.
Qed.
Definition bottom_ageL b k C (K:5<=k) := origin_age b k C (Nat.lt_le_incl 4 _ K).

Section Root.
Variables (b:lin3h15_base.Line) (k C:nat).
Local Notation d := (lowD k 3).
Local Notation r := (dueL b k 0).
Hypothesis K : 4<=k.
Hypothesis F : firstOverL b k C.
(* At and after the cutoff, all the way through the moving half-row
   marker, every digit has the required residue. *)
Lemma root_digit Q i :
 C<=Q -> i<=markerAt 2 Q -> (valueAt d r Q i mod mZ (dh d)=dc d)%Z.
Proof.
 intros L J. pose proof (origin_age b k C K F). pose proof (Nat.Div0.mul_div_le (Q+1) 2).
 unfold markerAt in J. rewrite origin_price by exact K.
 exact (@lin3h15_e504_class.marker_class b k (S Q) i K ltac:(lia) ltac:(lia)).
Qed.
Lemma land_at i :
 i<=markerAt 2 C -> (dlo d<=valueAt d r C i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r C i)).
Proof.
 intros J B. destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Act & _).
 exact (Act _ (root_digit C i (le_n _) J) B).
Qed.
Lemma root_marked u : C<=u -> markedFrom d r u.
Proof.
 intros U v i L J. apply root_digit;[lia|].
 unfold markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono u (v+1) 2 ltac:(lia))).
Qed.
End Root.
Lemma limit_marker b k Q :
 let d:=lowD k 3 in 4<=k ->
 (@lin3h17_e546_gate.rootLimit b k Q <-> (valueAt d (dueL b k 0) Q (markerAt 2 Q)<=dM d)%Z).
Proof.
 intros d K. pose proof (marker_bound Q).
 unfold d. rewrite origin_price by lia.
 unfold lin3h15_e504_update.mark. rewrite (@lin3h15_e504_hist.written_value b) by lia.
 exact (@lin3h17_e546_gate.limit_iff b k Q K).
Qed.
End lin3h70_root.

Module lin3e719_init.
Import lin3e9_unit lin3e41_tow lin3e223_place lin3e257_measured lin3e573_order lin3e259_index lin3e725_tag lin3h17_e546_gate lin3e20_zone lin3e39_inst lin3e35_kap lin3e669_origin.
Local Open Scope nat_scope.
Local Opaque valueAt.
Local Notation dueL b k := (@lin3h15_e504_hist.due b k 0).
(* A cap on the last marker prices the whole prefix. At the next
   date we can keep any prefix up to and including that marker. *)
Lemma prices_under b k Q :
 let d:=lowD k 3 in let r:=dueL b k in let j:=markerAt 2 Q in
 4<=k -> (valueAt d r Q j<=AP (dP d))%Z -> forall i,i<=j -> (valueAt d r Q i<=AP (dP d))%Z.
Proof.
 intros d r j K Cap i I. destruct (origin_ready b k K) as [(D & _ & B & _) _].
 pose proof (lin3e669_align.marker_bound Q).
 exact (Z.le_trans _ _ _ (mark_order d r Q i Q j D B ltac:(lia) ltac:(lia) (le_n _) I) Cap).
Qed.
Lemma marks_under b k Q m :
 let d:=lowD k 3 in let r:=dueL b k in
 4<=k -> m<=S (markerAt 2 Q) -> m<=Q -> (valueAt d r Q (markerAt 2 Q)<=AP (dP d))%Z ->
 pricesFit d r (S Q) m /\ lin3e664_solid.intact d r (S Q) m.
Proof.
 intros d r K M U Cap. pose proof (lin3e735_plain.plain_root b k K) as Pl. pose proof (proj1 Pl) as V.
 assert (H:forall i,i<m -> (valueAt d r Q i<=AP (dP d))%Z)
   by (intros i I;exact (prices_under b k Q K Cap i ltac:(lia))).
 split;[exact (tags_before d r Q m Pl U H)|].
 apply lin3e664_prefix.intact_prefix;[exact V|]. intros i I.
 exact (conj (lin3e669_align.floor_value d r Q i V ltac:(lia)) (H i I)).
Qed.
Theorem initial_marks b k C :
 let d:=lowD k 3 in let r:=dueL b k in let m:=markerAt 2 C in
 4<=k -> 2<=C -> (forall Q,Q<C -> @rootLimit b k Q) ->
 pricesFit d r C m /\ lin3e664_solid.intact d r C m.
Proof.
 destruct C as [|Q];[intros;lia|]. intros d r m K Age Lim.
 pose proof (proj2 (origin_ready b k K)) as A.
 pose proof (proj1 (lin3h70_root.limit_marker b k Q K) (Lim Q (le_n _))) as L.
 refine (marks_under b k Q m K _ _ (Z.le_trans _ _ _ L (proj1 (proj2 (proj2 (proj2 A))))));
   unfold m,markerAt;pose proof (Nat.div_mod_eq (Q+1) 2);
   pose proof (Nat.div_mod_eq (S Q+1) 2);pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia));lia.
Qed.
End lin3e719_init.

Module lin3e670_full.
Import lin3e41_tow lin3e664_prefix lin3e530_ledger lin3e594_prefix lin3e544_head lin3e664_solid lin3e9_unit lin3e15_ucls lin3e573_order lin3e594_pass
 lin3e669_align lin3e316_wide.
Local Open Scope nat_scope.
Lemma full_price d r u m :
 viable d r -> m<=u ->
 (valueAt d r u m<=AP (dP d))%Z ->
 (forall i,i<=m -> (dlo d<=valueAt d r u i<=AP (dP d))%Z ->
    LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i))) ->
 paidSteps d r u (S m) /\ intact d r (S u) (S m).
Proof.
 intros V H X Land. pose proof V as (D & _ & B & _).
 refine (landed_prefix d r u (S m) V _ (fun i I=>Land i ltac:(lia))).
 intros i I. split;[exact (floor_value d r u i V ltac:(lia))|].
 exact (Z.le_trans _ _ _ (mark_order d r u i u m D B ltac:(lia) H (le_n _) ltac:(lia)) X).
Qed.
End lin3e670_full.

Module lin3ex5_tie.
Local Open Scope Z_scope.
Lemma pow2_div a b : 0<=b<=a -> (2^b | 2^a).
Proof. intro H. exists (2^(a-b)). rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
End lin3ex5_tie.
