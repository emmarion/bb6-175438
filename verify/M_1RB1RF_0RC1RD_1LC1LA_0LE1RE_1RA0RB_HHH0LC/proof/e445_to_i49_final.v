(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand landing b2_to_s3_walk d0_to_e18_cycle e107_to_e472_return e111_conv_to_int e112_to_e216_room e137_to_e293_walk
 e15_to_e17_bval e17_to_e54_endl e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e305_to_e311_small
 e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow e478_to_e478_gen
 e494_to_h10_route e495_to_e498_short e516_to_e581_gate e83_to_e105_model e9_to_e16_pi h17_to_x17_mark.
From L3 Require lin3e105_skel lin3e221_loop lin3e27_geo lin3e35_kap lin3e93_sweep lin3h94_tail.
Import ListNotations.
From L3 Require lin3e705_end.
Unset Lia Cache. Unset Nia Cache.

Module lin3e573_scan.
Import lin3e41_tow lin3e34_tr lin3e530_ledger lin3e570_row lin3e573_order.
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
Import lin3e41_tow lin3e530_ledger lin3e573_order lin3e570_row lin3e573_scan lin3e567_order lin3e525_pass lin3e587_edge.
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
 LvD d -> (0<=capital d r)%Z -> inRange d r m ->
 u<=m ->
 (forall j,j<=u/2 -> let v:=valueAt d r u j in
   (dlo d<=v<=dM d)%Z ->
   Lands (dP d) v) ->
 rowFund d r u.
Proof.
 intros D B F H A.
 assert (T:forall j,j<=u/2 -> (dlo d<=valueAt d r u j<=dM d)%Z).
 { intros j J. exact (mark_in_range d r m u j D B F H J). }
 split;[exact D|].
 unfold tested. rewrite (row_markers _ _ _ D).
   unfold rowList,ledger,tagged. rewrite !Forall_map,!Forall_forall.
   split;intros j J;apply in_seq in J.
   + apply (mark_in_range d r m (u-1) j D B F ltac:(lia)).
     pose proof (Nat.div_mod (u-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-1) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le u 2). lia.
   + pose proof (T j ltac:(lia)) as X. exact (conj X (A j ltac:(lia) X)).
Qed.
End lin3e587_inside.

Module lin3e644_floor.
Import lin3e27_geo lin3e302_pure lin3e302_positive lin3e39_inst lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e305_room lin3e311_kappa
 lin3e586_gain.
Local Open Scope Z_scope.
Local Opaque factor lamNext lamT kapT row_scale.
(* Applying the common input estimate at the minimum price shows
   that a single unit of incoming mass already suffices. *)
Lemma level_floor k i n V r :
 (4<=k)%nat -> 0<V -> 0<=n ->
 vL (lamT (S i)) (kapT k (S i)) r=
   factor (PL k (S i)) (lamT i)*(muL (lamT i)*(lamT i^n*V)) ->
 9*Z.of_nat (PL k (S (S i)))+111<=r.
Proof.
 intros K B N E. pose proof (lamT_ge i) as L. pose proof (lamNext_ge _ L) as A.
 apply (proj2 (price_order _ (kapT k (S i)) _ _ (lamT_ge (S i)))).
 rewrite E,(PL_S k (S i)).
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
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e304_many lin3e305_room lin3e566_weight lin3e555_order lin3e641_seed lin3e641_cost.
Local Open Scope Z_scope.
Local Opaque lamT childWeight.
(* An amount that pays a row up to the date 4h+12 leaves the next row enough up to h. *)
Lemma child_covers k j V h : (j+3<=k)%nat -> (3<=k)%nat ->
 covers k j V (4*h+12) -> covers k (S j) (childWeight (lin3e38_lvl.PL k (S j)) (lamT j) V) h.
Proof.
 intros J K [B H]. split;[exact (lin3e598_upper.child_positive _ _ _ (lamT_ge _) B)|].
 apply (price_transfer k j V (Z.of_nat h) ltac:(lia) ltac:(lia)).
 replace (4*Z.of_nat h+12) with (Z.of_nat (4*h+12)) by lia. exact H.
Qed.
Lemma covered_scale k i V h j :
 covers k i V h -> (j<=h)%nat ->
 16*(gainAt (lamT i) j (j/2)*V)<=row_scale k i.
Proof.
 intros [B H] J. pose proof (lamT_ge i) as L.
 rewrite Z.mul_assoc. eapply Z.le_trans;[|exact H].
 apply Z.mul_le_mono_nonneg_r;[lia|].
 apply Z.mul_le_mono_nonneg_l;[lia|].
 transitivity ((3*lamT i)^Z.of_nat j);[|apply Z.pow_le_mono_r;lia].
 set (l:=lamT i) in *. set (m:=(j/2)%nat). pose proof (Nat.Div0.mul_div_le j 2 : (2*m<=j)%nat) as M.
 unfold gainAt. rewrite Z.mul_comm. replace (Z.of_nat (j-m)) with (Z.of_nat (j-2*m)+Z.of_nat m) by lia. replace (Z.of_nat j) with (Z.of_nat (j-2*m)+2*Z.of_nat m) by lia.
 rewrite !Z.pow_add_r,Z.pow_mul_r,<-Z.mul_assoc,<-Z.pow_mul_l by lia.
 apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia|apply Z.pow_nonneg;unfold muL;nia|apply Z.pow_le_mono_l;unfold muL;nia].
Qed.
Theorem covered_price k i V h j :
 (3<=k)%nat -> covers k i V h -> (j<=h)%nat ->
 gainAt (lamT i) j (j/2)*V<threshold k i.
Proof.
 intros K C J. pose proof (covered_scale k i V h j C J). pose proof (threshold_room k i K). lia.
Qed.
End lin3e641_rate.

Module lin3e669_origin.
Import lin3e38_lvl lin3e318_ratio lin3e318_three lin3e305_room.
Local Open Scope nat_scope.
(* Every row, including the root, has the same rate estimate. *)
Lemma turn_rate i : (50<=lin3e39_inst.lamT i)%Z.
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. cbn [lin3e39_inst.lamT]. unfold lin3e27_geo.lamNext,lin3e27_geo.muL. nia.
Qed.
Lemma table_rapid k i : 3<=k -> rapid (lin3e41_tow.mkLd k i).
Proof.
 intro K. split;[pose proof (turn_rate i);change (16<=lin3e39_inst.lamT i)%Z;lia|].
 exact (conj (kap_all k i K) (toll_ratio _ (regPL k _ K))).
Qed.
End lin3e669_origin.

Module lin3e699_bound.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e547_amount lin3e653_find lin3e699_guard lin3e671_law.
Local Open Scope Z_scope.
Local Opaque Yq pK P0K rootDateO lastTurnO.
Import lin3e547_rate.
Local Transparent pK.
(* The line starts with 13 to 14 bits less than the other levels. *)
Definition seedBits (o:bool) := if o then 13 else 0.
Lemma seed_bits o : 0<=seedBits o<=13 /\ 2^seedBits o<=seedFactor o<=2^(seedBits o+1).
Proof. destruct o;repeat split;discriminate. Qed.
(* The opening charge has 93 to 98 bits beyond 2k at every level. Each
   turn adds almost 36 bits. *)
Lemma turn_bits k q e : 0<=e -> let x:=160*1021*256*1021*firstAmount false k q in
 (x<=2^e*2^pK k -> 1151*Z.of_nat (q+2)+32*(2*Z.of_nat k+93)<=32*(pK k+e)) /\
 (2^e*2^pK k<=x -> pK k+e<=36*Z.of_nat (q+2)+2*Z.of_nat k+98).
Proof.
 intros E x. assert (P:0<=pK k) by (unfold pK;lia). pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) P) as Pos.
 destruct (firstY k) as [L U]. pose proof (Z.pow_nonneg 2 (2*Z.of_nat k+58) ltac:(lia)).
 assert (R:x=lam2^Z.of_nat (q+2)*(160*1021*256*1021*Yq k 12 3)) by (unfold x,firstAmount;change (lin3e308_gate.amount k _ _) with (Yq k 12 3);ring).
 destruct (growth_bits _ _ _ (160*1021*256*1021*Yq k 12 3) (2^pK k) (pK k) (2*Z.of_nat k+93) (2*Z.of_nat k+98) e
   (band_pow _ _ _ (Z.of_nat (q+2)) plain ltac:(lia)) Pos ltac:(lia) ltac:(lia) ltac:(lia) E P) as [Paid Over].
 { split;apply Z.mul_le_mono_nonneg_r;try lia.
   - replace (2*Z.of_nat k+93) with (35+(2*Z.of_nat k+58)) by ring. rewrite Z.pow_add_r by lia. change (2^35) with 34359738368. lia.
   - replace (2*Z.of_nat k+98) with (36+(2*Z.of_nat k+62)) by ring. rewrite Z.pow_add_r by lia. change (2^36) with 68719476736. lia. }
 rewrite R. split;intro T;[specialize (Paid T)|specialize (Over T)];lia.
Qed.
Local Transparent lastTurnO.
(* The last turn is the first one that is not paid. *)
Theorem turn_date o k : (4<=k)%nat -> let q:=lastTurnO o k in
 turnPaid o k q=false /\ (forall i,(i<q)%nat -> turnPaid o k i=true) /\
 1151*(Z.of_nat q-1)+(32*(2*Z.of_nat k+93)+2302)<=32*(pK k+seedBits o+1) /\ pK k+seedBits o<=36*Z.of_nat q+(2*Z.of_nat k+170).
Proof.
 intro K. pose proof (lin3e641_seed.budget_size k K) as Room. destruct (seed_bits o) as (N & F).
 pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as Pos.
 refine (first_unpaid (turnPaid o k) (P0K k) 1151 36 (32*(2*Z.of_nat k+93)+2302) (2*Z.of_nat k+170) (32*(pK k+seedBits o+1)) (pK k+seedBits o) _ _ _);
  [intros u T;unfold turnPaid in T;pose proof (first_scale o k u) as S..|unfold pK in *;lia].
 - apply Z.ltb_lt in T. pose proof (proj1 (turn_bits k u (seedBits o+1) ltac:(lia)) ltac:(rewrite S;nia)). lia.
 - apply Z.ltb_ge in T. pose proof (proj2 (turn_bits k u (seedBits o) ltac:(lia)) ltac:(rewrite S;nia)). lia.
Qed.
End lin3e699_bound.

Module lin3e700_space.
Import lin3e35_kap lin3e83_law lin3e137_cnt lin3e221_loop lin3e368_origin lin3e699_guard lin3e699_bound lin3h05_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastTurnO.
Lemma turn_room o k : 4<=k -> 35*lastTurnO o k+2*k+94<P0K k.
Proof.
 intro K. destruct (turn_date o k K) as (_ & _ & H & _). destruct (seed_bits o). pose proof (lin3e641_seed.budget_size k K). unfold pK in *. lia.
Qed.
(* Both starts have at least 24 entries left after the pairs of the turn,
   including the four pairs that may still be crossed. *)
Lemma turn_limit o n q :
 let k:=level n in 35*q+2*k+94<P0K k -> 2*pairsO o q+24<=cntA (S n) o.
Proof.
 intros k H. pose proof (list_length o (S n)) as C. cbv zeta in C. change (S (S n)+2) with k in C.
 pose proof (lin3e641_seed.budget_size k ltac:(unfold k,level;lia)) as D.
 pose proof (lin3e641_seed.age_floor (k-4)). unfold pK in *.
 unfold pairsO. destruct o;cbn [origin] in *;destruct (Nat.even (S n));lia.
Qed.
Lemma space_turnsO o m h : 2*h+16<=cntA m o -> 4<=lin3e705_end.turnsLeftO o m h.
Proof.
 intro N. unfold lin3e705_end.turnsLeftO,lin3e705_end.leftCountO.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even _);lia.
Qed.
End lin3e700_space.

Module lin3e704_size.
Import lin3e20_zone lin3e223_place lin3e35_kap lin3e216_room lin3e37_lean lin3e93_sweep.
Local Open Scope nat_scope.
Lemma big_gap k X : (3*p4 (upperP k)<=Z.of_N X)%Z -> (12*p4 (PK k)+64<=Z.of_N (X-2))%Z.
Proof.
 intro H. pose proof (compare_p4 (PK k+4) (upperP k) ltac:(unfold upperP,Pnx;lia)) as U.
 replace (PK k+4) with (S (S (S (S (PK k))))) in U by lia. rewrite !fourS in U.
 pose proof (four_pos (PK k)). lia.
Qed.
Lemma gap_pays k g : (12*p4 (PK k)+64<=Z.of_N g)%Z -> (L6K k<=g)%N.
Proof.
 intro H. pose proof (lin3e17_law.LpN_Z (PK k)) as L.
 rewrite <-p4_eq,fourS in L. lia.
Qed.
End lin3e704_size.

Module lin3e715_saved.
Import lin3e38_sz lin3e573_order lin3e9_unit lin3e659_bound lin3e105_skel lin3e714_train lin3e93_sweep.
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
Local Open Scope nat_scope.
Definition floor_value := lin3e664_prefix.floor_at.
End lin3e669_align.

Module lin3e717_cap.
Import lin3e573_order.
Local Open Scope Z_scope.
Local Opaque valueAt.
Definition mark_across := lin3e652_bound.adjacent.
End lin3e717_cap.

Module lin3e717_paid.
Import lin3e111_marg lin3e123_tg lin3e105_skel lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition endBounds P y g :=
 BQ y<=Z.of_N g<=64*p4 P /\ rN g=3%nat.
Lemma end_form P y g :
 BQ y<=g<=64*p4 P -> g mod 4=3 -> endBounds P y (Z.to_N g).
Proof.
 intros G D. pose proof (BQ_ge y). split;[lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4. lia.
Qed.
End lin3e717_paid.

Module lin3h68_root.
Import lin3e699_guard lin3e35_kap lin3e83_law lin3h17_e546_gate lin3e547_unit lin3e547_bounds lin3e653_find lin3e671_law lin3h17_limit lin3e699_bound.
Local Open Scope Z_scope.
Lemma mass_scale b ka : (3<=ka)%nat -> startMass false ka=seedFactor b*startMass b ka.
Proof.
 intro K. destruct b.
 - exact (seed_scale ka K).
 - unfold seedFactor. rewrite Z.mul_1_l. reflexivity.
Qed.
Lemma start_positive b ka : (3<=ka)%nat -> 0<startMass b ka.
Proof.
 intro K. pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as P.
 rewrite (mass_scale b ka K) in P. pose proof (factor_range b). nia.
Qed.
(* rootDateO is the first unpaid date of the root. *)
Theorem root_date o k : (4<=k)%nat -> let C:=rootDateO o k in
 ~rootLimit o k C /\ (forall i,(i<C)%nat -> rootLimit o k i) /\
 1183*(Z.of_nat C-1)+32*(2*Z.of_nat k+130)<=32*(pK k+seedBits o+1) /\ pK k+seedBits o<=37*Z.of_nat C+(2*Z.of_nat k+137).
Proof.
 intro K. pose proof (lin3e641_seed.budget_size k K) as Room. destruct (seed_bits o) as (N & F).
 pose proof (proj2 (ceiling_bounds k ltac:(lia))) as [Lim _]. pose proof (proj1 (initial_ratio k ltac:(lia))) as X.
 destruct (first_unpaid (rootPaid o k) (S (P0K k)) 1183 37 (32*(2*Z.of_nat k+130)) (2*Z.of_nat k+137) (32*(pK k+seedBits o+1)) (pK k+seedBits o))
  as (Stop & Paid & Bounds);[..|split;[|split;[|exact Bounds]]].
 - intros u T. apply Z.leb_le in T. pose proof (proj1 (root_bits k u (seedBits o+1) ltac:(lia) ltac:(lia)) ltac:(rewrite (mass_scale o k) by lia;nia)). lia.
 - intros u T. apply Z.leb_gt in T. pose proof (proj2 (root_bits k u (seedBits o) ltac:(lia) ltac:(lia)) ltac:(rewrite (mass_scale o k) by lia;nia)). lia.
 - unfold pK in *. lia.
 - apply Z.lt_nge,Z.leb_gt. exact Stop.
 - intros i I. exact (proj1 (Z.leb_le _ _) (Paid i I)).
Qed.
End lin3h68_root.

Module lin3e725_tag.
Import List lin3e9_unit lin3e41_tow lin3e573_order lin3e659_bound lin3e664_prefix lin3e715_saved lin3e594_prefix lin3e669_align lin3e530_ledger
 lin3e11_inv lin3e665_align.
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
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 A))) (floor_value d r u i V ltac:(lia))).
Qed.
Lemma emitted_tags d r u :
 plainRow d r -> pricesFit d r (S u) (wideMarker d r u).
Proof.
 intro P. destruct (usable _ _ u (proj1 P)) as [H B].
 apply tags_before;[exact P|pose proof (Nat.Div0.mul_div_le u 2);lia|].
 intros j J. exact (proj2 (B _ J)).
Qed.
End lin3e725_tag.

Module lin3e735_plain.
Import lin3e41_fin lin3e39_inst.
Local Open Scope nat_scope.
Lemma tier_residue k i : 3<=k ->
 forall x,((lamT i*x+kapT k i) mod 4=3)%Z.
Proof.
 intros K x.
 rewrite (res_auto 4 _ _ (cT k i) x ltac:(lia) (lin3e579_speed.lam_four i)).
 - exact (cT_mod4 k ltac:(lia) i).
 - apply (res_tower k 0 i ltac:(lia)). pose proof (Hj9 k);lia.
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
 intros A H V D g. unfold g,D in *. rewrite (AP_R _ A),(UK_R _ A) in H.
 rewrite (KR_R _ A),(UK_R _ A),p4_eq.
 pose proof (L_A _ A). pose proof (n_A _ A). pose proof (A_big _ A). lia.
Qed.
End lin3e717_lean.

Module lin3e718_object.
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e331_unit.
Local Open Scope nat_scope.
Lemma view_unit gs p g R :
 den (trailRuns gs (runsA p (Some g) R)) 0inf =
 objsV [OA (gs++dtsN p) g] (den R 0inf).
Proof.
 rewrite trailRuns_den. exact (packed_unit gs p g R).
Qed.
End lin3e718_object.

Module lin3h70_root.
Import lin3e368_origin lin3h05_origin lin3e671_law lin3h68_root.
Local Open Scope nat_scope.
(* The first date over the limit is at least 50, and it comes after the
   level itself. *)
Lemma origin_age o k : 4<=k -> 2*first_dateO o k<=rootDateO o k /\ 50<=rootDateO o k.
Proof.
 intro K. destruct (root_date o k K) as (_ & _ & _ & H). destruct (lin3e699_bound.seed_bits o) as (N & _).
 pose proof (lin3e641_seed.budget_size k K). pose proof (lin3e641_seed.age_floor (k-4)).
 unfold first_dateO. pose proof (Nat.Div0.mul_div_le (2*origin o+(k-4)) 8). destruct o;cbn [origin] in *;lia.
Qed.
End lin3h70_root.

Module lin3ex5_tie.
Local Open Scope Z_scope.
Lemma pow2_div a b : 0<=b<=a -> (2^b | 2^a).
Proof. intro H. exists (2^(a-b)). rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
End lin3ex5_tie.
