(* Level three from its recorded start, and level four up to the tenth visit. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e35_to_e702_origin.
From L3 Require Import e21_to_e196_balance d18_to_d26_hand b2_to_s3_walk d0_to_e18_cycle e112_to_e216_room e136_to_e608_balance e137_to_e293_walk
 e17_to_e54_endl e197_to_e356_size e206_to_e618_low e20_to_xh4_ser e221_to_e308_gate e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact
 e242_to_f44_endv e270_land_to_land e270_to_e615_leaf e311_to_e525_entry e33_to_e108_tow e33_to_e509_amount e360_to_e496_extra e37_to_e127_toti
 e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e494_to_h10_route e56_to_e84_odd e573_to_e601_four e602_to_zl4_start e623_to_w03_size
 e74_to_e96_ind e768_to_ya5_kstop e84_to_e734_frozen f80_to_zh8_top v20_to_ya5_stops.
From L3 Require lin3b1_jump lin3e23_val2 lin3e35_kap lin3e476_step lin3e93_sweep lin3e9_inv lin3i26_late lin3k_phi lin3r_round lin3r_rules
 lin3xt6_route.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3zl3_start.
Import lin3e25_far2 lin3r_round lin3r_rules lin3b2_rle lin3e476_step lin3e96_ind lin3e203_ret lin3e222_child lin3e93_sweep lin3e35_kap lin3e626_kind
 lin3e9_inv lin3e494_front lin3e607_stack lin3e451_pairs.
Local Open Scope nat_scope.
(* The cells of a list of runs. *)
Definition rcells (W : list run) := flat_map (fun '(b,k) => repeat b (N.to_nat k)) W.
Lemma den_rcells W r : den W r = rcells W *> r.
Proof.
  induction W as [|[b k] W IH]; [reflexivity|]. cbn [den rcells flat_map].
  rewrite IH. unfold rcells. rewrite Str_app_assoc. f_equal. induction (N.to_nat k) as [|n E]; [reflexivity|]. cbn [repeat lpow]. rewrite E. reflexivity.
Qed.
(* The far side of the recorded start is a frozen word, like that of any level. *)
Definition far3 := right_at lin3e93_sweep.K1 3834.
Lemma far_word : den Xfar 0inf=far3.
Proof.
 rewrite den_rcells. change far3 with (lin3e51_wakef.fzB 3835 ([S1] *> 0inf)). rewrite <-lin3e54_endl.fzcellsW_eq,<-!Str_app_assoc.
 refine (f_equal (fun X=>X *> 0inf) _). vm_cast_no_check (eq_refl (rcells Xfar)).
Qed.
(* The gap left at the first death pays for the way to the contact. *)
Lemma death3 : exists g,start3 -[tm]->+ DthAt 0 false g far3 /\ (2*power 2445+p4 980<=Z.of_nat g<=p4 6358)%Z.
Proof.
 unfold start3. rewrite far_word.
 assert (B:(2*power 2445+p4 980<=Z.of_N lin3e23_val2.Fb00_e2-lin3e91_chain.startPrice 0<=p4 6358)%Z).
 { unfold lin3e91_chain.startPrice. cbv zeta. rewrite lin3e35_cst.toll_gen by (apply Nat.leb_le;vm_compute;reflexivity). split;apply Z.leb_le;vm_compute;reflexivity. }
 pose proof (four_pos 980). assert (0<power 2445)%Z by (unfold power;apply Z.pow_pos_nonneg;lia).
 destruct (start_death 0 lin3e23_val2.Fb00_e2 _ (lin3e491_instances.right_finite lin3e93_sweep.K1 3834) ltac:(lia)) as (g & E & Run).
 exists g. split;[exact Run|]. rewrite E. exact B.
Qed.
(* The first ascent of level three crosses its far side with the size 10195. *)
Theorem contact3 : exists dst,start3 -[tm]->+ dst /\ crosses 10195 (ls (leftFrom 3 12 (Lres 0)) (btoks (stripe 3 10 1))) dst.
Proof.
 destruct death3 as (gd & First & Lo & Hi). set (d:=(2*power 2445)%Z) in *.
 assert (Pw:(0<power 2445)%Z) by (unfold power;apply Z.pow_pos_nonneg;lia).
 destruct (regular_ascent 0 far3 d gd (DthAt 0 false gd far3)) as (h & s & n & G & dst & Far & Low & Mass & Run & (Mid & Hold)).
 - change (power 2445<=d)%Z. unfold d. lia.
 - apply (lin3e607_parent.initial_parent 0 gd far3 d);[unfold d;lia| |reflexivity].
   change (S 0+2) with 3.
   change (lin3e197_dash.wide (P0K 3)) with 975.
   pose proof (lin3e216_room.compare_p4 977 980 ltac:(lia)) as Z1. rewrite (fourS 976) in Z1. pose proof (four_pos 976). lia.
 - exists dst. split;[exact (progress_trans _ _ _ _ First Run)|].
   change (d-power 2445<=Z.of_nat h)%Z in Far. unfold d in Far. change (S 0+2) with 3 in Mass,Mid,Hold.
   assert (E:lin3e366_train.sizeD (above 3) (2445-2)=6361) by reflexivity.
   assert (Q:3834+lin3e366_train.sizeD (above 3) (2445-2)=10195) by reflexivity.
   assert (Rear:lin3e365_merge.suffix12 0 far3 h=lin3d25_train.train lin3d28_dd.Short 2445 h far3)
     by exact (f_equal (fun p=>lin3d25_train.train lin3d28_dd.Short p h far3) (eq_refl:lin3e359_end.next_size (P0K 3)=2445)).
   rewrite Rear in Hold. rewrite <-Q. refine (lin3e626_cross.cross_leaf lin3e93_sweep.K1 3834 (above 3) 2445 h _ _ _ dst _ _ _ (lin3e366_join.scalesD 3) Mid Mass Hold).
   + apply Nat.leb_le. reflexivity.
   + rewrite E. unfold lin3e401_scale.far_scale. repeat split;apply Nat.leb_le;reflexivity.
   + split;[lia|]. change (Z.of_nat h<=p4 6358)%Z. lia.
Qed.
End lin3zl3_start.

Module lin3zl3_turn.
Import lin3e227_upper lin3k_phi lin3e299_loose lin3b1_jump lin3e9_inv lin3b2_rle lin3e20_zone lin3e223_place lin3e255_tick lin3e570_row lin3e636_base
 lin3h05_origin lin3e572_start lin3d25_train lin3d28_dd.
Local Open Scope nat_scope.
Lemma loose_word P u T : denZ P (singleton P u) T=train Long (S P) (Z.to_nat (u-tollL P)) (den T 0inf).
Proof.
 unfold singleton,loose,denZ. cbn [runsZ]. rewrite trailRuns_den. cbn [trailR].
 change (runsB P None T) with T. rewrite lin3e20_zone.denA_some,Z_N_nat,train_S. rewrite LpN_eq. replace (N.to_nat (6*N.of_nat (Lp P))) with (6*Lp P) by lia. reflexivity.
Qed.
(* The free state of the root reads only the word that its register and the rear make together. *)
Lemma free_word o m Q R z z' R' c : denZ (upperP (S m+2)) z R=denZ (upperP (S m+2)) z' R' ->
 freeAtO o m R Q z c -> freeAtO o m R' Q z' c.
Proof. unfold freeAtO. intros E. rewrite E. trivial. Qed.
(* Free visits up to the date q, then the shift. *)
Definition freeThen o m q R Q z c :=
 if Q<=?q then freeAtO o m R Q z c else lin3i39_tail.beforeShiftO o m q (denZ (upperP (S m+2)) z R) c.
Theorem flat_then o m q : let k:=S m+2 in let f:=rowIn (root k) (before o k) in
 first_dateO o k<=q -> flatVisits (upperP k) f q (freeAtO o m) -> flatVisits (upperP k) f (S q) (freeThen o m q).
Proof.
 intros k f L Flat R j z c w J At Up. unfold freeThen in *.
 rewrite (proj2 (Nat.leb_le j q) ltac:(lia)) in At. destruct (Nat.eq_dec j q) as [->|N].
 - rewrite (proj2 (Nat.leb_gt (S q) q) ltac:(lia)). unfold f in Up. rewrite lin3root_row.clock in Up by (unfold k;lia).
   exact (lin3i39_tail.shift_first o m R q z c _ w L At (fun X G=>lin3e103_asc.ascV_W _ _ _ _ _ _ (Up X) G R)).
 - rewrite (proj2 (Nat.leb_le (S j) q) ltac:(lia)). exact (Flat R j z c w ltac:(lia) At Up).
Qed.
End lin3zl3_turn.

Module lin3zl3_root.
Import lin3zl3_turn lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e255_tick lin3e570_row lin3e636_base lin3xs4_stop
 lin3h05_origin lin3xt6_route lin3e572_start lin3e93_sweep lin3e368_origin lin3e137_cnt lin3e626_kind lin3e787_stop lin3yb2_site lin3e227_upper
 lin3e451_pairs lin3e96_ind.
Local Open Scope nat_scope.
Local Notation P := (upperP 3).
Lemma sizes : upperP 3=N.to_nat 3912 /\ Pnx (upperP 3)=N.to_nat 15656 /\ lin3e35_kap.PK 3=N.to_nat 976 /\ lin3e35_kap.P0K 3=N.to_nat 487 /\ cntA 0 false=119.
Proof. repeat split. Qed.
(* Its row is entry 0 of the table and pays for nine visits. *)
Local Notation row3 := (lin3e648_mark.inward false 3 0 (le_n _) (le_n _)).
(* These nine visits are free; the tenth is the last turn. *)
Lemma visits3 : flatVisits P (rowIn (root 3) (before false 3)) 10 (freeThen false 0 9) /\
 forall Q D,answers D Q -> forall z,issue P (rowIn (root 3) (before false 3)) D (freeThen false 0 9 Q) (freeThen false 0 9) 2 z.
Proof.
 destruct (lin3root_row.root_serves false 0 9 (lin3e548_count.room_bound false 0 8 ltac:(apply Z.leb_le;reflexivity))) as (Flat & Pay). split.
 - exact (flat_then false 0 9 (Nat.le_0_l _) Flat).
 - intros Q D A z. exact (Pay Q D A 2 z ltac:(lia)).
Qed.
(* The stop of the last turn, visit nine: four crossings. *)
Lemma stop9 : passAt (route_even false 0 eq_refl eq_refl) 9.
Proof.
 apply (lin3yb3_reg.pair_pass false 0 9 true Second).
 - unfold pairsO. cbn [origin]. change (cntA 0 false) with 119. lia.
 - apply (proj2 (stop_price 3 (cpBase false 9) (cpDate false 9) true Second (le_n _) ltac:(apply Z.leb_le;reflexivity))).
   split;[intros _;apply Z.ltb_lt|split;[apply Z.ltb_lt|apply Z.leb_le]];vm_compute;reflexivity.
 - discriminate.
Qed.
(* lia reads numbers of this size only as integers. *)
Lemma nums : (Z.of_nat 10190=10190 /\ Z.of_nat 10195=10195 /\ Z.of_nat 15656=15656 /\ Z.of_nat 9813=9813)%Z.
Proof. repeat split. Qed.
Ltac big := pose proof nums;lia.
Local Notation First := (fun p=>10195<=p<=10195+2).
Local Notation q := (S (Pnx P)).
Lemma guard3 p : First p -> lin3e292_room.separation q p.
Proof. destruct sizes as (_ & E & _). intros L. unfold lin3e292_room.separation. rewrite E. big. Qed.
Local Opaque p4.
Lemma entry3 u W : (p4 10190<=3*(u-tollL P))%Z -> (u-tollL P<=Z.of_nat W)%Z -> (Z.of_nat W<=2048*p4 10195+2)%Z ->
 lin3e614_save.largeEntry P u.
Proof.
 destruct sizes as (E1 & E2 & _). intros Lo Up Hi.
 assert (R:lin3e38_sz.RegSz P) by exact (proj1 (proj1 (proj2 row3))).
 pose proof (proj2 (lin3e297_threshold.costs_positive P R)) as T0. pose proof (lin3e299_loose.toll_room P R) as T1.
 pose proof (lin3e216_room.compare_p4 (P+P+7) 10190 ltac:(big)) as A. rewrite p4plus in A. change (p4 7) with 16384%Z in A.
 pose proof (lin3e216_room.compare_p4 (10195+7) (Pnx P) ltac:(rewrite E2;apply Nat.leb_le;reflexivity)) as B. rewrite p4plus in B. change (p4 7) with 16384%Z in B.
 pose proof (lin3e216_room.compare_p4 (S P) 10195 ltac:(big)) as C. pose proof (four_pos 10195) as Z1. pose proof (four_pos (P+P)) as Z2.
 unfold lin3e614_save.largeEntry. clear E1 E2 R. set (a:=p4 10190) in *. set (b:=p4 10195) in *. set (c:=p4 (Pnx P)) in *. set (d:=p4 (P+P)) in *. set (e:=p4 (S P)) in *.
 clearbody a b c d e. lia.
Qed.
(* Level three from its first placed stripe, and level four up to the tenth
   visit of its contact row. The root is itself the contact row: two visits prepare, visit two
   pays, visits three to eight are free, and visit nine is the last turn. *)
Theorem root3_ten W R src : (2*p4 10190<=Z.of_nat W<=2048*p4 10195+2)%Z -> tailAt First R ->
 src=lin3e494_front.placed 3 12 2 (leftFrom 3 14 (Lres 0)) W (den R 0inf) ->
 exists dst,src -[tm]->+ dst /\ lin3e623_top.tenth false 0 (lin3f49_tail.tailWidth 0) dst.
Proof.
 intros (Wlo & Whi) Tl ->. destruct sizes as (E1 & E2 & _ & K3 & _).
 destruct (lin3i26_late.date_zero false 0 W 10190 (den R 0inf) ltac:(change (upperP (S 0+2)) with P;rewrite E1;apply Nat.leb_le;reflexivity) Wlo
   (ex_intro _ R eq_refl)) as (a & Rt & c0 & Y1 & Y2 & Ew & Go & At0).
 set (u:=(tollL P+Z.of_nat a)%Z). assert (Eu:(u-tollL P=Z.of_nat a)%Z) by (unfold u;lia).
 apply (free_word _ _ _ _ [] (singleton P u) R) in At0;
  [|change (upperP (S 0+2)) with P;rewrite loose_word by (rewrite E1;big);rewrite Eu,Nat2Z.id;exact Ew].
 destruct visits3 as (Flat & Pay).
 destruct (lin3zh2_arm.ten_base (root 3) _ (before false 3) 9 u First R (freeThen false 0 9) c0
   row3 (le_n 9) (lin3f59_rows.plain_prefix 3 0 _ _ _ (le_n _) row3) (entry3 u W ltac:(rewrite Eu;exact Y1) ltac:(rewrite Eu;lia) Whi) guard3 Tl Flat Pay At0)
   as (T & c1 & w & Rear & Run & Site & Hold).
   (* the route leaves the register of width 9813 directly in front of the contact row *)
   pose proof (lin3zh8_top.over_row (D:=P) (lo:=9813+1) (hi:=9813+2) Hold ltac:(rewrite E1;big) ltac:(rewrite E1;big)
     (reaches_weaken _ _ _ _ _ _ (lin3zh8_top.leaves_before true 0 9813) (stop9 _ _ Site))) as Met.
   destruct (lin3zh8_top.next_tenth 0 (9813+1) (9813+2) T c1) as (dst & Move & Ten).
   { change (2*P<=9813+1). rewrite E1. big. }
   { change (9813+2<=13*P). rewrite E1. big. }
   { destruct Rear as (s & p & Suf & p1 & F1 & Near). exists s,p. split;[exact Suf|].
     change (lin3f49_tail.behindRow 3 P p). change (dP (root 3)) with P in Near. unfold lin3f49_tail.behindRow.
     cbv beta in F1. rewrite E1. rewrite E2 in Near. rewrite K3. clear - F1 Near. big. }
   { exact Met. }
   exists dst. exact (conj (progress_trans _ _ _ _ Go (progress_trans _ _ _ _ Run Move)) Ten).
Qed.
(* The whole level, and then level four up to the tenth visit of its contact row. *)
Theorem level4_ten : exists dst,lin3e25_far2.start3 -[tm]->+ dst /\ lin3e623_top.tenth false 0 (lin3f49_tail.tailWidth 0) dst.
Proof.
 destruct lin3zl3_start.contact3 as (c & First & Cross).
 destruct (lin3e607_seed.contact_placed 0 10195 10190 c ltac:(apply Nat.leb_le;reflexivity) ltac:(apply Nat.leb_le;reflexivity) Cross)
   as (W & R & Size & Tl & Open).
 destruct (root3_ten W R _ Size Tl eq_refl) as (dst & Run & Ten).
 exists dst. exact (conj (progress_trans _ _ _ _ First (progress_trans _ _ _ _ Open Run)) Ten).
Qed.
End lin3zl3_root.
