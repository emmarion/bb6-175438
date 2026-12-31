(* The root's return, and the step of a level that is built on it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e270_land_to_land xe2_to_xy4_adic exv_to_exv_dates e242_to_f44_endv b2_to_s3_walk d0_to_e18_cycle e131_to_f79_base
 e221_to_e308_gate e235_to_x75_room e270_to_e615_leaf e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e478_to_e478_gen
 e494_to_h10_route e556_to_i44_tape e573_to_e601_four e623_to_w03_size e764_to_ya6_gone e768_to_ya5_kstop f57_to_xw7_clock f80_to_zh8_top
 xy2_to_xz1_pass.
From L3 Require lin3e221_loop lin3h94_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3root_stop.
(* The root returns as an ordinary row.
   Its stop C is a date of the row root k over `before o k`, with the
   ordinary marker C/2. This row is the entry 0 of the table of the level,
   and lin3xy2_rows.choose decides its turn at C as for every entry: a
   price at the toll keeps the slot, any other price leaves a readable slot.
   The stops read the same row, at its date j. Nothing depends on the origin o or on whether
   the slot was kept or replaced. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e221_loop lin3e223_place lin3e255_tick lin3e565_tail lin3e570_row lin3e636_base lin3xs4_stop
 lin3h05_origin lin3xt6_route.
Local Notation atDate := lin3xy0_link.atDate.
Local Notation limit := lin3e714_train.limit.
(* From the tenth visit of the contact row over that row. The root is
   the entry 0 of the table and its last turn q sets its deadline, so the
   induction over the table (lin3xz1_pass.tower) ends here: the machine
   has walked through all entries. The root then takes the turn q from the
   free row, and the route reads the register out of it, at the date q or
   one turn later. The register crosses the root, the n rows and the
   contact row. Its height is known up to the credit that the rows did not
   spend. This holds for every kind of level, and at level four, where n is
   zero. *)
Theorem over_contact c o n (RT:Route c o (S n)) j Tail src :
 let k:=level n in let P:=upperP k in let T:=lin3e38_lvl.PL k (2+n) in
 let q:=lin3e699_guard.lastTurnO o k in let C:=lin3e653_start.stopAt o k q 0 in let w:=widthAt RT j in
 let least:=w+(S j-C)*(P+3)+C/2 in
 let most:=w+((S j-C)*(P+3)+C/2+3*P+10)+(thirdLength C*(Pnx P+4)-10*(T+4)) in
 finalVisit o n q j -> T+P+7<=w -> 3*T+2*P+8<=2*least -> most+9<=limit P -> most+5<=13*T ->
 lin3e623_top.tenth o n Tail src ->
 exists R,lin3e626_kind.tailAt Tail R /\ reaches c (S n) (lin3zh8_top.past c T least (most+5)) (den R) src.
Proof.
 intros k P T q C w least most (Date & Fee & Pass) Lo Up2 Hi Most (R & u & Rows & Hold & Tl).
 assert (E:k=n+4) by (unfold k,level;lia).
 assert (K:4<=k) by lia. assert (K3:3<=k) by exact (Nat.lt_le_incl _ _ K). set (d:=root k) in *. set (r:=before o k) in *. set (h:=thirdLength C) in *.
 (* the table of the level *)
 destruct (lin3xw9_base.root_dates o k K) as (Late0 & _). fold q in Late0.
 pose proof (lin3xw7_top.root_tied o k K) as Tie. fold q C in Tie. pose proof (proj1 (lin3e653_start.stop_spec o k q 0) : C<=q) as Late.
 destruct (lin3xw7_top.calendar o k q K Late0) as (_ & Day & _). specialize (Day 0 ltac:(lia)). fold C in Day.
 pose proof (lin3xw7_clock.date_low _ _ _ Day K) as C49.
 destruct (lin3xz1_pass.tower o k (S n) q K ltac:(lia) Late0 c n 0 eq_refl Tie) as (a & S0 & F & X & gr & Cut & Law & Walk & Price & Back).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA.
 assert (P9:N.to_nat 976<=P) by exact (proj1 (proj1 RA)). assert (P128:128<=P) by (clear - P9;lia). assert (C9:9<=C) by (clear - C49;lia).
 change (lin3e653_start.dueAt o k q 0) with q in Cut,Walk. fold C in Law,Walk.
 pose proof (fun t J=>lin3xy0_link.slot_turns d r C a S0 F t Law J) as Turns.
 pose proof (lin3e699_close.root_walker o n) as RW. cbv zeta in RW. fold k q in RW.
 destruct (Walk (freeAtO o (S n)) R u src (conj (lin3e666_tail.free_flexible o (S n)) RW) Rows) as (mid & Up & End & _).
 clear Walk.
 (* its last turn, the stop, and the reading *)
 pose proof (Turns q Cut (X (runsZ T u R))) as Act.
 change (rowIn d r q) with (rowIn (root k) (before o k) q) in Act. rewrite (lin3root_row.clock o k K3) in Act.
 destruct (lin3i39_tail.shift_first o (S n) _ q [] mid _ []
   ltac:(pose proof (lin3h70_root.origin_age o k K) as Age;clear - Age Late0;change (S (S n)+2) with k;lia) End Act) as (site & Go & Sh).
 (* the row at the date j, one turn later when the visit asks for it *)
 assert (Turn:turned o (S n) q j (atDate d r C a S0 (S q) (X (runsZ T u R))) (atDate d r C a S0 (S j) (X (runsZ T u R)))).
 { unfold turned. destruct (Nat.eqb_spec j q) as [->|N];[reflexivity|]. rewrite <-(lin3root_row.clock o k K3).
   replace j with (S q) by (clear - Date N;lia). exact (Turns (S q) ltac:(clear - Cut;lia) (X (runsZ T u R))). }
 destruct (Back (F lin3f27_link.FE)) as (fo & Rd).
 pose proof (lin3i48_shape.lift_price k n) as Top. fold P T in Top.
 pose proof (lin3i49_form.lift_le n (Pnx P)) as Rise. rewrite Top in Rise.
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(clear;unfold Pnx;lia)) as LM.
 change (dP (lin3xw4_res.tier k 1)) with (Pnx P) in Price,Rd. change (dP (lin3xw4_res.tier k (S n))) with T in Price.
 change (lin3e653_start.dueAt o k q 1) with (thirdLength (lin3e653_start.stopAt o k q 0)) in Price. fold C h in Price.
 unfold most in Hi.
 assert (Tn:(S j-C)*(P+3)=(j-C)*(P+3)+(P+3)) by (replace (S j-C) with (S (j-C)) by (clear - Date Late;lia);ring).
 replace j with (S j-1) in Fee by (rewrite Nat.sub_succ;apply Nat.sub_0_r).
 assert (Read:forall s1,leavesAt c (S n) w s1 -> lin3f79_base.reads_to s1 (den (atDate d r C a S0 (S j) (X (runsZ T u R))) 0inf)
   (den (runsZ T u R) 0inf) (lin3zh8_top.before c T least (most+5))).
 { intros s1 L1. apply lin3zh8_top.leaves_before in L1. destruct L1 as (fr & v & V1 & L1). pose proof (Nat.le_0_l ((S j-S C)*(P+3))) as N0.
   destruct (lin3xy0_link.read_row d r C a S0 F (S j) c fr v s1 Law C9 ltac:(clear - Cut Date;lia) P128
     Fee ltac:(change (dP d) with P;pose proof (Nat.Div0.mul_div_le P 8) as P8;clear - Lo Rise N0 V1 P8;lia)
     ltac:(change (dP d) with P;clear - Hi V1;lia) L1) as (o1 & l1 & e1 & y1 & R1 & A1 & Y & D1).
   change (dP d) with P in *.
   destruct (Rd y1 e1 ltac:(rewrite Top;pose proof (Nat.Div0.mul_div_le T 8) as T8;clear - Up2 Lo Y Tn V1 T8;unfold least in Up2;lia)
     ltac:(clear - Hi Y LM Price V1;lia) A1) as (o2 & l2 & e2 & y2 & R2 & A2 & W2 & D2).
   rewrite Top in A2.
   assert (Y3:least<=y2<=most+5).
   { unfold least,most,Pnx in *. clear - Y W2 Tn Price V1. lia. }
   do 3 eexists. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ R1 R2)|].
   split;[rewrite D1,D2;reflexivity|exists fo,y2;exact (conj Y3 A2)]. }
 exists R. split;[exact Tl|].
 refine (reaches_after _ _ _ _ _ _ (evstep_trans _ _ _ _ Up (progress_evstep _ _ _ Go)) _).
 exact (lin3zh8_top.over_row (D:=T) (lo:=least) (hi:=most+5) Hold ltac:(clear - Up2;lia) Most (reaches_step _ _ _ _ _ _ _ Read (Pass c RT _ _ site Turn Sh))).
Qed.
End lin3root_stop.
