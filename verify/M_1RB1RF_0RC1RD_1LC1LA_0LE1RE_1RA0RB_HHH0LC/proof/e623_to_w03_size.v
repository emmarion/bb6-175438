(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e112_to_e216_room e137_to_e293_walk e197_to_e356_size e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e306_to_e534_residue
 e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e407_to_e490_ten e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen
 e488_to_e607_rise e495_to_e498_short e540_to_e559_prefix e556_to_i44_tape e572_to_e595_depth e573_to_e601_four e602_to_zl4_start e619_band_to_band
 e687_to_i18_cap e724_to_xv5_poly e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept.
From L3 Require lin3i04_start.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e763_chain.
Import lin3e565_seed lin3e572_depth lin3e572_real lin3e578_four lin3e583_block lin3e584_row lin3e584_plan lin3e617_path lin3e650_root lin3e686_chain
 lin3e688_lift.
Fixpoint leaders k z : chain :=
 match z with
 | 0=>[(lin3e572_depth.desc (secondData k 0),lin3e572_depth.base (secondData k 0));
       (lin3e572_depth.desc (thirdData k 0),lin3e572_depth.base (thirdData k 0))]
 | S b=>leaders k b++[(profile k b,amount k b)]
 end.
(* The visit limits x,y do not enter the row descriptors or their balances. *)
Lemma prefix_leaders k x y i :
 prefix (prependRows k x (fundedPlan k y)) (S (S i))=leaders k i.
Proof.
 induction i as [|i IH];[reflexivity|].
 change (prefix (prependRows k x (fundedPlan k y)) (S (S i)) ++ [(profile k i,amount k i)] =
   leaders k i ++ [(profile k i,amount k i)]).
 rewrite IH. reflexivity.
Qed.

Lemma due_tail D d r j :
 due D (thirdDate j) -> (forall i,i<=j -> routePaid d r i) ->
 due (D++[(d,r)]) j.
Proof.
 induction D as [|[v w] D IH];intros H L.
 - exact (conj L I).
 - cbn [app due]. rewrite clock_snoc. exact (conj (proj1 H) (IH (proj2 H) L)).
Qed.
End lin3e763_chain.

Module lin3e623_top.
(* The last link pays for the call and for the return. Its numerical data
   can be read at a larger height J. The observed prefix itself only runs at I. *)
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e93_sweep lin3e521_scale lin3e537_cross lin3e540_blocks lin3e566_weight lin3e570_ready lin3e570_row
 lin3e570_slots lin3e572_depth lin3e572_start lin3e583_block lin3e583_depth lin3e583_four lin3e583_pass lin3e614_save lin3e615_leaf lin3e619_guard
 lin3e619_band lin3e623_chain lin3e623_lift.
Definition delivery a v := sentAt (desc a) (base a) 5 (N.of_nat v).
Definition paid_input d g u := shortInterval (dP d) (g 0) u /\ lin3e261_birth.seedRoom d u.

Lemma last_call a b I J v :
 let d:=desc a in let f:=desc b in let g:=rowIn f (base b) in let P:=dP d in
 routeLink J a b -> 10<=limit b -> RegA (dP f) -> LvD f ->
 lin3e537_cross.loneAdmission f (base b) -> routeFrom a I v ->
 (forall y,wideCredit P y -> (Z.of_nat y<=p4 (Pnx (Pnx P)))%Z -> paid_input f g (delivery a y)) /\
 callPlan (dP f) g (delivery a) a v 4 (dbHeight P (height a)) (height b) [(d,base a)] P.
Proof.
 destruct a as [d r n p], b as [f s m q].
 cbv beta iota zeta delta [routeLink routeGuard routeFrom desc base limit height].
 intros ((Price & L & K) & Base & H & Reg & Sp & _ & F & Ini & Pay & Limit & _) M R Valid Lone [N _].
 subst s q.
 assert (Clk:rowIn f (lin3e572_step.nextBase d r)=childClock d r).
 { unfold rowIn,childClock,childTerm,lin3e572_step.nextBase. rewrite L,K. reflexivity. }
 change (lin3e537_cross.loneAdmission f (rowIn f (lin3e572_step.nextBase d r) 0)) in Lone.
 rewrite Clk in Lone |- *. split.
 - intros y Credit Cap.
   exact (transfer_short d r 0 y f Reg Credit Cap (Pay 0 ltac:(lia)) Price R Valid _ Lone).
 - assert (U:5<=dP d) by (pose proof (proj1 (proj1 Reg));lia).
   assert (Paid:forall h,h<=3 -> routePaid d r h) by (intros h A;apply Pay;lia).
   destruct (row_contact d r p v Reg Sp F N) as (u & Y & A & Q).
   destruct (route_first d r p u U Reg Sp Ini Y Q) as (z & w & W & D & V & O & Nonempty & T).
   unfold lin3e565_seed.thirdDate in Limit.
   split;[change (5<=n);lia|]. split;[change (49<=n);lia|].
   split;[split;[intros i L0;apply Pay;change (i<=10) in L0;lia|exact Logic.I]|].
   exists z,w. split.
   + exact (route_include _ _ _ _ _ _ _ _ _ _
       (row_join (dP d) (rowIn d r) 0 1 3 _ _ _ _ _ _ _ _ _ A W)).
   + split;[exact V|]. split;[exact Nonempty|]. intros y Credit.
     exact (first_caller d r y f _ Reg Price R Lone Paid Credit
       (paid_slots d r z w y Reg (route_lv d r 0 (Paid 0 ltac:(lia))) Credit D O T)).
Qed.
End lin3e623_top.

Module lin3zh0_arrive.
(* From a measured train to the merged row. At depth i the parent is the third row for i=0
   and profile k z for i=S z. The contact row is always profile k i. *)
Import lin3e570_row lin3e572_depth lin3e521_scale lin3e573_guard lin3e686_chain lin3e599_lift lin3e578_four lin3e546_gate lin3e596_reserve lin3e602_seed
 lin3e615_root lin3e623_root lin3e688_lift lin3r_round lin3e605_split lin3e223_place lin3e540_touch lin3e401_scale lin3e525_relay lin3e582_flow lin3e602_drive
 lin3e615_cross lin3e525_depth lin3e540_entry lin3e548_count lin3e606_run lin3e227_start lin3e525_bridge lin3e687_row lin3e20_zone lin3e476_step lin3e42_fast
 lin3e213_train lin3e214_end lin3e216_room lin3e614_save lin3e618_range lin3e687_plan lin3e93_sweep lin3r_rules lin3e221_loop lin3e584_plan lin3e612_all
 lin3e615_edit lin3e91_chain lin3b2_rle lin3e687_range lin3e621_exit lin3e550_first lin3e623_resume lin3e617_path lin3e617_lift lin3e614_seed lin3e41_tow
 lin3e584_row lin3e763_chain lin3e597_cut.
Local Opaque lin3e35_kap.P0K dbAt freeAt exitRear atDate p4 paidRows.
Definition d6 k := lin3e41_fin.d4K k 0 0 0.
Definition p6 k := lin3e521_scale.dbHeight (dP (d6 k)) (lin3e564_request.riseHeight k).
Definition e6 k := lin3e573_guard.nextHeight k.
Lemma prices6 k : p6 k=lin3e564_request.riseHeight k+2*dP (d6 k)+5 /\ e6 k=p6 k+4*dP (d6 k)+12.
Proof.
 pose proof (lin3e596_reserve.successive_height (dP (d6 k)) (lin3e564_request.riseHeight k)) as E.
 change (e6 k=lin3e564_request.riseHeight k+6*dP (d6 k)+17) in E. unfold p6,lin3e521_scale.dbHeight,lin3e371_end.endHeight,lin3e20_zone.PEof. lia.
Qed.
Lemma size6 k : dP (d6 k)=4*lin3e514_deficit.upstairs k+8.
Proof. change (dP (d6 k)) with (Pnx (lin3e514_deficit.upstairs k)). unfold Pnx. lia. Qed.
Section All. Context {ic:Far}.
Definition parentP k i := lin3e38_lvl.PL k (3+i).
Definition lower k i := match i with 0=>p6 k | S z=>dbAt k z end.
Definition ask i := Nat.iter (S i) parentDate 4.
Definition touch i := lin3e549_bounds.callDate (ask i).
Definition clock k i := rowIn (profile k i) (amount k i).
Definition fits k i bare q gd := lower k i+3<=reserve_at bare q /\ q<=sizeLimit bare (altitude k i) /\ (Z.of_nat gd<=p4 (altitude k i-3))%Z.

(* At every depth the width of the parent determines both prices. *)
Lemma parent_height k i : altitude k i=lower k i+4*parentP k i+12.
Proof.
 destruct i as [|z];[exact (proj2 (prices6 k))|exact (proj2 (touch_prices k z))].
Qed.
Lemma lower_price k i : lower k i+3*lin3e35_kap.P0K k+3=dP (profile k i)+i.
Proof.
 pose proof (parent_height k i). destruct (contact_price k i) as [A B].
 unfold parentP in H. unfold Pnx in A. lia.
Qed.
Lemma lower_floor k i : 100*lin3e35_kap.P0K k+200<=lower k i.
Proof.
 pose proof (lower_price k i). pose proof (parent_floor k i).
 pose proof (proj1 (contact_price k i)) as A. unfold Pnx in A. lia.
Qed.

Lemma paid_band k i bare q gd v :
 let P:=parentP k i in let e:=altitude k i in
 6+i<=k -> fits k i bare q gd -> exitBand q e v ->
 wideCredit P v /\ (Z.of_nat v<=p4 (Pnx (Pnx P)))%Z.
Proof.
 intros P e K (A & B & _) [Lo Hi].
 pose proof (parent_height k i) as H. fold P e in H. fold e in B.
 pose proof (lower_price k i). pose proof (lower_floor k i).
 pose proof (proj1 (contact_price k i)) as D. fold (parentP k i) in D. fold P in D. unfold Pnx in D.
 assert (L:k<=lin3e35_kap.P0K k).
 { pose proof (lin3e92_crossz.lK_lin k ltac:(lia)).
   change (k<=N.to_nat (23*lin3e35_kap.lK k+4)). lia. }
 unfold reserve_at in A. unfold sizeLimit in B. split.
 - eapply Z.le_trans;[|exact Lo]. apply compare_p4. unfold Pnx,PEof. destruct bare;lia.
 - eapply Z.le_trans with (p4 (q+e+5)).
   + rewrite p4plus. change (p4 5) with 1024%Z. pose proof (four_pos (q+e)). lia.
   + apply compare_p4. unfold Pnx. destruct bare;lia.
Qed.
Definition entrance n bare q gd rho i src :=
 let k:=level n in 6+i<=k /\
 lin3e358_entry.room_after n gd (3*p4 (reserve_at bare q))%Z /\
 src=lin3e96_ind.DthAt (S n) (Fb1R (S n)) false gd (right_at bare q) /\ rho=gd mod 4 /\ fits k i bare q gd.
Theorem opening n bare q gd rho i src : entrance n bare q gd rho i src ->
 exists f j c,f<=gd /\ f mod 4=rho /\ src -[tm]->+ c /\ lin3e602_seed.measuredSeed n bare q f j c.
Proof.
 intros (N & Room & Start & -> & Bound & _).
 assert (Fit:lin3e371_drain.throughD (level n) (lin3e366_join.depthD (level n))+3<=reserve_at bare q).
 { pose proof (lower_floor (level n) i). pose proof (lin3e371_tower.tower_formula (level n)) as T.
   unfold lin3e359_end.next_size,lin3e359_end.end_size,lin3e209_supply.tsize in T. lia. }
 assert (K:6<=level n) by lia.
 destruct (lin3e473_tower.enough_depth _ _ Fit) as (B & T).
 destruct (lin3e368_regular.budget_start _ _ B) as (A & F).
 pose proof (lin3e607_parent.initial_parent (S n) (Fb1R (S n)) gd (right_at bare q) _
   (Z.of_nat gd,(Z.of_nat gd mod 4)%Z) src A Room (conj (Z.le_refl _) eq_refl) Start) as P.
 destruct (lin3e607_seed.window_seed n src bare q _ (lin3r_rules.le_4_6 _ K) B T P) as (f & j & c & L & _ & R).
 exists f,j,c. destruct L as [U1 V1]. split;[exact (proj2 (Nat2Z.inj_le _ _) U1)|].
 split;[|exact R]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. exact V1.
Qed.
Theorem route i n bare j f Q z w c :
 let k:=level n in let p:=lower k i in let e:=altitude k i in
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat f<=p4 (e-3))%Z -> p+3<=reserve_at bare j ->
 measured n (Fb1R (S n)) bare j f Q true p z c ->
 routeAt (upperP k) (atDate k Q) true p z false e w ->
 exists R v last,snd (exitRear bare j e (f mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k p e Room Min Size Top P (Money & R & Eq & Free) V.
 destruct (open_plan _ _ _ _ _ _ V) as (d & ds & row & ss & D & Short & Scale & Z0 & E & W).
 rewrite Z0 in Free. rewrite E in Size,Top. rewrite drop_height in Top.
 rewrite E,W.
 exact (lin3e626_cross.cross_closed n bare j Q p f c d ds row ss R Room Min Size
          (conj (lin3e599_cross.cross_budget _ _ _ P Money) Top) D Short Scale Eq Free).
Qed.
Import lin3e572_depth lin3e623_top.
Theorem plan n bare u f j c i :
 let k:=level n in let P:=parentP k i in let d:=profile k i in let g:=clock k i in
 6+i<=k -> measuredSeed n bare u f j c -> lower k i+3<=reserve_at bare u ->
 exists x send,firstPrice k x /\ clockAt (leaders k i) 10<=x /\ due (leaders k i) 10 /\
 (forall v,wideCredit P v -> (Z.of_nat v<=p4 (Pnx (Pnx P)))%Z -> paid_input d g (send v)) /\
 rootLimit k (touch i) /\
 plans k j (ask i) (lower k i) (altitude k i) (resumesThree (dP d) g send k (ask i) (leaders k i) P).
Proof.
 intros k P d g K A H. set (I:=reserve_at bare u) in *.
 assert (First:jump_at k+3<=I).
 { pose proof (lower_floor k i). pose proof (lin3e373_cost.jump_formula k) as J. fold (jump_at k) in J.
   unfold lin3e359_end.next_size,lin3e359_end.end_size,lin3e209_supply.tsize in J. lia. }
 destruct (seed_origin n bare u f j c ltac:(fold k;lia) First A) as (O & B & x & X & R).
 fold k I in X,R. destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
 set (rows:=prependRows k x (fundedPlan k y)).
 set (a:=rows (S i)).
 pose proof (combined_links k x y ltac:(lia) X Y) as Links.
 assert (Shape:dP (desc a)=P /\ dbHeight (dP (desc a)) (height a)=lower k i)
   by (unfold a,rows,P;destruct i;split;reflexivity).
 assert (Height:height a+3<=I).
 { rewrite <-(proj2 Shape) in H. unfold dbHeight,lin3e371_end.endHeight,PEof in H. lia. }
 destruct (stack_projection (dP d) g (delivery a) I rows (S i) _
   (fun t T=>Links t ltac:(lia) I) Height R) as (v & V & Lift).
 pose proof (Links (S i) ltac:(lia) _ (le_n _)) as Next.
 assert (Room:10<=limit (fundedPlan k y i)).
 { destruct i as [|z].
   - exact (Nat.le_trans _ _ _ (lin3e642_pay.left_enough (k-6))
       (proj2 (lin3e641_early.third_room6 k (k-6) x y ltac:(lia) X Y))).
   - exact (lin3e642_pay.left_enough (k-6-S z)). }
 destruct (lin3e648_wide.profiles k i ltac:(lia) ltac:(lia)) as (Valid & Reg & _).
 destruct (last_call a (fundedPlan k y i) I _ v Next Room Reg Valid
    (proj1 (lin3zh2_arm.first_ten k i K)) V) as (Paid & Call).
 pose proof (Lift _ _ _ _ _ Call) as Q.
 replace (prefix rows (S i) ++ [(desc a,base a)]) with (leaders k i) in Q
   by (symmetry;exact (prefix_leaders k x y i)).
 rewrite (proj2 Shape),(proj1 Shape) in Q. rewrite (proj1 Shape) in Paid.
 exists x,(delivery a). split;[exact X|]. split;[exact (proj1 (proj2 Q))|].
 split;[exact (proj1 (proj2 (proj2 Q)))|]. split;[exact Paid|].
 exact (prepare_three _ _ _ k j x (ask i) _ _ _ _ ltac:(lia) X O B Q).
Qed.

Lemma limits k i bare q gd : fits k i bare q gd -> 64<=q-2 /\ far_scale (altitude k i) (farSize bare q).
Proof.
 intros (A & B & _).
 pose proof (parent_height k i). pose proof (lower_floor k i). pose proof (lower_price k i).
 pose proof (proj1 (contact_price k i)) as D. unfold Pnx in D. unfold parentP in H.
 unfold reserve_at in A. unfold sizeLimit in B. unfold far_scale,farSize. destruct bare;repeat split;lia.
Qed.

Definition merged_input n bare q rho i dst :=
 let k:=level n in let d:=profile k i in let g:=clock k i in
 let ds:=leaders k i in exists R u x, snd (exitRear bare q (altitude k i) rho)=den R 0inf /\
 firstPrice k x /\ due ds 10 /\ clockAt ds 10<=x /\
 paid_input d g u /\
 lin3e617_lift.pending n (Fb1R (S n)) R ds (dP d) g 1 (merged (dP d) (g 0) u) dst.
Theorem merge n bare q gd rho i src : entrance n bare q gd rho i src ->
 exists dst,src -[tm]->+ dst /\ merged_input n bare q rho i dst.
Proof.
 intro A. set (k:=level n). pose proof A as (Li & _ & _ & _ & D). fold k in D,Li. destruct (limits k i bare q gd D) as [Min Size].
 pose proof D as [H [_ Cap]].
 assert (K:6<=k) by lia.
 destruct (opening _ _ _ _ _ _ _ A) as (f & j & c & U & M & P & Seed).
 destruct (plan n bare q f j c i Li Seed H) as (x & send & X & Hours & Due & Paid & Bound & z & w & T & V & G).
 pose proof (proj2 (ceiling_count n (touch i) ltac:(fold k;lia) Bound)) as Room.
 set (p:=lower k i) in *. set (e:=altitude k i) in *.
 destruct (marked_run n (Fb1R (S n)) bare q f 0 (touch i) true (firstHeight k) (zStart k j)
    true p z c (fun _=>earlier_room n (0+touch i-1) (S (touch i)) ltac:(lia) Room) H T (proj2 Seed))
    as (b & s & B & Digit & Run & Money).
 assert (Top:(Z.of_nat b<=p4 (e-3))%Z) by
    exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) (Nat.le_trans _ _ _ B U)) Cap).
 destruct (route i n bare q b (touch i) z w s
    (earlier_room n _ _ (Nat.le_succ_diag_r _) Room) Min Size Top H Money V)
    as (R & v & last & F & Y & Path & Free).
 destruct (paid_band k i bare q gd v Li D Y) as [Credit Price].
 destruct (G v Credit) as [Rest Calls].
 assert (Launch:S (touch i)=lin3e551_gap.launch (S (ask i))).
 { change (S (lin3e549_bounds.callDate (ask i))=lin3e551_gap.launch (S (ask i))).
   unfold lin3e549_bounds.callDate,lin3e551_gap.launch. lia. }
 rewrite Launch in Free.
 destruct (resume_three n (Fb1R (S n)) R _ _ _ (leaders k i) (S (ask i)) x (paidRows v w) last
   (lin3r_rules.le_4_6 _ K) (lin3e595_calls.calls_from_price _ _ X ltac:(lia)) Hours Rest Calls Free) as (dst & Return & Pending).
 exists dst. split.
 - exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Run)
    (progress_trans _ _ _ _ Path Return)).
 - rewrite Digit,M in F. exists R,(send v),x.
   exact (conj F (conj X (conj Due (conj Hours (conj (Paid v Credit Price) Pending))))).
Qed.
End All.
End lin3zh0_arrive.

Module lin3zh3_start.
(* The same arm and payment for contact at depth i=0 or i=S z, on either far side. *)
Import lin3e221_loop lin3e584_plan lin3e615_edit lin3e623_detail lin3e617_path lin3e584_row lin3r_rules lin3e626_kind lin3e42_fast lin3e638_origin
 lin3e762_size lin3e630_paid lin3e638_slots lin3zh0_arrive lin3e619_join lin3e763_chain lin3e550_first.
Local Opaque altitude amount profile paidRows.
Section All. Context {ic:lin3e476_step.Far}.
Definition paid n bare q rho i dst :=
 let k:=level n in let s:=nextKind (Swept bare) rho in let p:=nextSize (Swept bare) q (altitude k i) rho in
 let D:=leaders k i in exists x digit,firstPrice k x /\ clockAt D 10<=x /\ due D 10 /\
 postShort n D (profile k i) (amount k i) s p digit (k-1) dst.
Theorem reach n bare q gd rho i src : entrance n bare q gd rho i src ->
 exists dst,src -[tm]->+ dst /\ paid n bare q rho i dst.
Proof.
 intro A. pose proof A as (Li & _ & _ & _ & G). set (k:=level n) in *. assert (K:6<=k) by lia.
 destruct (merge n bare q gd rho i src A)
   as (s & Run & R & token & x & Rear & X & Due & H & (Gap & Seed) & Pending).
 fold k in Rear,X,Gap,Due,H,Pending. set (D:=leaders k i) in *.
 set (d:=profile k i) in *. set (g:=clock k i) in *. set (p:=lin3e570_row.rowPrice d (amount k i) 2).
 destruct (proj2 (proj2 (lin3zh2_arm.first_ten k i Li)) token Seed) as [Armed Hit].
 pose proof (proj1 (lin3e686_room.reserve_space k i ltac:(lia) ltac:(lia))) as Space.
 rewrite swept_transition in Rear.
 pose proof (shifted_budget k i bare q rho ltac:(lia) (proj1 (proj2 G))) as Size.
 pose proof (proj1 (lin3e762_edge.both_regular k i ltac:(lia))) as Reg. fold d in Reg.
 destruct (detailed_request n R D d g token
    s x (altitude k i) p _ _ (lin3r_rules.le_4_6 _ K) (lin3e595_calls.calls_from_price _ _ X ltac:(lia))
    (Nat.le_trans _ _ _ (earlier_clock D 3 10 ltac:(lia)) H) Pending (paid_prefix D 3 10 ltac:(lia) Due) Armed Gap Hit Space (proj1 Size) Rear)
   as (row & digit & Rt & u & dst & Dig & Low & Tail & Pay & Path & End & O & N & T).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Path)|].
 unfold paid. fold k. exists x,digit. split;[exact X|]. split;[exact H|]. split;[exact Due|].
 unfold postShort. replace (S (k-1)) with k by lia. split;[exact Size|]. split;[exact Low|].
 exists Rt,u,(paidRows u row). split;[exact Tail|]. split;[exact Pay|].
 split;[|exact End].
 pose proof (armed_present _ (amount k i) _ _ Armed) as Z0.
 exact (after_payment _ _ 3 _ row u _ Reg (proj1 (proj1 (proj1 (proj2 (proj2 Armed))))) eq_refl Z0 O T Pay).
Qed.
End All.
End lin3zh3_start.

Module lin3f47_edge.
Import lin3e41_tow lin3e221_loop lin3e570_row lin3e584_row lin3e584_plan lin3e42_fast lin3e550_first lin3e636_base lin3e640_stop lin3r_rules lin3e20_zone
 lin3b2_rle lin3e762_edge lin3e617_path lin3e763_chain lin3e628_ratio lin3e638_origin lin3e626_kind lin3e738_exact lin3zh0_arrive lin3zh3_start.
Local Opaque firstPrice amount altitude profile dP Pnx.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem initial_row_v n D d r s p rho b c x :
 let k:=level n in let P:=dP d in let A:=clockState n D P (rowIn d r) in
 6<=k -> firstPrice k x -> clockAt D 10<=x -> due D 10 ->
 RegA P -> RegA (Pnx P) -> lastPrices d r 3 ->
 postShort n D d r s p rho b c ->
 exists v R dst w,payBand p (S (Pnx P)) v /\
 suffix (nextKind s rho) (nextSize s p (S (Pnx P)) rho)=den R 0inf /\
 c -[tm]->+ dst /\ A R 10 w dst /\ atTen d r 3 v w /\ exactTen d r 3 w.
Proof.
 intros k P A K X L U G RC F (Size & Digit & R & v & t & Tail & Pay & Empty & Start).
 pose proof (proj1 Size) as St.
 pose proof (lin3e674_clock.walking_clock n D P (rowIn d r) 10 x K X L U) as Walk.
 pose proof (lin3i36_visit.flat_of_walking _ _ _ _ 10 (le_n _) Walk) as Flat.
 destruct (saved_block d r 3 p R v t c A G RC ltac:(lia) eq_refl (proj1 (proj2 St))
    (proj1 (proj2 (proj2 St))) Pay F Empty Flat Start) as (dst & w & Move & End & Out & Ex).
 exists v,R,dst,w. exact (conj Pay (conj Tail (conj Move (conj End (conj Out Ex))))).
Qed.
Definition fullAt k i w :=
 let d:=profile k i in let r:=amount k i in let q:=S (Pnx (dP d)) in
 exists s p v,stableSize s p q /\ payBand p q v /\ atTen d r 3 v w /\ exactTen d r 3 w /\ lastPrices d r 3.
Definition contactTen s p n i dst :=
 let k:=level n in let d:=profile k i in let r:=amount k i in let q:=S (Pnx (dP d)) in
 exists rho v R w,rho<4 /\ payBand p q v /\ suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 clockState n (leaders k i) (dP d) (rowIn d r) R 10 w dst /\ atTen d r 3 v w /\ stableSize s p q /\ exactTen d r 3 w /\ lastPrices d r 3.
Theorem contact n t u g r i src :
 let k:=level n in k=i+6 -> entrance n t u g r i src ->
 exists dst,src -[tm]->+ dst /\ contactTen (nextKind (Swept t) r) (nextSize (Swept t) u (altitude k i) r) n i dst.
Proof.
 intros k E A.
 pose proof (proj1 (proj2 (lin3zh2_arm.first_ten k i ltac:(lia)))) as F.
 destruct (reach n t u g r i src A) as (c & Run & x & digit & X & H & U & Post).
 pose proof Post as (Size & Low & _).
 destruct (both_regular k i ltac:(lia)) as [G RC].
 destruct (initial_row_v n (leaders k i) (profile k i) (amount k i) _ _ digit (k-1) c x ltac:(fold k;lia) X H U G RC F Post)
  as (v1 & R1 & dst & w1 & Band & Sf & Move & End & Ten & Ex).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Move)|]. exists digit,v1,R1,w1.
 exact (conj Low (conj Band (conj Sf (conj End (conj Ten (conj (proj1 Size) (conj Ex F))))))).
Qed.
End Far.
End lin3f47_edge.

Module lin3v05_band.
Import lin3e20_zone lin3e41_tow lin3e35_kap.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Notation profile := lin3e584_row.profile.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque P0K lin3e584_plan.altitude lin3e687_row.dbAt.
Lemma top_scale k z : dP (profile k (S z))=4*dP (profile k z)+8.
Proof. reflexivity. Qed.
Lemma alt_closed k z : altitude k (S z)+3*P0K k=2*dP (profile k (S z))+z+2.
Proof. rewrite lin3e684_depth.price_at. pose proof (lin3e684_depth.altitude_line k (S z)). lia. Qed.
Lemma alt_here k z : altitude k z+3*P0K k=2*dP (profile k z)+z+1.
Proof. rewrite lin3e684_depth.price_at. exact (lin3e684_depth.altitude_line k z). Qed.
Lemma db_closed k z : dbAt k z+3*P0K k+2=dP (profile k (S z))+z.
Proof.
 destruct (lin3e687_plan.touch_prices k z) as [A B].
 pose proof (alt_here k z). pose proof (top_scale k z). lia.
Qed.
Lemma pk_next k : 1<=k -> PK (S k)=4*PK k+16.
Proof. intro K. unfold PK. rewrite (lin3e212_short.next_scale k K). lia. Qed.
Lemma scale_up k i : 1<=k -> PL (S k) i=PL k (S i)+8*4^i.
Proof.
 intro K. induction i as [|i IH].
 - cbn [PL Nat.pow]. unfold Pnx. rewrite (pk_next k K). lia.
 - change (PL (S k) (S i)) with (Pnx (PL (S k) i)). rewrite IH. change (PL k (S (S i))) with (Pnx (PL k (S i))).
   unfold Pnx. rewrite Nat.pow_succ_r'. lia.
Qed.
Lemma p0_pow k : 1<=k -> 3*P0K k+11=23*4^k.
Proof.
 intro K. induction K as [|k K IH].
 - vm_compute. reflexivity.
 - rewrite (lin3e212_short.next_scale k K),Nat.pow_succ_r'. lia.
Qed.
Lemma top_price k i : k=i+6 ->
 let T:=dP (profile k i) in let F:=4^(4+i) in
 368*F=3*P0K k+11 /\ F*PK k<=T /\ T+3<=F*(PK k+3).
Proof.
 intros K T F. pose proof (p0_pow k ltac:(lia)) as P.
 replace k with (2+(4+i)) in P at 2 by lia. rewrite Nat.pow_add_r in P. change (4^2) with 16 in P. fold F in P.
 split;[lia|]. unfold T. rewrite lin3e684_depth.price_at. exact (lin3e690_price.pl_bounds _ _).
Qed.
(* Moving one level at fixed depth multiplies the row price by four
   and adds the ordinary affine correction plus the level increment. *)
Lemma next_price k i : 1<=k ->
 dP (profile (S k) i)=4*dP (profile k i)+8+8*4^(4+i).
Proof. intro K. rewrite !lin3e684_depth.price_at,scale_up by exact K. reflexivity. Qed.

Lemma top_facts k z :
 k=z+7 ->
 let T:=dP (profile k (S z)) in let F:=4^(5+z) in
 368*F=3*P0K k+11 /\ 1024*(2*P0K k+2)<=T /\ F*(2*P0K k+2)<=T /\ T+3<=F*(2*P0K k+5) /\ z+7<=P0K k /\ 1024<=F /\
 P0K (S k)=4*P0K k+11 /\
 dP (profile (S k) z)=T+2*F /\
 dP (profile (S k) (S z))=4*T+8+8*F /\
 dP (profile (S k) (S (S z)))=16*T+40+32*F.
Proof.
 intros K T F. assert (K1:1<=k) by lia.
 destruct (top_price k (S z) ltac:(lia)) as (E & L & U).
 change (4^(4+S z)) with F in E,L,U. fold T in L,U. unfold PK in L,U.
 assert (FL:1024<=F) by (change (4^5<=F);unfold F;apply Nat.pow_le_mono_r;lia).
 assert (ZP:z+7<=P0K k).
 { pose proof (lin3e92_crossz.lK_lin k K1). change (z+7<=N.to_nat (23*lK k+4)). lia. }
 split;[exact E|]. split;[exact (Nat.le_trans _ _ _ (Nat.mul_le_mono_r _ _ _ FL) L)|].
 split;[exact L|]. split;[lia|]. split;[exact ZP|]. split;[exact FL|].
 split;[exact (lin3e212_short.next_scale k K1)|].
 pose proof (next_price k z K1).
 assert (F4:F=4*4^(4+z)) by reflexivity.
 unfold T. rewrite !top_scale. lia.
Qed.
End lin3v05_band.

Module lin3f49_tail.
Import Individual62 lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_row String lin3f47_edge lin3e626_kind lin3e584_plan lin3e35_kap lin3b2_rle.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque altitude profile.
Definition tenFull k z w := lin3f47_edge.fullAt k (S z) w.

(* Over two contacts the lengths add, with a correction from 0 to 3.
   Only the first digit's tests for 0 and 1 and the second digit's
   parity matter. No bound on either digit is needed. *)
Lemma tail_any {ic:lin3e476_step.Far} (t:bool) u r0 rho A q :
 2<=u ->
 let s:=nextKind (ic:=ic) (Swept t) r0 in
 let pp:=nextSize (ic:=ic) s (nextSize (ic:=ic) (Swept t) u A r0) q rho in
 u+A+q<=pp<=u+A+q+3 /\
 (nextKind (ic:=ic) s rho=PlainB \/ nextKind (ic:=ic) s rho=DeathTrain \/ nextKind (ic:=ic) s rho=FrozenV).
Proof.
 intro U. unfold lin3e626_kind.nextKind,lin3e626_kind.nextSize.
 destruct t;[destruct ic|replace (if ic then false else false) with false by (destruct ic;reflexivity)];
 cbn [lin3e605_split.farSize];
 try match goal with |- context[Nat.eqb r0 0] => destruct (Nat.eqb r0 0) end;
 destruct (Nat.eqb r0 1), (Nat.even rho); cbn [negb lin3e292_choose.widthAt];
 unfold lin3e366_train.sizeD,lin3e233_train.z3,lin3e292_choose.sizeAt,
   lin3e292_choose.heightAt,lin3e292_choose.widthAt,lin3e292_end.extent;
 cbn [negb];(split;[lia|auto]).
Qed.

(* The suffix length is at most T-15 below 2 A + Pnx T. *)
Definition tailRange k i N :=
 let T:=dP (profile k i) in let C:=2*altitude k i+Pnx T in
 C+15<=N+T /\ N<=C.
Definition contactTail k i R :=
 exists kind N,(forall o,kind<>Swept o) /\ suffix kind N=den R 0inf /\ tailRange k i N.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem history_v n t u g r i src :
 let k:=level n in k=i+6 -> lin3zh0_arrive.entrance n t u g r i src ->
 exists c R w,src -[lin3r_rules.tm]->+ c /\
  lin3e636_base.clockState n (lin3e763_chain.leaders k i) (dP (profile k i)) (lin3e570_row.rowIn (profile k i) (amount k i)) R 10 w c /\
  fullAt k i w /\ contactTail k i R.
Proof.
 intros k E A.
 destruct (lin3f47_edge.contact n t u g r i src E A) as (c & P & rho & v & R & w & L & Pay & Tail & C & Ten & St & Ex).
 exists c,R,w. split;[exact P|]. split;[exact C|]. split.
 - do 2 eexists. exists v. exact (conj St (conj Pay (conj Ten Ex))).
 - destruct A as (_ & _ & _ & _ & Lo & Hi & _). fold k in Lo,Hi.
   unfold lin3e476_step.reserve_at in Lo. unfold lin3e618_range.sizeLimit in Hi.
   pose proof (lin3zh0_arrive.lower_price k i) as D. pose proof (lin3i18_cap.alt_low k i) as Alt.
   assert (U:2<=u) by (destruct t;clear - Lo;lia).
   fold k in St,Tail. set (q:=S (Pnx (dP (profile k i)))) in *.
   destruct (tail_any t u r rho (altitude k i) q U) as (Pw & Kd).
   set (s:=nextKind (Swept t) r) in *.
   set (p:=nextSize (Swept t) u (altitude k i) r) in *.
   exists (nextKind s rho),(nextSize s p q rho).
   split;[intros o;destruct Kd as [H|[H|H]];rewrite H;discriminate|].
   split;[destruct Kd as [H|[H|H]];rewrite H in Tail|-*;exact Tail|].
   pose proof (lin3v05_band.alt_here k i) as HA.
   unfold tailRange,q in *. cbv zeta in Pw|-*. destruct t;clear - Alt HA D Lo Hi Pw;lia.
Qed.
End Far.
End lin3f49_tail.

Module lin3v05_end.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e35_kap lin3e93_sweep.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Notation profile := lin3e584_row.profile.
Lemma limit_lin P a : a<=P -> 16*(a*P)<=lin3e714_train.limit P.
Proof.
 intro A. unfold lin3e714_train.limit. rewrite Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r _ _ P A). nia.
Qed.
(* All three exits use this same band. It covers the first pinch,
   where the depth i is zero, as well as the later contacts. *)
Definition endBounds n i Pc q p :=
 let k:=level (S n) in let a:=altitude k (S i) in
 lin3e740_train.trainRoom Pc q p /\ 66<=q /\ Pc+8<=a /\
 dbAt k i+20<=q+p+2 /\ q+p+5+5<=a.

Lemma end_arith (T p0 F i q' pp A p1 a2 d1 lim:nat) :
 368*F=3*p0+11 -> 256*(2*p0+2)<=T -> i+6<=p0 ->
 A+3*p0=2*T+i+1 -> p1=4*p0+11 ->
 a2+3*p1=2*(16*T+40+32*F)+i+2 -> d1+3*p1+2=16*T+40+32*F+i ->
 (2*T<=q'+2 /\ q'<=16*T) -> 2*A+(4*T+8)+15<=pp+T -> pp<=2*A+(4*T+8) -> 16*(4*pp)<=lim ->
 let Cc:=4*T+8 in let Pc:=2*Cc+4 in let qf:=q'+5+3*T+9+Cc+3 in
 (128<=pp /\ pp+2<=Pc /\ 64<=qf /\ qf+pp+5<=lim) /\
 66<=qf /\ Pc+8<=a2 /\
 d1+20<=qf+pp+2 /\ qf+pp+5+5<=a2.
Proof. intros. cbv zeta. repeat split;lia. Qed.

Lemma end_facts n i q' pp :
 let k:=level n in let T:=dP (profile k i) in let Cc:=Pnx T in let A:=altitude k i in
 k=i+6 -> (2*T<=q'+2 /\ q'<=16*T) -> lin3f49_tail.tailRange k i pp ->
 endBounds n i (PEof Cc) (q'+5+3*T+9+Cc+3) pp.
Proof.
 intros k T Cc A K Q (Lo & Hi). fold T A Cc in Lo,Hi. assert (K1:1<=k) by lia.
 set (F:=4^(4+i)).
 destruct (lin3v05_band.top_price k i K) as (HF & TL & _). cbv zeta in HF,TL. fold F T in HF,TL.
 assert (FL:256<=F) by (change (4^4<=F);unfold F;apply Nat.pow_le_mono_r;lia).
 assert (HT:256*(2*P0K k+2)<=T).
 { exact (Nat.le_trans _ _ _ (Nat.mul_le_mono_r _ _ (lin3e35_kap.PK k) FL) TL). }
 assert (Hz:i+6<=P0K k) by (pose proof (Nat.pow_gt_lin_r 4 (4+i) ltac:(lia));fold F in H;lia).
 assert (E2:dP (profile (S k) (S i))=16*T+40+32*F).
 { rewrite lin3v05_band.top_scale,lin3v05_band.next_price by lia. fold F T. lia. }
 pose proof (lin3v05_band.alt_closed (S k) i) as Ha. rewrite E2 in Ha.
 pose proof (lin3v05_band.db_closed (S k) i) as Hd. rewrite E2 in Hd.
 assert (P4:4<=pp) by (unfold Cc,Pnx in Lo;lia).
 unfold endBounds. cbv zeta. change (level (S n)) with (S k). unfold Cc,PEof,Pnx.
 exact (end_arith T (P0K k) F i q' pp A (P0K (S k)) _ _ _ HF HT Hz (lin3v05_band.alt_here k i)
   (lin3e212_short.next_scale k K1) Ha Hd Q Lo Hi (limit_lin pp 4 P4)).
Qed.
(* A measured contact starts the next level on either side. *)
Definition entAt (n i:nat) (dst:Q*tape) : Prop :=
 exists (ic:lin3e476_step.Far) b u gd,lin3zh0_arrive.entrance (ic:=ic) n b u gd (gd mod 4) i dst.
Definition entW n0 z := entAt (S n0) (S z).
End lin3v05_end.

Module lin3i12_fee.
Import Individual62 lin3f27_link lin3i42_link lin3e41_tow lin3e729_caller lin3e565_seed lin3e565_tail lin3e566_core lin3e722_price lin3e725_tag lin3e570_row
 lin3e570_block lin3e767_fund lin3e42_fast.
Theorem fee_alone d r u :
 let P:=dP d in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z -> u=S (thirdDate (thirdLength u)) ->
 (forall i,1<=i<u -> earlyPrice P (rowPrice d r i)) -> botOKG P (FE,3) (returnFields d r u) /\ botG (FE,3) (returnFields d r u)=(FV,3).
Proof.
 intros P R D Lm Y Pay.
 assert (Pay':forall i,localDate (thirdLength u)<i<=localDate (thirdLength u)+4 -> earlyPrice P (rowPrice d r i)).
 { intros i I. apply Pay. unfold localDate,thirdDate in *. lia. }
 pose proof (lin3e736_bare.gap_reserve d r (localDate (thirdLength u)) R D ltac:(intros i I;apply Pay';lia)) as T.
 rewrite (kept_gap d r (thirdLength u) Lm) in T. fold P in T.
 destruct (Pay' (thirdDate (thirdLength u)) ltac:(unfold thirdDate,localDate;lia)) as (X0 & X1 & _).
 rewrite (phase_one d r u Y). unfold slotFee. fold P.
 exact (lin3f54_fee.held_slot P _ _ _ (proj1 R) T X0 X1).
Qed.
Lemma basic_early d r u i : plainRow d r -> (forall a,a<u -> rowFund d r a) ->
 1<=i<u -> earlyPrice (dP d) (rowPrice d r i).
Proof.
 intros Pl F I. pose proof (lin3e288_class.max_width d (proj1 (proj1 Pl))) as M.
 destruct (price_bounds d r i (F i ltac:(lia))) as [L U].
 split;[exact L|]. split;[lia|].
 exact (plain_digit d r i (i/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
End lin3i12_fee.

Module lin3i08_join.
Import Individual62 lin3e41_tow lin3e257_measured lin3e223_place.
Lemma root_scale k : dP (lowD k 3)=upperP k.
Proof. reflexivity. Qed.
End lin3i08_join.

Module lin3i49_form.
Import lin3e257_measured lin3e669_origin lin3e723_intro lin3e724_save lin3e724_tok lin3e566_core lin3e565_seed lin3e41_tow lin3e42_fast lin3e257_div
 lin3e39_inst lin3e35_kap lin3e504_hist lin3e714_train lin3e20_zone lin3e570_row lin3f27_link lin3e729_caller lin3e725_tag lin3e735_plain lin3f27_fold
 lin3e570_slots lin3e570_block lin3e722_price.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Opaque rowPrice returnFields.
Lemma lift_le n : forall P, P<=lin3f27_fold.liftP n P.
Proof.
 induction n as [|n IH];intro P;cbn [lin3f27_fold.liftP];[lia|]. specialize (IH (Pnx P)). unfold Pnx in *. lia.
Qed.
Lemma limit_mono P Q : P<=Q -> lin3e714_train.limit P<=lin3e714_train.limit Q.
Proof. intro H. unfold lin3e714_train.limit. apply Nat.pow_le_mono_l. lia. Qed.
Section Slots.
Variables (d:ldat) (r:Z) (j:nat).
Hypothesis R : RegA (dP d).
Hypothesis D4 : dP d mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
Lemma token_row : (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3h101_row.tokenGap (dP d) (rowGap d r j).
Proof.
 intro Pay. rewrite <-(lin3e570_block.kept_gap d r j L).
 unfold lin3e570_slots.keptAt,lin3e570_slots.feeAt,lin3e565_pass.returnGap,lin3e566_core.localDate.
 set (b:=rowPrice d r (S (5+4*j))). set (c:=rowPrice d r (S (S (5+4*j)))). set (x:=rowPrice d r (5+4*j+3)).
 exists (lin3e257_div.token (dP d) x (lin3e271_full.train_cost (dP d) b c)-2)%Z.
 split.
 - apply (lin3e724_tok.returned_band (dP d) b c x R D4);apply Pay;unfold thirdDate;lia.
 - rewrite Z2N.inj_sub by lia. reflexivity.
Qed.
Lemma word_any G a b : lin3h101_row.tokenGap (dP d) G -> earlyPrice (dP d) a -> earlyPrice (dP d) b ->
 lin3e723_intro.priceB (dP d) (lin3e288_reserve.save (dP d) G a b) /\
 lin3e723_intro.residueB (dP d) (lin3e288_reserve.save (dP d) G a b)=3.
Proof. intros (z & Rz & ->) Ea Eb. exact (lin3e724_save.saved_price (dP d) a b z R D4 Ea Eb Rz). Qed.
Theorem slot_none : (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j))=(FE,3).
Proof.
 intro Pay. destruct (lin3i12_rows.none_bottom d r j R D4 L Pay) as [F T]. rewrite F.
 split;[exact (conj T I)|reflexivity].
Qed.
Theorem slot_word : (forall i,1<=i<thirdDate j+2 -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j+2)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j+2))=(F1,3).
Proof.
 intro Pay. rewrite (lin3i09_fee.fields_word d r j).
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d r j)) by (apply token_row;intros i I;apply Pay;lia).
 assert (Ea:earlyPrice (dP d) (rowPrice d r (thirdDate j))) by (apply Pay;unfold thirdDate;lia).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 destruct (word_any _ _ _ Tk Ea Eb) as (Wp & Wr).
 split;[|reflexivity]. split;[reflexivity|]. split;[exact D4|].
 split;[exact (lin3e735_fee.middle_price (dP d) _ R D4 Eb)|].
 split;[exact Wp|]. split;[exact (proj1 (proj2 R))|exact Wr].
Qed.
Theorem slot_pair : (forall i,1<=i<thirdDate j+3 -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j+3)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j+3))=(F1,3).
Proof.
 intro Pay. rewrite (lin3i09_fee.fields_pair d r j).
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d r j)) by (apply token_row;intros i I;apply Pay;lia).
 assert (Ea:earlyPrice (dP d) (rowPrice d r (thirdDate j))) by (apply Pay;unfold thirdDate;lia).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 assert (Ec:earlyPrice (dP d) (rowPrice d r (S (S (thirdDate j))))) by (apply Pay;unfold thirdDate;lia).
 destruct (word_any _ _ _ Tk Ea Eb) as (Wp & Wr).
 split;[|reflexivity]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (lin3e722_place.good_fee (dP d) _ _ R D4 Eb Ec)|].
 split;[exact Wp|]. split;[exact (proj1 (proj2 R))|exact Wr].
Qed.
End Slots.
Section RootPlus.
Variable k : nat.
Hypothesis K : 4<=k.
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Lemma plain_root : plainRow d r.
Proof.
 destruct (lin3e669_origin.bottom_ready k K) as [V A].
 split;[exact V|]. split.
 - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold Pnx. lia.
 - intro x. change (dlam (lowD k 3)) with (lamT 0). change (dkap (lowD k 3)) with (kapT k 0).
   exact (lin3e735_plain.tier_residue k 0 K x).
Qed.
End RootPlus.
End lin3i49_form.

Module lin3i48_shape.
Import Individual62 lin3e20_zone lin3e41_tow lin3e584_row String lin3e223_place.
Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma liftP_S n : forall P,lin3f27_fold.liftP (S n) P=Pnx (lin3f27_fold.liftP n P).
Proof. induction n as [|n IH];intro P;[reflexivity|]. change (lin3f27_fold.liftP (S (S n)) P) with (lin3f27_fold.liftP (S n) (Pnx P)). rewrite IH. reflexivity. Qed.
Lemma lift_contact k i : lin3f27_fold.liftP (2+i) (Pnx (upperP k))=dP (lin3e584_row.profile k i).
Proof.
 induction i as [|i IH].
 - reflexivity.
 - replace (2+S i) with (S (2+i)) by lia. rewrite liftP_S,IH. reflexivity.
Qed.
Lemma scale_top k z : lin3f27_fold.liftP (3+z) (Pnx (upperP k))=dP (lin3e584_row.profile k (S z)).
Proof. replace (3+z) with (2+S z) by lia. exact (lift_contact k (S z)). Qed.
End lin3i48_shape.

Module lin3v05_front.
Import lin3e137_cnt.
Lemma cnt_closed m :
 46*4^(m+2)<=6*cntA m false+3*m+22 /\ 6*cntA m false+3*m+19<=46*4^(m+2).
Proof.
 unfold cntA. destruct (Nat.even m) eqn:E.
 - pose proof (lin3e137_cnt.kL_ev m E) as H. assert (EP:(4^Z.of_nat (m+2))%Z=Z.of_nat (4^(m+2))) by (rewrite Nat2Z.inj_pow;reflexivity). rewrite EP in H. clear EP.
   revert H. generalize (lin3e137_cnt.kL m),(4^(m+2)). intros a b H. lia.
 - pose proof (lin3e137_cnt.kL_od m E) as H. assert (EP:(4^Z.of_nat (m+2))%Z=Z.of_nat (4^(m+2))) by (rewrite Nat2Z.inj_pow;reflexivity). rewrite EP in H. clear EP.
   revert H. generalize (lin3e137_cnt.kL m),(4^(m+2)). intros a b H. lia.
Qed.
End lin3v05_front.

Module lin3v05_step.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e671_law lin3e35_kap.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque rootDate.
Theorem limit_top k z : k=z+6 -> 48*dP (profile k z)<=lin3e714_train.limit (Pnx (PK k)).
Proof.
 intro K. destruct (lin3v05_band.top_price k z K) as (HF & _ & L2). cbv zeta in HF,L2.
 assert (A:4^(4+z)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (lin3v05_end.limit_lin (Pnx (PK k)) (4^(4+z)) A) as L.
 assert (B:3*(PK k+3)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (Nat.mul_le_mono_l _ _ (4^(4+z)) B) as M.
 rewrite Nat.mul_assoc,(Nat.mul_comm (4^(4+z)) 3),<-Nat.mul_assoc in M.
 revert L2 L M. generalize (lin3e714_train.limit (Pnx (PK k))),(4^(4+z)*Pnx (PK k)),(4^(4+z)*(PK k+3)),
  (dP (profile k z)). intros. lia.
Qed.
Definition rootBand n z : Prop :=
 let k:=level n in 3*rootDate k+k+30<=10*4^(5+z) /\ 2*4^(5+z)<=rootDate k.
Lemma odd_two n : (n+4) mod 4=2 -> Nat.odd (S n)=true.
Proof.
 intro H. pose proof (Nat.div_mod_eq (n+4) 4) as E. rewrite H in E.
 apply Nat.odd_spec. exists (2*((n+4)/4)-1). revert E. generalize ((n+4)/4). intros a E. lia.
Qed.
End lin3v05_step.

Module lin3e697_bound.
Import lin3e38_sz lin3e38_k2 lin3e309_factors lin3e546_gate lin3e547_product lin3e547_unit lin3e547_bounds lin3e550_scale.
Local Open Scope Z_scope.
Local Opaque increase startMass limitMass base_power root_power lin3h17_e546_gate.rootLimit.
Lemma root_lower k q :
 (4<=k)%nat -> 0<=increase q ->
 2^41*base_power k<=increase q*2^(199+2*Z.of_nat k) ->
 2^41*root_power k<=increase q*startMass k.
Proof.
 intros K A B. destruct (initial_ratio k ltac:(lia)) as (X & U & _ & E & _).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ U)).
 rewrite <- (Z.mul_assoc (increase q)).
 refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ A E)).
 rewrite <- (Z.mul_assoc (2^41)), (Z.mul_comm (root_power k)), !Z.mul_assoc.
 exact (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ X) B).
Qed.
(* One safe step already puts the initial mass below the ceiling by
   a factor of 273269653501. This bounds every date under the ceiling. *)
Lemma limit_ceiling k q : (4<=k)%nat -> rootLimit k q ->
 increase q*startMass k<2^41*root_power k.
Proof.
 intros K H. apply full_limit in H.
 pose proof (proj1 (initial_ratio k K)) as P.
 pose proof (proj2 (ceiling_bounds k K)) as B.
 pose proof (proj1 (full_limit k 1) (safe_early k 1 K ltac:(lia))) as X.
 change (273269653501*startMass k<=limitMass k) in X.
 change (2^36) with 68719476736 in B. change (2^41) with 2199023255552. lia.
Qed.
End lin3e697_bound.

Module lin3v06_dates.
Import lin3e35_kap lin3e27_geo lin3e83_law lin3e546_gate lin3e547_product lin3e548_cut lin3e697_power lin3e697_bound lin3i04_start lin3e699_guard
 lin3e699_bound lin3e309_factors lin3e671_law.
Local Open Scope Z_scope.
Local Opaque rootDate lastTurn.
Local Transparent Yq pK.
Lemma lam_lo : 2^35991<=lin3e27_geo.lam2^1000.
Proof. rewrite <-(Z.mul_1_r (lin3e27_geo.lam2^1000)). apply (lin3w48_pow.pow_ge _ (lin3w48_pow.dnN (lin3e27_geo.lam2,0)));[discriminate|apply lin3w48_pow.LB_const;vm_compute;discriminate|vm_cast_no_check (eq_refl true)]. Qed.
Lemma lam_hi : lin3e27_geo.lam2^1000<=2^35992.
Proof. rewrite <-(Z.mul_1_r (lin3e27_geo.lam2^1000)). apply Z.lt_le_incl. apply (lin3w48_pow.pow_lt _ (lin3w48_pow.upN (lin3e27_geo.lam2,0)));[vm_compute;discriminate|discriminate|apply lin3w48_pow.UB_const;vm_compute;discriminate|vm_cast_no_check (eq_refl true)]. Qed.
Lemma pair_lo : 2^73983<=paired^1000.
Proof. rewrite <-(Z.mul_1_r (paired^1000)). apply (lin3w48_pow.pow_ge _ (lin3w48_pow.dnN (paired,0)));[discriminate|apply lin3w48_pow.LB_const;vm_compute;discriminate|vm_cast_no_check (eq_refl true)]. Qed.
Lemma pair_hi : paired^1000<=2^73984.
Proof. rewrite <-(Z.mul_1_r (paired^1000)). apply Z.lt_le_incl. apply (lin3w48_pow.pow_lt _ (lin3w48_pow.upN (paired,0)));[vm_compute;discriminate|discriminate|apply lin3w48_pow.UB_const;vm_compute;discriminate|vm_cast_no_check (eq_refl true)]. Qed.
Lemma n1_hi : 0<N1<=2^162.
Proof. split;vm_compute;[reflexivity|discriminate]. Qed.
Lemma n2_lo : 2^87<=N2.
Proof. vm_compute. discriminate. Qed.
Lemma lam_pos : 0<lin3e27_geo.lam2.
Proof. vm_compute. reflexivity. Qed.
Lemma pair_pos : 0<paired.
Proof. vm_compute. reflexivity. Qed.
Lemma mu_range : 1<=muL lin3e27_geo.lam2<=paired.
Proof. split;vm_compute;discriminate. Qed.
Lemma yq_const : 2^90<=1479*1021^3*2^50<=2^91.
Proof. split;vm_compute;discriminate. Qed.
Lemma ck_const : 2^35<=160*1021*256*1021<=2^36.
Proof. split;vm_compute;discriminate. Qed.
Lemma sand_hi lam n e a c P :
 0<lam -> 0<n -> 0<=e -> 0<=a -> 0<=c -> 2^e<=lam^n -> 2^c*lam^a<2^P -> e*a+n*c<n*P.
Proof.
 intros Hl Hn He Ha Hc B H.
 assert (C2:0<2^c) by (apply Z.pow_pos_nonneg;lia).
 assert (P0:0<=P).
 { destruct (Z.lt_ge_cases P 0) as [N|N];[|exact N]. rewrite (Z.pow_neg_r 2 P N) in H. nia. }
 assert (CP:c<P).
 { apply (Z.pow_lt_mono_r_iff 2);[lia|exact P0|]. nia. }
 assert (E:2^P=2^c*2^(P-c)).
 { rewrite <-Z.pow_add_r by (clear - CP Hc;lia). f_equal. lia. }
 rewrite E in H. apply (Z.mul_lt_mono_pos_l _ _ _ C2) in H.
 assert (K:(lam^a)^n<(2^(P-c))^n) by (apply Z.pow_lt_mono_l;lia).
 rewrite <-!Z.pow_mul_r in K by (clear - CP Ha Hn;lia).
 assert (M:(2^e)^a<=(lam^n)^a).
 { apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact B]. }
 rewrite <-!Z.pow_mul_r in M by (clear - Ha He Hn;lia). rewrite (Z.mul_comm n a) in M.
 assert (J:2^(e*a)<2^((P-c)*n)) by (revert K M;generalize (lam^(a*n)),(2^(e*a)),(2^((P-c)*n));intros;lia).
 apply Z.pow_lt_mono_r_iff in J;[(clear - J;nia)|(clear;lia)|(clear - CP H Ha He Hl Hn;nia)].
Qed.
Lemma sand_lo lam n e a c P :
 0<lam -> 0<n -> 0<=e -> 0<=a -> 0<=c -> lam^n<=2^e -> 2^P<=2^c*lam^a -> n*P<=e*a+n*c.
Proof.
 intros Hl Hn He Ha Hc B H.
 destruct (Z.le_gt_cases P c) as [N|N];[nia|].
 assert (C2:0<2^c) by (apply Z.pow_pos_nonneg;lia).
 assert (E:2^P=2^c*2^(P-c)).
 { rewrite <-Z.pow_add_r by (clear - Hc N;lia). f_equal. lia. }
 rewrite E in H. apply (Z.mul_le_mono_pos_l _ _ _ C2) in H.
 assert (K:(2^(P-c))^n<=(lam^a)^n).
 { apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact H]. }
 rewrite <-!Z.pow_mul_r in K by (clear - Ha Hn N;lia).
 assert (M:(lam^n)^a<=(2^e)^a).
 { apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact B]. }
 rewrite <-!Z.pow_mul_r in M by (clear - Ha He Hn;lia). rewrite (Z.mul_comm n a) in M.
 assert (J:2^((P-c)*n)<=2^(e*a)) by (revert K M;generalize (lam^(a*n)),(2^(e*a)),(2^((P-c)*n));intros;lia).
 apply Z.pow_le_mono_r_iff in J;[(clear - J;nia)|(clear;lia)|(clear - Ha Hc He Hl Hn N;nia)].
Qed.
Lemma four_two k : 4^Z.of_nat k=2^(2*Z.of_nat k).
Proof. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma yq_form k : Yq k 20 5=1479*1021^3*2^50*(87+30*4^Z.of_nat k).
Proof.
 unfold Yq,cqK,uK. rewrite p2_pow.
 change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50. ring.
Qed.
Lemma yq_range k : (3<=k)%nat -> 2^(2*Z.of_nat k+94)<=Yq k 20 5<=2^(2*Z.of_nat k+96).
Proof.
 intro K3. rewrite (yq_form k),!Z.pow_add_r,<-(four_two k) by lia.
 assert (U:4^3<=4^Z.of_nat k) by (apply Z.pow_le_mono_r;lia). change (4^3) with 64 in U.
 destruct yq_const as [A B]. assert (A0:0<=2^90) by (apply Z.pow_nonneg;lia). revert A B U A0.
 assert (E1:2^94=2^90*16) by (vm_compute;reflexivity).
 assert (E2:2^96=2^91*32) by (vm_compute;reflexivity).
 rewrite E1,E2. generalize (1479*1021^3*2^50),(4^Z.of_nat k),(2^90),(2^91). intros y u a b A B U A0.
 split.
 - assert (X:a*(16*u)<=y*(87+30*u)) by (apply Z.mul_le_mono_nonneg;lia). lia.
 - assert (X:y*(87+30*u)<=b*(32*u)) by (apply Z.mul_le_mono_nonneg;(clear - A A0 B U;lia)). lia.
Qed.
Lemma ck_range k : (3<=k)%nat ->
 2^(2*Z.of_nat k+129)<=160*1021*256*1021*Yq k 20 5<=2^(2*Z.of_nat k+132).
Proof.
 intro K3. destruct (yq_range k K3) as [A B]. destruct ck_const as [C D]. assert (C0:0<=2^35) by (apply Z.pow_nonneg;lia).
 replace (2*Z.of_nat k+129) with (35+(2*Z.of_nat k+94)) by lia.
 replace (2*Z.of_nat k+132) with (36+(2*Z.of_nat k+96)) by lia.
 rewrite (Z.pow_add_r 2 35),(Z.pow_add_r 2 36) by (clear - K3;lia).
 assert (Y:0<=2^(2*Z.of_nat k+94)) by (apply Z.pow_nonneg;lia).
 revert A B C D Y C0. generalize (Yq k 20 5),(2^(2*Z.of_nat k+94)),(2^(2*Z.of_nat k+96)),(160*1021*256*1021),(2^35),(2^36).
 intros y a b c d e A B C D Y C0. split;apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma pow4_lin k : (6<=k)%nat -> 16384*(Z.of_nat k-6)<=4^Z.of_nat k.
Proof.
 intro K. induction K as [|k K IH];[vm_compute;discriminate|].
 pose proof (Z.pow_le_mono_r 4 6 (Z.of_nat k) ltac:(lia) ltac:(lia)) as B. change (4^6) with 4096 in B.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma pow4_base k : (6<=k)%nat -> 4096<=4^Z.of_nat k.
Proof. intro K. change 4096 with (4^6). apply Z.pow_le_mono_r;lia. Qed.
Lemma pk_big k : (6<=k)%nat -> 90000*(Z.of_nat k-6)+31399<=pK k.
Proof.
 intro K. pose proof (lin3v05_band.p0_pow k ltac:(lia)) as E. pose proof (pow4_lin k K) as L. pose proof (pow4_base k K) as L2.
 pose proof (Nat2Z.inj_pow 4 k) as EP. change (Z.of_nat 4) with 4 in EP. rewrite <-EP in L,L2.
 unfold pK. revert E L L2. generalize (P0K k),(4^k)%nat. intros p u E L L2. lia.
Qed.
Theorem turn_hi k :
 (6<=k)%nat -> 35991*(Z.of_nat (lastTurn k)+1)+1000*(2*Z.of_nat k+129)<1000*pK k.
Proof.
 intro K. destruct (turn_spec k K) as (R & _ & B).
 assert (Q1:(lastTurn k-1<lastTurn k)%nat) by lia.
 specialize (B _ Q1). unfold turnsOK in B. apply Z.ltb_lt in B. unfold charge in B.
 replace (Z.of_nat (lastTurn k-1+2)) with (Z.of_nat (lastTurn k)+1) in B by lia.
 destruct (ck_range k ltac:(lia)) as [CL _].
 refine (sand_hi lin3e27_geo.lam2 1000 35991 (Z.of_nat (lastTurn k)+1) (2*Z.of_nat k+129) (pK k) lam_pos _ _ _ _ lam_lo _);try lia.
 assert (X:0<=lin3e27_geo.lam2^(Z.of_nat (lastTurn k)+1)) by (apply Z.pow_nonneg;pose proof lam_pos;lia).
 revert B CL X.
 generalize (lin3e27_geo.lam2^(Z.of_nat (lastTurn k)+1)),(Yq k 20 5),(2^(2*Z.of_nat k+129)),(2^pK k).
 intros x y a b B CL X.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x X CL). lia.
Qed.
Theorem turn_lo k :
 (6<=k)%nat -> 1000*pK k<=35992*(Z.of_nat (lastTurn k)+2)+1000*(2*Z.of_nat k+132).
Proof.
 intro K. destruct (turn_spec k K) as (_ & X & _).
 unfold turnsOK in X. apply Z.ltb_ge in X. unfold charge in X.
 replace (Z.of_nat (lastTurn k+2)) with (Z.of_nat (lastTurn k)+2) in X by lia.
 destruct (ck_range k ltac:(lia)) as [_ CH].
 refine (sand_lo lin3e27_geo.lam2 1000 35992 (Z.of_nat (lastTurn k)+2) (2*Z.of_nat k+132) (pK k) lam_pos _ _ _ _ lam_hi _);try lia.
 assert (W:0<=lin3e27_geo.lam2^(Z.of_nat (lastTurn k)+2)) by (apply Z.pow_nonneg;pose proof lam_pos;lia).
 revert X CH W.
 generalize (lin3e27_geo.lam2^(Z.of_nat (lastTurn k)+2)),(Yq k 20 5),(2^(2*Z.of_nat k+132)),(2^pK k).
 intros x y a b B CH W.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x W CH). lia.
Qed.
Lemma half_cases Q : ((Q=2*(Q/2) /\ (Q+1)/2=Q/2) \/ (Q=S (2*(Q/2)) /\ (Q+1)/2=S (Q/2)))%nat.
Proof.
 pose proof (Nat.div_mod_eq Q 2) as E. pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)) as U.
 destruct (Q mod 2)%nat as [|[|r]] eqn:M;[left|right|lia].
 - split;[lia|]. symmetry. apply (Nat.div_unique (Q+1)%nat 2%nat (Q/2)%nat 1%nat);lia.
 - split;[lia|]. symmetry. apply (Nat.div_unique (Q+1)%nat 2%nat (S (Q/2)) 0%nat);lia.
Qed.
Lemma inc_lo Q : 0<=paired^Z.of_nat (Q/2)<=increase Q.
Proof.
 assert (P:0<=paired^Z.of_nat (Q/2)) by (apply Z.pow_nonneg;pose proof pair_pos;lia).
 split;[exact P|].
 assert (E:Q=(2*(Q/2))%nat \/ Q=S (2*(Q/2))) by (destruct (half_cases Q) as [[E _]|[E _]];[left|right];exact E).
 destruct (paid_pair (Q/2)) as [A B]. destruct E as [E|E].
 - rewrite E at 2. rewrite A. lia.
 - rewrite E at 2. rewrite B. destruct mu_range as [M _].
   revert P M. generalize (paired^Z.of_nat (Q/2)),(muL lin3e27_geo.lam2). intros. nia.
Qed.
Lemma inc_hi Q : increase Q<=paired^Z.of_nat ((Q+1)/2).
Proof.
 pose proof (half_cases Q) as E.
 destruct (paid_pair (Q/2)) as [A B]. destruct E as [[E F]|[E F]];rewrite F.
 - rewrite E at 1. rewrite A. lia.
 - rewrite E at 1. rewrite B,Nat2Z.inj_succ,Z.pow_succ_r by lia. destruct mu_range as [_ M].
   assert (P:0<=paired^Z.of_nat (Q/2)) by (apply Z.pow_nonneg;pose proof pair_pos;lia).
   revert P M. generalize (paired^Z.of_nat (Q/2)),(muL lin3e27_geo.lam2),paired. intros. nia.
Qed.
Theorem root_hi k :
 (6<=k)%nat -> 73983*(Z.of_nat (rootDate k)-2)+2000*(2*Z.of_nat k+158)<=2000*pK k.
Proof.
 intro K. pose proof (pk_big k K) as PB.
 destruct (Nat.eq_dec (rootDate k) 0) as [Z0|NZ];[rewrite Z0;lia|].
 set (C:=rootDate k) in *.
 assert (RL:rootLimit k (C-1)).
 { apply (at_cut k C (C-1) ltac:(lia) (root_date k (lin3r_rules.le_4_6 _ K))). lia. }
 destruct (inc_lo (C-1)) as [I0 IL].
 assert (S:increase (C-1)*2^(199+2*Z.of_nat k)<2^41*base_power k).
 { destruct (Z.lt_ge_cases (increase (C-1)*2^(199+2*Z.of_nat k)) (2^41*base_power k)) as [S|S];[exact S|].
   exfalso.
   exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ (limit_ceiling k (C-1)%nat (lin3r_rules.le_4_6 _ K) RL)
     (root_lower k (C-1)%nat (lin3r_rules.le_4_6 _ K) (Z.le_trans _ _ _ I0 IL) S))). }
 assert (G:73983*Z.of_nat ((C-1)/2)+1000*(2*Z.of_nat k+199)<1000*(pK k+41)).
 { refine (sand_hi paired 1000 73983 (Z.of_nat ((C-1)/2)) (2*Z.of_nat k+199) (pK k+41) pair_pos _ _ _ _ pair_lo _);try lia.
   unfold base_power in S. rewrite (Z.add_comm (pK k) 41),(Z.pow_add_r 2 41 (pK k)) by (unfold pK;(clear;lia)).
   replace (199+2*Z.of_nat k) with (2*Z.of_nat k+199) in S by lia.
   assert (W:0<=2^(2*Z.of_nat k+199)) by (apply Z.pow_nonneg;lia).
   revert S I0 IL W.
   generalize (increase (C-1)),(paired^Z.of_nat ((C-1)/2)),(2^(2*Z.of_nat k+199)),(2^41*2^pK k).
   intros i p a b S I0 IL W.
   pose proof (Z.mul_le_mono_nonneg_r _ _ a W IL). lia. }
 assert (D:(C-2<=2*((C-1)/2))%nat) by (destruct (half_cases (C-1)) as [[E _]|[E _]];lia).
 revert G D. generalize ((C-1)/2)%nat. intros a G D. lia.
Qed.
Theorem root_lo k :
 (6<=k)%nat -> 2000*pK k<=73984*(Z.of_nat (rootDate k)+1)+2000*(2*Z.of_nat k+171).
Proof.
 intro K. pose proof (pk_big k K) as PB.
 set (C:=rootDate k).
 assert (RL:~rootLimit k C).
 { intro H. apply (at_cut k C C ltac:(lia) (root_date k (lin3r_rules.le_4_6 _ K))) in H. lia. }
 destruct (inc_lo C) as [I0 IL]. pose proof (inc_hi C) as IH.
 assert (I1:0<=increase C) by lia.
 assert (S:N2*base_power k<increase C*Yq k 20 5*N1).
 { destruct (Z.lt_ge_cases (N2*base_power k) (increase C*Yq k 20 5*N1)) as [S|S];[exact S|].
   exfalso. apply RL. apply full_limit.
   exact (sharp_limit k (increase C) ltac:(lia) ltac:(lia) I1 S). }
 assert (G:1000*(pK k+87)<=73984*Z.of_nat ((C+1)/2)+1000*(2*Z.of_nat k+258)).
 { refine (sand_lo paired 1000 73984 (Z.of_nat ((C+1)/2)) (2*Z.of_nat k+258) (pK k+87) pair_pos _ _ _ _ pair_hi _);try lia.
   unfold base_power in S.
   rewrite (Z.add_comm (pK k) 87),(Z.pow_add_r 2 87 (pK k)) by (unfold pK;lia).
   replace (2*Z.of_nat k+258) with (2*Z.of_nat k+96+162) by lia.
   rewrite (Z.pow_add_r 2 (2*Z.of_nat k+96) 162) by lia.
   destruct (yq_range k ltac:(lia)) as [YL YH]. destruct n1_hi as [N0 NH]. pose proof n2_lo as ML.
   assert (Y0:0<=Yq k 20 5).
   { refine (Z.le_trans _ _ _ _ YL). apply Z.pow_nonneg. clear;lia. }
   assert (B0:0<=2^pK k) by (apply Z.pow_nonneg;(clear;lia)).
   clear IL I0 RL PB.
   revert S IH I1 YH Y0 N0 NH ML B0.
   generalize (increase C),(paired^Z.of_nat ((C+1)/2)),(Yq k 20 5),(2^(2*Z.of_nat k+96)),N1,N2,(2^162),(2^87),(2^pK k).
   intros i p y e n1 n2 e1 e2 b S IH I1 YH Y0 N0 NH ML B0.
   assert (A1:e2*b<=n2*b) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (A2:i*y<=p*e) by (apply Z.mul_le_mono_nonneg;lia).
   assert (A3:i*y*n1<=p*e*e1).
   { apply Z.mul_le_mono_nonneg;try lia;apply Z.mul_nonneg_nonneg;lia. }
   replace (e*e1*p) with (p*e*e1) by ring. lia. }
 assert (D:(2*((C+1)/2)<=C+1)%nat) by (destruct (half_cases C) as [[E F]|[E F]];lia).
 revert G D. generalize ((C+1)/2)%nat. intros a G D. lia.
Qed.
End lin3v06_dates.

Module lin3w03_size.
Import lin3e41_tow lin3e20_zone lin3e223_place.
Local Notation profile := lin3e584_row.profile.
Local Opaque upperP.
Lemma limit_up k z : k=z+7 -> 48*dP (profile k (S z))<=lin3e714_train.limit (upperP k).
Proof. intro K. exact (lin3v05_step.limit_top k (S z) ltac:(lia)). Qed.
Lemma root_floor k z : Pnx (upperP k)<=dP (profile k (S z)).
Proof. rewrite <-(lin3i48_shape.scale_top k z). exact (lin3i49_form.lift_le (3+z) (Pnx (upperP k))). Qed.
End lin3w03_size.
