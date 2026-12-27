(* 47 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import d0_to_e12_ret d31_to_e16_pi e106_to_e194_cut e115_to_e362_gate e126_to_e402_gate e17_to_f74_low e184_to_e227_upper
 e197_to_e213_contact e206_to_e742_upper e208_to_e371_end e213_to_e220_choice e213_to_e221_partial e221_to_e613_wide e222_to_e364_carry
 e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e267_to_e581_range e27_to_e38_up e30_to_e40_chk
 e313_entry_to_entry e313_to_e593_input e354_to_e490_anchor e36_to_e78_old e38_to_e579_speed e38_to_e772_index e39_to_e523_paid e39_to_w08_pow
 e437_to_e566_core e491_to_e706_join e492_to_e500_up e493_to_e497_balance e494_to_e499_train e499_to_e512_hit e501_affine_to_test e522_to_e566_weight
 e536_to_e564_small e541_to_e542_height e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e92_to_e509_factor.
From L3 Require lin3e514_link.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e343_read.
Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e273_local lin3e258_forecast lin3e259_shape lin3e263_scheme lin3e263_age
 lin3e259_index lin3e258_scale lin3e259_linked lin3e259_origin lin3e263_rule lin3e283_age lin3e313_peel String lin3e287_single.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition report d z Q r := recover d (clockAt Q) (countAt (source z) Q) r.
Definition stored (v:lin3e257_budget.fields) := snd (fst (fst v)).
Local Opaque lin3e261_pay.payment recover incoming fixedClass.
Lemma summary_at d e s u z Q r :
 LvD d -> fixedClass d -> betweenD d e s u -> Firstd d r (rsOf s) ->
 dated (source z) Q (brief s) ->
 report d z Q r=brief s /\ next_cash d z Q r=u.
Proof.
 intros D K B F (_ & C & M).
 pose proof (linked_summary _ _ _ _ _ D K B F) as E.
 rewrite brief_phase in C. rewrite marker_brief in M.
 cbv zeta in E. rewrite C,M in E. exact E.
Qed.
Lemma read_after d e s r u z Q :
 LvD d -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 payable d r (brief s) -> fullAt Q=true ->
 forecast d r (brief s)=u /\
 report d z (Q+1) (scaleR d r)=localNext d r (brief s) /\
 next_cash d z (Q+1) (scaleR d r)=scaleR e u.
Proof.
 intros D K J H F B A P Full.
 destruct (single_row _ _ _ _ _ _ _ D K J H F B A P)
   as (W & post & _ & F1 & B1 & E).
 rewrite Full in B1.
 pose proof (dated_step d _ _ r _ A) as Z0. rewrite <- E in Z0.
 pose proof (summary_at d e post _ z _ _ D K B1 F1 Z0) as R.
 rewrite E in R. exact (conj (W Full) R).
Qed.
End lin3e343_read.

Module lin3e343_view.
Import lin3e259_trail lin3e257_budget lin3e283_scheme lin3e283_age lin3e313_peel String lin3e343_read.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma field_back d r v : stored (brief (rebuildOne d r v))=stored v.
Proof. destruct v as [[[n G] a] b]. reflexivity. Qed.
Local Opaque stored brief lin3e259_origin.recover lin3e259_origin.incoming.
Lemma second_payment d f h ds z Q r top low st ts :
 List.length low=1 ->
 rows_at (d::f::h::ds) z Q r top=List.app low (st::ts) ->
 stored (brief st)=stored (report f (over z) (age z Q) (next_cash d z Q r)).
Proof.
 intros L E. destruct low as [|s [|s' t]];try discriminate L.
 cbn [rows_at List.app] in E.
 injection E as _ <- _. rewrite field_back. reflexivity.
Qed.
End lin3e343_view.

Module lin3e371_lift.
Import lin3r_rules lin3e36_res lin3e20_zone lin3e36_resK lin3e115_entry lin3e137_cnt lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_place
 lin3e223_token lin3e223_cycle lin3e213_pair lin3e369_relay lin3e369_cycle lin3e368_origin lin3e227_relay lin3e227_above lin3e224_rear lin3e373_lift
 lin3e213_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem lift_token n irr k nn i t l r s m v :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t s m ->
 3<=v ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 exists dst, underToken left (blocks ka (i+6) d) (bigToken s m) v r -[tm]->+ dst /\
 RelayAt n irr (fourMore k) i t l (savedRear v r) dst.
Proof.
 intros ka b j d I L J F Y A T C V0 left.
 assert (K:3<=ka) by (unfold ka,level;lia). pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 apply (lift_saved n irr k nn i t l r s m v [bigToken s m] (savedRear v r) I L J F Y A T C V0);[|reflexivity].
 constructor;[pose proof (lin3e213_train.four_pos (upperP ka));lia|constructor].
Qed.
End lin3e371_lift.

Module lin3e373_cost.
Import lin3e223_place lin3e20_zone lin3e35_kap lin3e222_child lin3e203_ret lin3e233_mark lin3e233_train lin3e230_fire lin3e366_train lin3e373_return
 lin3e371_drain lin3e371_end lin3e224_cross lin3e366_join lin3e359_end lin3e359_scale lin3e209_supply lin3e222_guard.
Local Open Scope nat_scope.
Lemma scales_jump ka :
 scales3 (third ka) (throughD ka (depthD ka)-2).
Proof.
 unfold scales3,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,third,upperP,Pnx,PK. lia.
Qed.
Lemma jump_formula ka :
 5*jumpSize ka (throughD ka (depthD ka))=61*next_size (P0K ka)+105.
Proof.
 unfold jumpSize,third,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,upperP,Pnx,PK. lia.
Qed.
End lin3e373_cost.

Module lin3e491_slot.
Import Individual62 lin3e92_crossz lin3e228_loop lin3e224_class lin3e224_margin lin3e221_next.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma bounds20 ka : 6<=ka -> (window ka 20 3 5 <-> ka<=19).
Proof.
 intro K. unfold window,largeExp,margin,smallIndex.
 pose proof (pK_big ka ltac:(lia)). lia.
Qed.
End lin3e491_slot.

Module lin3e500_instances.
Import Individual62 lin3e137_cnt lin3e216_room lin3e480_early lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e499_train
 lin3e500_amount lin3e500_join lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid36 n Fb R d src :=
 let ka:=level n in
 amount_ok ka 20 3 /\ exists j h, saved_budget ka j h d /\ saved_paid n Fb R 20 3 j h src.
Theorem third_paid n Fb R d src : 6<=level n ->
 returned28 n Fb R d src -> paid36 n Fb R d src.
Proof.
 intros K H. destruct (from_return n Fb R d src K H) as (A & j & h & F & Path).
 set (ka:=level n) in *.
 assert (J:3<=j).
 { destruct F as ((Q & _) & _).
   pose proof (compare_p4 1 (S (throughD ka (depthD ka))) ltac:(lia)) as B.
   change (4<=p4 (S (throughD ka (depthD ka))))%Z in B. clear - Q B. lia. }
 assert (L:20+16<=cntA (S n) false)
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 split;[exact A|]. exists j,h. split;[exact F|].
 exact (pay_saved n Fb R 20 3 j h src K ltac:(lia) ltac:(lia) ltac:(lia) L (proj1 A) J
   (progress_evstep _ _ _ Path)).
Qed.
Theorem regular_paid36 n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 paid36 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (third_paid n _ _ _ _ K (regular_return28 n gd R e K D G)).
Qed.
Local Opaque depthD throughD p4 lin3e35_kap.PK lin3e35_kap.P0K.
End lin3e500_instances.

Module lin3e501_rule.
Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e492_quick lin3e501_link lin3e501_test lin3e497_range.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition family_gate k i j d :=
 6<=k /\ d<=9 /\ (forall a, 6<=a<k -> next_test_at a i j d=true) /\
 child_family k i j d.
Theorem family_gate_sound k i j d ka :
 6<=ka -> family_gate k i j d ->
 2*S (ka+d)<=P0K ka /\ next_test_at ka i j d=true.
Proof.
 intros K (B & D & Low & High).
 assert (R:2*S (ka+d)<=P0K ka).
 { clear - K D. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia. }
 split;[exact R|]. destruct (le_dec k ka) as [H|H].
 - exact (child_family_sound k i j d ka (conj B H) R High).
 - apply Low. clear - K H. lia.
Qed.
Definition first_width r := match r with 0=>6 | 1=>9 | _=>7 end.
Definition first_cut r := match r with 0=>38 | 1=>56 | _=>77 end.
Theorem first_families r : r<=2 ->
 family_gate (first_cut r) (12+8*r) (3+2*r) (first_width r).
Proof.
 destruct r as [|[|[|r]]];intro H;[ | | |lia].
 - change (family_gate 38 12 3 6). split;[lia|]. split;[lia|]. exact (conj short_tests family12).
 - change (family_gate 56 20 5 9). split;[lia|]. split;[lia|]. exact (conj early_window family20).
 - change (family_gate 77 28 7 7). split;[lia|]. split;[lia|]. split;[|exact family28].
   intros a K. pose proof before28 as F. rewrite forallb_forall in F. apply F. apply in_seq. lia.
Qed.
Theorem first_tests ka r : 6<=ka -> r<=2 ->
 2*S (ka+first_width r)<=P0K ka /\ next_test_at ka (12+8*r) (3+2*r) (first_width r)=true.
Proof. intros K R. exact (family_gate_sound _ _ _ _ _ K (first_families r R)). Qed.
End lin3e501_rule.

Module lin3e501_instances.
Import Individual62 lin3e480_early lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e500_join lin3e500_rise lin3e501_rule
 lin3e500_instances lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition raised36 n Fb R d src :=
 let ka:=level n in
 exists j h, saved_budget ka j h d /\ saved_rise n Fb R 20 3 j h src.
Theorem third_rise n Fb R d src : 6<=level n ->
 paid36 n Fb R d src -> raised36 n Fb R d src.
Proof.
 intros K (A & j & h & B & Paid). exists j,h. split;[exact B|].
 destruct (first_tests (level n) 2 K ltac:(lia)) as [U W].
 exact (rise_saved n Fb R 20 3 j h src 7 K ltac:(lia) ltac:(lia) U W A Paid).
Qed.
Theorem regular_raised36 n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 raised36 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (third_rise n _ _ _ _ K (regular_paid36 n gd R e K D G)).
Qed.
Local Opaque depthD throughD p4 lin3e35_kap.PK lin3e35_kap.P0K.
End lin3e501_instances.

Module lin3e540_blocks.
Import lin3e221_loop lin3e525_relay lin3e525_depth lin3r_rules lin3e540_touch lin3e540_visit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast.
Section Far. Context {ic:lin3e476_step.Far}.
Fixpoint schedule ka Q q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S j=>exists t h u, visit ka Q a p z t h u /\ schedule ka (S Q) j t h u b e w
 end.
Lemma last_height ka Q q a p z b e w :
 schedule ka Q q a p z b e w -> p<=e.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z.
 - intros (_ & -> & _). lia.
 - intros (t & h & u & V & T).
   exact (Nat.le_trans _ _ _ (order_visit _ _ _ _ _ _ _ _ V) (IH _ _ _ _ T)).
Qed.
Lemma split_schedule ka Q q j a p z b e w :
 schedule ka Q (q+j) a p z b e w ->
 exists t h u, schedule ka Q q a p z t h u /\ schedule ka (Q+q) j t h u b e w.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z.
 - rewrite Nat.add_0_r. intro H. exists a,p,z. split;[repeat split|exact H].
 - intros (v & f & s & V & T).
   destruct (IH _ _ _ _ T) as (t & h & u & X & Y).
   exists t,h,u. split;[|rewrite Nat.add_succ_r;exact Y].
   exists v,f,s. exact (conj V X).
Qed.
Definition FundedBlock q :=
 forall n Fb i Q a p z b e w c,
 roomAt n (Q+q-1) -> e+3<=i -> schedule (level n) Q q a p z b e w ->
 stage n Fb i Q a p z c ->
 exists dst, c -[tm]->+ dst /\ stage n Fb i (Q+q) b e w dst.
Lemma one_visit : FundedBlock 1.
Proof.
 intros n Fb i Q a p z b e w c Room Cap (t & h & u & V & -> & -> & ->).
 replace (Q+1-1) with Q in Room by lia. rewrite Nat.add_1_r.
 exact (visit_step n Fb i Q a p z b e w c Room Cap V).
Qed.
Theorem append_visits q j : 1<=q -> 1<=j ->
 FundedBlock q -> FundedBlock j -> FundedBlock (q+j).
Proof.
 intros L U F G n Fb i Q a p z b e w c Room Cap S0 I.
 destruct (split_schedule _ _ q j _ _ _ _ _ _ S0) as (t & h & u & X & Y).
 pose proof (last_height _ _ _ _ _ _ _ _ _ Y) as M.
 destruct (F n Fb i Q a p z t h u c (earlier_room n (Q+q-1) (Q+(q+j)-1) ltac:(lia) Room) ltac:(lia) X I)
   as (mid & P & A).
 rewrite Nat.add_assoc in Room |- *.
 destruct (G n Fb i (Q+q) t h u b e w mid Room Cap Y A) as (dst & R & B).
 exists dst. exact (conj (progress_trans _ _ _ _ P R) B).
Qed.
Theorem funded_blocks q : 1<=q -> FundedBlock q.
Proof.
 intro L. induction L;[exact one_visit|].
 rewrite <-Nat.add_1_r. exact (append_visits _ 1 L (le_n _) IHL one_visit).
Qed.
End Far.
End lin3e540_blocks.

Module lin3e540_entry.
Import lin3e203_ret lin3e213_train lin3e371_end lin3e532_budget lin3e366_join lin3e371_drain lin3e35_kap lin3e359_end lin3e506_start lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi p4 lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue
 lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token
 lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund lin3h16_e512_range.payout lin3e280_gap.coin
 lin3e529_rows.quote lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast.
Definition firstHeight ka := throughD ka (depthD ka).
Lemma first_credit ka i h :
 (3*p4 i-power (next_size (P0K ka))-power (depthD ka)-power (firstHeight ka)<=Z.of_nat h)%Z ->
 creditAt i (firstHeight ka) h.
Proof.
 intro A. pose proof (depth_formula ka).
 assert (B:depthD ka<firstHeight ka) by (unfold firstHeight,throughD,endHeight;lia).
 pose proof (growth (next_size (P0K ka)) (firstHeight ka) ltac:(lia)).
 pose proof (growth _ _ B). unfold creditAt. pose proof (four_pos (firstHeight ka+3)). unfold power in *. rewrite <-!p4_eq in *. lia.
Qed.
Definition seedAmount ka j :=
 (p4 (S (firstHeight ka))<=Z.of_nat j)%Z /\
 (20<=ka -> lin3e506_start.reserve ka j).
End lin3e540_entry.

Module lin3e540_start.
Import lin3e525_depth lin3e529_join lin3e540_touch lin3e540_visit lin3e540_blocks lin3e540_entry lin3e526_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast.
Lemma before_visit ka Q q a p z w b e u :
 bills ka Q q z w -> visit ka (Q+q) a p w b e u ->
 schedule ka Q (S q) a p z b e u.
Proof.
 revert Q z. induction q as [|q IH];intros Q z.
 - intros -> V. rewrite Nat.add_0_r in V.
   exists b,e,u. split;[exact V|repeat split].
 - intros (s & A & B) V. exists a,p,s. split;[exact (regularVisit _ _ _ _ _ _ A)|].
   apply IH;[exact B|]. rewrite Nat.add_succ_r in V. exact V.
Qed.
Definition firstReturn ka j :=
 newRows [descriptor ka] [requestRow ka j] (atDate ka 3) (firstHeight ka).
End lin3e540_start.

Module lin3e541_weight.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition touchCount (a b:bool) :=
 match a,b with false,true=>1 | _,_=>0 end.
End lin3e541_weight.

Module lin3e542_clock.
Import lin3e20_zone lin3e223_place lin3e366_train lin3e233_mark lin3e233_train lin3e371_end lin3e521_scale lin3e227_start lin3e540_entry lin3e373_cost
 lin3e541_phase lin3e542_height.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast.
Definition heightFits (db:bool) p C :=
 if db then scales3 (S C) (p-2) else C+2<=p<=2*C+4.
Lemma unique_size P d e db p :
 heightFits db p (atDepth P d) -> heightFits db p (atDepth P e) -> d=e.
Proof.
 intros L U. destruct (Nat.lt_trichotomy d e) as [H|[H|H]];[pose proof (depth_lt P _ _ H)|exact H|pose proof (depth_lt P _ _ H)].
 all:destruct db;unfold heightFits,scales3,Pnx in *;lia.
Qed.
Lemma after_short_size p C :
 scales3 (S C) (p-2) ->
 heightFits false (sizeD (S C) (p-2)) C.
Proof. unfold heightFits,scales3,sizeD,lin3e233_train.z3. lia. Qed.
Lemma after_contact_size p C :
 spacing C p -> heightFits true (dbHeight C p) (Pnx C).
Proof. unfold spacing,heightFits,scales3,dbHeight,endHeight,Pnx,PEof. lia. Qed.
Definition origin (db:bool) d := if db then 4^d else 2*4^d.
Definition phaseAt ka Q db p z d :=
 1<=d /\ heightFits db p (atDepth (upperP ka) d) /\
 Q+4=origin db d+phaseSum z.
Lemma first_phase ka j :
 phaseAt ka 0 true (firstHeight ka) (zStart ka j) 1.
Proof. split;[lia|]. exact (conj (scales_jump ka) eq_refl). Qed.
End lin3e542_clock.

Module lin3e542_step.
Import lin3e20_zone lin3e223_place lin3e529_join lin3e521_scale lin3e540_visit lin3e541_phase lin3e541_weight lin3e542_height lin3e542_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast.
Theorem phase_step ka Q a p z b e w d :
 visit ka Q a p z b e w -> phaseAt ka Q a p z d ->
 phaseAt ka (S Q) b e w (d+touchCount a b) /\
 (a<>b -> Q+5=2*origin a d).
Proof.
 intros V. destruct V as [db p z w A|f ds row ss p r a b j e D Stop Scale|
    ds ss C x v p r Scan Space].
 - intros (L & Fit & T). split;[|tauto].
   assert (B:touchCount db db=0) by (destruct db;reflexivity).
   rewrite B,Nat.add_0_r. split;[exact L|]. split;[exact Fit|].
   rewrite (ordinary_sum _ _ _ _ A). lia.
 - intros (L & Fit & T).
   destruct (stop_size _ _ _ _ _ Stop) as [Size Age].
   rewrite D in Size. fold a b j in Size,Age. rewrite Size in Scale.
   pose proof (unique_size (upperP ka) d (S (length ds)) true p Fit Scale) as Eq.
   rewrite <-Eq in Age,Scale,Size. cbn [touchCount origin] in T |- *.
   split;[|intros;lia]. rewrite Nat.add_0_r. split;[exact L|]. split.
   + unfold e. rewrite Size. exact (after_short_size _ _ Scale).
   + unfold newRows. rewrite cleared_sum. cbn [origin]. lia.
 - intros (L & Fit & T).
   destruct (contact_size _ _ _ _ _ _ _ Scan) as [Size Age].
   assert (F:heightFits false p (atDepth (upperP ka) (length ds))).
   { rewrite <-Size. unfold spacing,PEof in Space. unfold heightFits. lia. }
   pose proof (unique_size _ _ _ _ _ Fit F) as Eq.
   rewrite <-Eq in Age,Size. cbn [touchCount origin] in T |- *.
   split;[|intros;lia]. rewrite Nat.add_1_r. split;[lia|]. split.
   + rewrite at_succ,<-Size. exact (after_contact_size _ _ Space).
   + rewrite refill_sum. unfold origin. rewrite Nat.pow_succ_r by lia. lia.
Qed.
End lin3e542_step.

Module lin3e543_form.
Import lin3e540_blocks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast.
Lemma concat_schedule ka Q q l a p z t h u b e w :
 schedule ka Q q a p z t h u -> schedule ka (Q+q) l t h u b e w ->
 schedule ka Q (q+l) a p z b e w.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z.
 - intros (-> & -> & ->). rewrite Nat.add_0_r. exact (fun H=>H).
 - intros (f & j & s & V & T) Y.
   exists f,j,s. split;[exact V|]. apply IH;[exact T|]. rewrite Nat.add_succ_r in Y. exact Y.
Qed.
End lin3e543_form.

Module lin3e545_date.
Import lin3e20_zone lin3e223_place lin3e521_scale lin3e540_visit lin3e540_blocks lin3e227_start lin3e540_entry lin3e541_weight lin3e542_height
 lin3e542_clock lin3e542_step lin3e545_layout lin3e545_build lin3e545_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR.
Theorem date_rows ka Q a p z b e w d :
 visit ka Q a p z b e w -> phaseAt ka Q a p z d ->
 built d (Q+4) z -> built (d+touchCount a b) (S Q+4) w.
Proof.
 intros V A T.
 pose proof (phase_step _ _ _ _ _ _ _ _ _ V A) as [_ E].
 destruct A as (D & F & B).
 destruct V as [db p z w A|f ds row ss p r a b j e K H Scale|ds ss C x v p r Scan Space].
 - replace (d+touchCount db db) with d by (destruct db;cbn [touchCount];lia).
   exact (regular_rows _ _ _ _ A _ _ T).
 - destruct (stop_size _ _ _ _ _ H) as [Size Age].
   rewrite K in Size. fold a j in Size. rewrite Size in Scale.
   pose proof (unique_size _ d _ true _ F Scale) as Y.
   subst d. cbn [touchCount]. rewrite Nat.add_0_r.
   exact (stopped_rows _ _ _ _ _ H _ _ T).
 - destruct (contact_size _ _ _ _ _ _ _ Scan) as [Size Age].
   assert (U:heightFits false p (atDepth (upperP ka) (length ds))).
   { rewrite <-Size. unfold heightFits. unfold spacing,PEof in Space. lia. }
   pose proof (unique_size _ _ _ _ _ F U) as Y. subst d.
   cbn [touchCount]. rewrite Nat.add_1_r.
   apply (contact_rows _ _ _ _ _ _ _ Scan);[|exact T].
   specialize (E ltac:(discriminate)). unfold origin in E. change (S (Q+4)=4*4^length ds). lia.
Qed.
Definition allRows ka Q a p z d :=
 phaseAt ka Q a p z d /\ built d (Q+4) z.
Theorem mixed_rows ka Q q a p z d b e w :
 allRows ka Q a p z d -> schedule ka Q q a p z b e w ->
 exists f, allRows ka (Q+q) b e w f.
Proof.
 revert Q a p z d. induction q as [|q IH];intros Q a p z d I T.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r. exists d. exact I.
 - destruct T as (u & g & v & V & Y). destruct I as [P B].
   rewrite Nat.add_succ_r.
   exact (IH (S Q) u g v _ (conj (proj1 (phase_step _ _ _ _ _ _ _ _ _ V P))
       (date_rows _ _ _ _ _ _ _ _ _ V P B)) Y).
Qed.
Theorem layout_at ka q j b e w :
 schedule ka 0 q true (firstHeight ka) (zStart ka j) b e w ->
 exists d, allRows ka q b e w d.
Proof.
 intro T. apply (mixed_rows ka 0 q true (firstHeight ka) (zStart ka j) 1 b e w);[|exact T].
 split;[exact (first_phase _ _)|].
 split;[split;[lia|split;reflexivity]|exact I].
Qed.
End lin3e545_date.

Module lin3e548_required.
Import lin3e41_tow lin3e223_place lin3e525_tick lin3e526_child lin3e299_loose lin3e540_cross lin3e540_touch lin3e540_visit lin3e540_blocks
 lin3e544_head lin3e546_gate lin3e544_restore lin3e548_max.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Lemma rise_limit ka Q P z w :
 6<=ka -> P=upperP ka -> Rise P (atDate ka Q) z w ->
 rootShape ka Q z -> rootLimit ka Q.
Proof.
 intros K E V. remember (atDate ka Q) as r eqn:R.
 destruct V as [P r L M V|f r rs G b t H F|f r rs g t H F T|f r rs g gf t u H F T L A];subst r.
 - intros (rs & G & a & b & t & X & _). discriminate.
 - intro I. exact (any_budget _ _ _ _ _ _ _ _ K E H I).
 - intro I. exact (any_budget _ _ _ _ _ _ _ _ K E H I).
 - intro I. exact (any_budget _ _ _ _ _ _ _ _ K E H I).
Qed.
Lemma contact_limit ka Q P ds ss C x v :
 6<=ka -> P=upperP ka -> descend P ds ss (atDate ka Q) C x v ->
 rootShape ka Q (zoneT ds ss [loose C v]) -> rootLimit ka Q.
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [w x v G B T|w ds ss r rs G g gf C x v s H A];subst.
 - cbn [zoneT]. rewrite E. intro J. exact (False_rect _ (root_lone _ _ _ J)).
 - intro I. exact (any_budget _ _ _ _ _ _ _ _ K E (proj1 (proj1 H)) I).
Qed.
Theorem necessary ka Q a p z b e w :
 6<=ka -> visit ka Q a p z b e w -> rootShape ka Q z -> rootLimit ka Q.
Proof.
 intros K V. destruct V as [db p z w A|f ds row ss p r a b j e D Stop Scale|
   ds ss C x v p r Scan Space].
 - exact (rise_limit _ _ _ _ _ K eq_refl A).
 - destruct row as [[[rs G] [g|]] [gf|]];try solve [destruct ds;contradiction].
   assert (H:charged f r rs G g gf) by (destruct ds;exact (proj1 Stop)).
   intro I. exact (any_budget _ _ _ _ _ _ _ _ K D (proj1 (proj1 H)) I).
 - exact (contact_limit _ _ _ _ _ _ _ _ K eq_refl Scan).
Qed.
Theorem scheduled_limit ka Q q a p z b e w :
 6<=ka -> rootShape ka Q z -> schedule ka Q (S q) a p z b e w ->
 rootLimit ka (Q+q).
Proof.
 intro K. revert Q a p z. induction q as [|q IH];intros Q a p z I (f & h & u & V & T).
 - rewrite Nat.add_0_r. exact (necessary _ _ _ _ _ _ _ _ K V I).
 - rewrite Nat.add_succ_r.
   exact (IH (S Q) f h u (visit_root _ _ _ _ _ _ _ _ K V I) T).
Qed.
End lin3e548_required.

Module lin3e551_move.
Import lin3e41_tow lin3e223_place lin3e544_head lin3e544_restore lin3e540_visit lin3e540_touch lin3e540_cross lin3e542_clock lin3e541_phase
 lin3e526_stop lin3e529_join lin3e539_unwind lin3e281_clear lin3e551_read lin3e299_loose lin3e551_stamp lin3e542_height.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR.
Lemma last_short ka Q f row ss p d :
 dP f=upperP ka -> stops f [] row ss (atDate ka Q) ->
 phaseAt ka Q true p (zoneT [f] (row::ss) []) d ->
 heightFits true p (atDepth (upperP ka) 1) -> Q=3.
Proof.
 intros E H (_ & F & U) W. pose proof (unique_size _ _ _ _ _ F W) as B. subst d.
 pose proof (proj2 (stop_size _ _ _ _ _ H)) as V.
 change (S (phaseSum (zoneT [f] (row::ss) []))=4) in V.
 change (Q+4=4+phaseSum (zoneT [f] (row::ss) [])) in U. lia.
Qed.
Lemma sent_contact ka Q P ds ss C x v y :
 6<=ka -> P=upperP ka -> descend P ds ss (atDate ka Q) C x v ->
 rootShape ka Q (zoneT ds ss [loose C v]) ->
 sent ka Q (zoneT ds ss [loose C v]) (refill ds ss (atDate ka Q) y).
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [w x v G B T|w ds ss r rs G g gf C x v s H A];subst.
 - cbn [zoneT]. rewrite E. intro J. exact (False_rect _ (root_lone _ _ _ J)).
 - intro I. exact (sent_charged ka Q w rs G g gf _ _ K E H I).
Qed.
Theorem sent_visit ka Q a p z b e w d :
 6<=ka -> 4<=Q -> visit ka Q a p z b e w ->
 rootShape ka Q z -> phaseAt ka Q a p z d -> sent ka Q z w.
Proof.
 intros K B V. destruct V as [db p z w A|f ds row ss p r a b j e D Stop Scale|
   ds ss C x v p r Scan Space].
 - intros I _. exact (sent_rise _ _ _ _ _ K eq_refl A I).
 - intros I H. destruct ds as [|h ds].
   + pose proof (proj1 (stop_size _ _ _ _ _ Stop)) as X. rewrite D in X.
     fold a j in X. rewrite X in Scale.
     pose proof (last_short ka Q f row ss p d D Stop H Scale). lia.
   + destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
     unfold newRows,a,b. cbn [cleared zoneT].
     exact (sent_charged ka Q f rs G g gf _ _ K D (proj1 Stop) I).
 - intros I _. exact (sent_contact ka Q _ ds ss C x v _ K eq_refl Scan I).
Qed.
End lin3e551_move.

Module lin3e551_path.
Import lin3e288_reserve lin3e27_geo lin3e38_k2 lin3e257_forget lin3e257_measured lin3e259_index lin3e504_hist lin3e223_place lin3e544_head
 lin3e544_restore lin3e540_blocks lin3e542_clock lin3e542_step lin3e541_weight lin3e551_read lin3e551_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR.
Definition sight ka Q z : input := (due ka Q,visible z).
Definition fundedHead ka w := rich (upperP ka) (snd (fst (fst (visible w)))).
Lemma sight_step ka Q z w : 6<=ka -> sent ka Q z w ->
 sight ka (S Q) w=moveR (lowD ka 3) (sight ka Q z).
Proof.
 intros K [Y _]. unfold sight,moveR. cbn [fst snd]. f_equal.
 - change (due ka (S Q)=(lam2*due ka Q+kap2K ka)%Z). exact (due_step ka Q K).
 - exact Y.
Qed.
Local Opaque lin3h15_e504_hist.due moveR.
Lemma sight_path ka Q q a p z b e w d :
 6<=ka -> 4<=Q -> schedule ka Q q a p z b e w ->
 rootShape ka Q z -> phaseAt ka Q a p z d ->
 sight ka (Q+q) w=atR (lowD ka 3) q (sight ka Q z).
Proof.
 intros K B T. revert Q a p z d B T.
 induction q as [|q IH];intros Q a p z d B T R D.
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. reflexivity.
 - destruct T as (g & h & t & V & U).
   replace (Q+S q) with (S Q+q) by lia.
   rewrite (IH (S Q) g h t (d+touchCount a g) ltac:(lia) U (visit_root _ _ _ _ _ _ _ _ K V R)
     (proj1 (phase_step _ _ _ _ _ _ _ _ _ V D))).
   rewrite (sight_step _ _ _ _ K (sent_visit _ _ _ _ _ _ _ _ _ K B V R D)).
   unfold atR. rewrite Nat.iter_succ_r. reflexivity.
Qed.
Theorem funded_four ka Q a p z b e w d :
 6<=ka -> 4<=Q -> Q mod 4=0 -> schedule ka Q 4 a p z b e w ->
 rootShape ka Q z -> phaseAt ka Q a p z d -> fundedHead ka w.
Proof.
 intros K B A T R D.
 destruct T as (f & h & t & V & g & i & y & U & l & j & v & W & m & k & s & X & _ & _ & ->).
 pose proof (visit_root _ _ _ _ _ _ _ _ K V R) as R1.
 pose proof (visit_root _ _ _ _ _ _ _ _ K U R1) as R2.
 pose proof (visit_root _ _ _ _ _ _ _ _ K W R2) as R3.
 pose proof (proj1 (phase_step _ _ _ _ _ _ _ _ _ V D)) as D1.
 pose proof (proj1 (phase_step _ _ _ _ _ _ _ _ _ U D1)) as D2.
 pose proof (proj1 (phase_step _ _ _ _ _ _ _ _ _ W D2)) as D3.
 apply (proj2 (sent_visit ka (S (S (S Q))) _ _ _ _ _ _ _ K ltac:(lia) X R3 D3)).
 rewrite (proj1 (root_visible _ _ _ R3)).
 unfold clockAt. symmetry. apply (Nat.mod_unique _ _ (Q/4));pose proof (Nat.div_mod Q 4 ltac:(lia));lia.
Qed.
End lin3e551_path.

Module lin3e551_gap.
Import lin3e41_tow lin3e288_reserve lin3e213_train lin3e27_geo lin3e38_k2 lin3e549_fee lin3e257_budget lin3e257_forget lin3e549_field
 lin3e257_measured lin3e259_index lin3e504_hist lin3e534_land lin3e223_place lin3e549_bounds lin3e549_second lin3e544_head lin3e540_blocks
 lin3e542_clock lin3e551_read lin3e551_path.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR.
Definition launch u := 4*S (S u).
Definition restoredHead ka u w :=
 exists G, visible w=(markerAt 2 (launch u),G,None,None) /\
   rich (upperP ka) G /\ Z.of_N G=normalGap ka u.
Lemma base_fields ka u z :
 rootShape ka (4*u) z -> exists G, visible z=(2*u,G,None,None).
Proof.
 intro H. destruct (root_visible _ _ _ H) as [A B].
 unfold clockAt in A. rewrite Nat.mul_comm,Nat.mod_mul in A by lia.
 rewrite (proj1 (markers_four u)) in B.
 destruct (visible z) as [[[m G] [a|]] [b|]];try discriminate.
 exists G. cbn [markers] in B. subst m. reflexivity.
Qed.
Lemma core_id d ka u :
 dlam d=lam2 -> dkap d=kap2K ka ->
 cycleCore d (due ka 0) (4*u+3) (2*u+1)=core0 ka u.
Proof. intros L U. unfold cycleCore. rewrite L,U. reflexivity. Qed.
Local Opaque core0 lin3h15_e504_hist.due fromRow.
Lemma start_sight ka u G z :
 6<=ka -> visible z=(2*S u,G,None,None) ->
 sight ka (4*S u) z=cycleInput (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G.
Proof.
 intros K Y. unfold sight,cycleInput. rewrite Y.
 replace (2*S u) with (S (2*u+1)) by lia.
 replace (4*S u) with (S (4*u+3)) by lia.
 rewrite <-(starting_at ka (S (4*u+3)) K). reflexivity.
Qed.
Lemma restored_token d x :
 rich (dP d) (paidGap d x) -> Z.of_N (paidGap d x)=(fromRow d x-2)%Z.
Proof.
 unfold paidGap,rich. generalize (fromRow d x). intro v. intro B.
 pose proof (lin3e213_train.four_pos (dP d)) as U.
 assert (0<Z.of_N (Z.to_N v-2))%Z by nia. lia.
Qed.
Lemma gap_restored ka u a p z b e w d :
 6<=ka -> schedule ka (4*S u) 4 a p z b e w ->
 rootShape ka (4*S u) z -> phaseAt ka (4*S u) a p z d ->
 restoredHead ka u w.
Proof.
 intros K T R D.
 pose proof (sight_path ka (4*S u) 4 _ _ _ _ _ _ _ K ltac:(lia) T R D) as E.
 pose proof (funded_four ka (4*S u) _ _ _ _ _ _ _ K ltac:(lia)
    ltac:(rewrite Nat.mul_comm;apply Nat.mod_mul;lia) T R D) as B.
 destruct (base_fields _ _ _ R) as [G V].
 rewrite (start_sight _ _ _ _ K V) in E.
 destruct (fields_cycle (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G
   ltac:(change (2<=lam2)%Z;unfold lam2;lia) ltac:(lia)) as (_ & _ & A & _).
 rewrite A in E. apply (f_equal (@snd Z fields)) in E.
 cbn [sight cycleInput snd] in E.
 rewrite (core_id (lowD ka 3) ka u eq_refl eq_refl) in E.
 set (v:=core0 ka u) in *.
 exists (paidGap (lowD ka 3) v). split.
 - unfold launch. rewrite (proj1 (markers_four (S (S u)))),E.
   replace (2*S (S u)) with (S (S (S (2*u+1)))) by lia. reflexivity.
 - unfold fundedHead in B. rewrite E in B. cbn [fst snd] in B.
   split;[exact B|]. exact (restored_token (lowD ka 3) v B).
Qed.
End lin3e551_gap.

Module lin3e552_keep.
Import lin3e530_ledger lin3e11_inv lin3e34_tr lin3e545_layout lin3e544_head lin3e552_scan lin3e552_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e257_gate.outR.
Lemma read_record P l k r u rs G a b t :
 recorded P l k r u (lvOf P (rs,G,a,b)::t) ->
 rs=ledger l k r u (length rs) /\ length rs<=u /\ u<=2*length rs+spare a.
Proof.
 intros (us & U & i & j & s & Eq & F & X).
 change ((gapsOf P rs++[G],a,b)::t=(gapsOf P us++[U],i,j)::s) in Eq.
 injection Eq as L -> -> _.
 apply (f_equal (@removelast N)) in L. rewrite !removelast_last in L.
 symmetry in L. pose proof (uniquely_read _ _ _ F L). subst us. exact X.
Qed.
Lemma drop_solid P r rs :
 solid P (newL P r rs) -> solid P (removelast (newL P r rs)).
Proof.
 generalize (newL P r rs). intros [|a t] H;[constructor|].
 unfold solid in *. assert (J:a::t<>[]) by discriminate. rewrite (app_removelast_last 0%Z J) in H.
 apply Forall_app in H. exact (proj1 H).
Qed.
Theorem keep_record P l k r u z w :
 (2<=l)%Z -> recorded P l k r u z ->
 observed P (inputAt l k r u) z w -> recorded P l k r (S u) w.
Proof.
 intros L A V. destruct V as [G a|f rs G b t F g c v D B|f rs G g b t F c v D B].
 - destruct A as (rs & G0 & a0 & b & t & E & _). discriminate.
 - destruct (read_record _ _ _ _ _ _ _ _ _ _ A) as (Y & H & U).
   pose proof (proj2 (budget_solid _ _ _ B)) as X. rewrite D in X.
   exists (newL P (inputAt l k r u) rs),F,(Some g),c,v.
   split;[reflexivity|]. split;[exact X|]. rewrite more. split.
   + pose proof (rewrite_ledger l k r L u (length rs) P H) as J. rewrite <-Y in J. exact J.
   + cbn [spare] in *. lia.
 - destruct (read_record _ _ _ _ _ _ _ _ _ _ A) as (Y & H & U).
   pose proof (proj2 (budget_solid _ _ _ B)) as X. rewrite D in X.
   exists (removelast (newL P (inputAt l k r u) rs)),F,(@None N),c,v.
   split;[reflexivity|]. split;[apply drop_solid;exact X|]. rewrite same. split.
   + pose proof (drop_ledger l k r L u (length rs) P H) as J. rewrite <-Y in J. exact J.
   + cbn [spare] in *. lia.
Qed.
End lin3e552_keep.

Module lin3e554_after.
Import lin3e540_entry lin3e227_start lin3e540_blocks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Definition afterFirst ka Q z :=
 exists j b w p f, schedule ka 0 4 true (firstHeight ka) (zStart ka j) false p w /\
   4<=Q /\ schedule ka 4 (Q-4) false p w b f z.
End lin3e554_after.

Module lin3e556_head.
Import lin3e525_tick lin3e257_gate lin3e257_forget lin3e255_tick lin3e257_measured lin3e259_index lin3e505_pay lin3e223_place lin3e549_bounds
 lin3e549_second lin3e551_gap lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition expected ka u :=
 snd (atR (lowD ka 3) 3 (due ka (launch u),
     (markerAt 2 (launch u),Z.to_N (normalGap ka u),None,None))).
Definition rootGate ka u :=
 match expected ka u with
 | (m,G,Some g,Some gf) =>
    G=sixGap (upperP ka) /\ (4100<=g)%N /\
    exists i j k, enough (root ka i j k) (exitPay ka (callDate u) m) g gf
 | _=>False
 end.
End lin3e556_head.

Module lin3e557_fields.
Import lin3e41_tow lin3e271_full lin3e288_reserve lin3e525_tick lin3e257_gate lin3e257_budget lin3e257_forget lin3e257_measured lin3e505_pay
 lin3e534_land lin3e223_place lin3e549_second lin3e505_step lin3e551_gap lin3e504_hist lin3e556_head lin3e507_seq.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition rootAge u := 2*S (S u).
Lemma three_updates ka q v : 6<=ka ->
 snd (atR (lowD ka 3) 3 (due ka q,v))=
 advance ka (S (S q)) (advance ka (S q) (advance ka q v)).
Proof.
 intro K. unfold lin3h15_e505_step.advance.
 rewrite !due_step by exact K. reflexivity.
Qed.
Lemma three_slots f a b c d G :
 localNext f c (localNext f b (localNext f a (d,G,None,None))) =
 (S (S d),sixGap (dP f),Some (train_cost (dP f) (outR f b (S d)) (outR f c (S d))),
   Some (save (dP f) G (outR f a d) (outR f b (S d)))).
Proof. reflexivity. Qed.
Local Transparent lin3h15_e505_pay.exitPay.
Lemma request_fields ka u : 6<=ka ->
 let d:=rootAge u in let P:=upperP ka in let G:=Z.to_N (normalGap ka u) in
 expected ka u=(S (S d),sixGap P,Some (fee ka d),
   Some (save P G (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)))).
Proof.
 intros K d P G. unfold expected,launch. rewrite three_updates by exact K.
 rewrite (proj1 (markers_four (S (S u)))).
 replace (4*S (S u)) with (2*d) by (unfold d,rootAge;lia).
 replace (S (S (2*d))) with (2*d+2) by lia. replace (S (2*d)) with (2*d+1) by lia.
 unfold lin3h15_e505_step.advance. fold d. rewrite three_slots. unfold lin3h16_e507_seq.fee,train_cost,lin3h15_e505_pay.exitPay. reflexivity.
Qed.
End lin3e557_fields.

Module lin3e558_chain.
Import lin3e549_bounds lin3e540_entry lin3e227_start lin3e540_start lin3e540_blocks lin3e476_step lin3e558_action.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Fixpoint rowActions P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, actionAt P (f u) a p z h i v /\
      rowActions P f (S u) l h i v b e w
 end.
Definition byCall ka j u a p z :=
 schedule ka 4 (callDate u-4) false (jump_at ka) (firstReturn ka j) a p z.
Definition openingFour ka j :=
 schedule ka 0 4 true (firstHeight ka) (zStart ka j)
   false (jump_at ka) (firstReturn ka j).
End lin3e558_chain.

Module lin3e559_bill.
Import lin3e540_entry lin3e540_touch lin3e529_rows lin3e526_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition firstValue k j := fst (quote [descriptor k] [requestRow k j] (atDate k 3) (firstHeight k)).
Definition firstToken k j := Z.to_nat (firstValue k j).
End lin3e559_bill.

Module lin3e559_prefix.
Import lin3e540_blocks lin3e540_visit lin3e525_depth lin3e514_place lin3e559_bill.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma regular_schedule k Q q z w :
 bills k Q q z w -> forall b e,schedule k Q q b e z b e w.
Proof.
 revert Q z. induction q as [|q IH];intros Q z F b e.
 - subst. cbn [bills] in F. exact (conj eq_refl (conj eq_refl F)).
 - destruct F as (v & V & T). exists b,e,v.
   exact (conj (regularVisit k Q b e z v V) (IH _ _ T b e)).
Qed.
Definition firstAbove k j := [placed k 2 (firstToken k j)].
End lin3e559_prefix.

Module lin3e559_entry.
Import Individual62 lin3e549_bounds lin3e540_entry lin3e540_touch lin3e227_start lin3e540_start lin3e540_blocks lin3e554_after lin3e543_form
 lin3e476_step lin3r_rules lin3e91_chain lin3e221_loop lin3e558_chain lin3e559_bill lin3e514_link lin3e559_prefix.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Definition atHandoff n i src j :=
 let k:=level n in
 seedAmount k j /\ loaded k (firstToken k j) /\ openingFour k j /\
 exists z, byCall k j 0 false (jump_at k) z /\ List.tl z=firstAbove k j /\
 exists c, src -[tm]->+ c /\ stage n (Fb1R (S n)) i (callDate 0) false (jump_at k) z c.
Definition runsCalls n i src j :=
 let k:=level n in forall u b e y,
 e+3<=i -> byCall k j u b e y ->
 exists c, src -[tm]->+ c /\ stage n (Fb1R (S n)) i (callDate u) b e y c.
Lemma call_span k j u b e z :
 openingFour k j -> byCall k j u b e z ->
 afterFirst k (callDate u) z /\
 schedule k 0 (callDate u) true (firstHeight k) (zStart k j) b e z.
Proof.
 intros O T. split.
 - exists j,b,(firstReturn k j),(jump_at k),e. split;[exact O|].
   split;[unfold callDate;lia|exact T].
 - unfold openingFour in O. unfold byCall in T.
   pose proof (concat_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ O T) as D.
   replace (4+(callDate u-4)) with (callDate u) in D by (unfold callDate;lia). exact D.
Qed.
End Far.
End lin3e559_entry.

Module lin3e560_request.
Import Individual62 lin3e540_visit lin3e558_action lin3e521_scale.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma order_action P r a p z b e w :
 actionAt P r a p z b e w -> p<=e.
Proof.
 intro V. destruct V.
 - lia.
 - exact (Nat.lt_le_incl _ _ (short_grows j p)).
 - unfold dbHeight,lin3e371_end.endHeight. lia.
Qed.
End lin3e560_request.

Module lin3e562_move.
Import lin3e41_tow lin3e525_tick lin3e545_layout lin3e41_cyc lin3e551_read lin3e257_forget lin3e562_exit lin3e257_budget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e553_scan.upperAmount
 lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill
 lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageBase.
Local Transparent lin3e257_exit.exitR.
Lemma read_rise d P r z w :
 Rise P r z w -> P=dP d -> paidLedger d r z -> phaseR (visible w)<>0 ->
 phaseR (visible w)=S (phaseR (visible z)) /\
 visible w=localNext d r (visible z) /\ tl w=tl z.
Proof.
 intro T. destruct T as [P r L D H|f r rs G b t A B|f r rs g t A B F|
   f r rs g gf t v A B F J U];intros E [I Y] N.
 - contradiction.
 - rewrite E in Y |- *. specialize (Y rs G None b t eq_refl). unfold lastPaid in Y.
   unfold plS. rewrite !visible_row,more,Y. destruct b;repeat split.
 - rewrite E in Y |- *. specialize (Y rs (sixGap (dP d)) (Some g) None t eq_refl).
   unfold lastPaid in Y. unfold mgS. rewrite !visible_row,same,Y. repeat split.
 - contradiction.
Qed.
End lin3e562_move.

Module lin3e564_forward.
Import lin3e525_tick lin3e551_read lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e227_upper.tollL.
Local Transparent lin3e257_exit.exitR.
Lemma active_rise P r z w : Rise P r z w -> z<>[] ->
 phaseR (visible z)<>3 -> phaseR (visible w)<>0.
Proof.
 intros V. destruct V as [P r B C D|d r rs G b t A B|d r rs g t A B F|d r rs g gf t v A B F J T];
  intros H0' U;try contradiction;try discriminate.
 destruct b;discriminate.
Qed.
End lin3e564_forward.

Module lin3e565_chain.
Import lin3e560_request lin3e558_chain.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e227_upper.tollL
 lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Lemma actions_order P f u q a p z b e w :
 rowActions P f u q a p z b e w -> p<=e.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z V.
 - destruct V as (_ & -> & _). lia.
 - destruct V as (d & g & v & T & A).
   exact (Nat.le_trans _ _ _ (order_action _ _ _ _ _ _ _ _ T) (IH _ _ _ _ A)).
Qed.
End lin3e565_chain.

Module lin3e570_row.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate lin3e562_exit lin3e558_quiet lin3e552_scan lin3e552_keep lin3e552_start lin3e551_read
 lin3e569_scan lin3e569_track.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad outR lin3e553_scan.upperAmount
 lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lin3e39_inst.lamT
 lin3e39_inst.kapT.
Local Transparent lin3e257_exit.exitR.
Definition rowIn d := inputAt (dlam d) (dkap d).
Definition rowList d r h := ledger (dlam d) (dkap d) r h (h/2).
Definition rowPrice d r h := passAt (dlam d) (dkap d) r h (h/2).
Definition rowFund d r h := fundedScan d (rowIn d r h) (rowList d r h).
Definition present d r h z :=
 onLedger (dP d) (dlam d) (dkap d) r h z /\ stocked (dP d) (dM d) z.
Local Transparent lastPaid.
Lemma price_position d r h : (2<=dlam d)%Z ->
 lastPaid (dP d) (rowIn d r h) (rowList d r h)=rowPrice d r h /\
 outR d (rowIn d r h) (length (rowList d r h))=rowPrice d r h.
Proof.
 intro L. split.
 - apply last_ledger;[exact L|pose proof (Nat.Div0.mul_div_le h 2);lia].
 - unfold rowList,ledger. rewrite map_length,seq_length. reflexivity.
Qed.
Lemma pay_book d r h z :
 (2<=dlam d)%Z -> present d r h z -> paidLedger d (rowIn d r h) z.
Proof.
 intros L [[R C] _]. split.
 - destruct R as (rs & G & a & b & t & -> & _). discriminate.
 - intros rs G a b t E. subst z.
   destruct (read_record _ _ _ _ _ _ _ _ _ _ R) as [Y _].
   unfold exactCount in C. rewrite visible_row in C.
   assert (B:length rs=h/2).
   { pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
     destruct a;cbn [spare] in C;lia. }
   rewrite B in Y. rewrite Y.
   destruct (price_position d r h L) as [A D]. exact (eq_trans A (eq_sym D)).
Qed.
Lemma hold_row d r h z w :
 (2<=dlam d)%Z -> present d r h z -> observed (dP d) (rowIn d r h) z w ->
 stocked (dP d) (dM d) w -> present d r (S h) w.
Proof.
 intros L [[R C] B] V W. split;[split|exact W].
 - exact (keep_record _ _ _ _ _ _ _ L R V).
 - refine (keep_count _ _ _ _ _ _ C V).
   destruct R as (rs & G & a & b & t & -> & _). discriminate.
Qed.
End lin3e570_row.

Module lin3e570_quiet.
Import lin3e41_tow lin3e525_tick lin3e257_forget lin3e257_budget lin3e562_move lin3e558_action lin3e558_quiet lin3e558_chain lin3e552_scan
 lin3e551_read lin3e569_track lin3e564_forward lin3e570_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e553_scan.upperAmount
 lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lin3e39_inst.lamT
 lin3e39_inst.kapT.
Local Transparent lin3e257_exit.exitR.
Lemma row_quiet d r h z :
 rowFund d r h -> present d r h z -> phaseR (visible z)<>3 ->
 exists w,Rise (dP d) (rowIn d r h) z w /\ present d r (S h) w /\
   tl w=tl z /\ visible w=localNext d (rowIn d r h) (visible z).
Proof.
 intros [B M] A H.
 pose proof (proj1 (proj2 (proj1 B))) as L.
 pose proof (pay_book _ _ _ _ L A) as Y.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 A)) as (G & a & b & t & -> & J).
 assert (F:settled d (rowIn d r h) (rowList d r h) a).
 { split;[exact B|destruct a;[exact M|exact I]]. }
 destruct (quiet_rise _ _ _ _ _ _ _ H (proj2 A) F) as (w & V & S0 & T).
 pose proof (active_rise _ _ _ _ V (proj1 Y) H) as N.
 exists w. split;[exact V|]. split.
 - exact (hold_row _ _ _ _ _ L A (see_rise _ _ _ _ V) S0).
 - exact (conj T (proj1 (proj2 (read_rise d _ _ _ _ V eq_refl Y N)))).
Qed.
Definition slot3 d r h G :=
 localNext d (rowIn d r (S (S h)))
  (localNext d (rowIn d r (S h)) (localNext d (rowIn d r h) (h/2,G,None,None))).
Theorem row_three d r h G z a p :
 (forall u,h<=u<h+3 -> rowFund d r u) ->
 present d r h z -> visible z=(h/2,G,None,None) ->
 exists w,rowActions (dP d) (rowIn d r) h 3 a p z a p w /\ present d r (h+3) w /\
   tl w=tl z /\ visible w=slot3 d r h G.
Proof.
 intros F A E.
 destruct (row_quiet _ _ _ _ (F h ltac:(lia)) A ltac:(rewrite E;discriminate)) as (w & W & B & T & J).
 rewrite E in J.
 destruct (row_quiet _ _ _ _ (F (S h) ltac:(lia)) B ltac:(rewrite J;discriminate)) as (v & V & C & U & K).
 rewrite J in K.
 destruct (row_quiet _ _ _ _ (F (S (S h)) ltac:(lia)) C ltac:(rewrite K;discriminate))
   as (y & Y & D & X & L).
 rewrite K in L. rewrite U,T in X. replace (h+3) with (S (S (S h))) by lia.
 exists y. split;[|exact (conj D (conj X L))].
 exists a,p,w. split;[apply onward;exact W|].
 exists a,p,v. split;[apply onward;exact V|].
 exists a,p,y. split;[apply onward;exact Y|]. repeat split;reflexivity.
Qed.
End lin3e570_quiet.

Module lin3e570_slots.
Import lin3e530_ledger lin3e41_tow lin3e271_full lin3e288_reserve lin3e525_tick lin3e526_scan lin3e34_tr lin3e551_read lin3e569_track lin3e557_fields
 lin3e562_fields lin3e565_pass lin3e570_row lin3e570_quiet.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e553_scan.upperAmount
 lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e39_inst.lam3 lin3e39_inst.kap3K
 lin3e562_history.lastAt lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT train_cost save lin3e257_div.token lin3e230_cost.thirdGap
 lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition feeAt d r h := train_cost (dP d) (rowPrice d r (S h)) (rowPrice d r (S (S h))).
Definition savedAt d r h G := save (dP d) G (rowPrice d r h) (rowPrice d r (S h)).
Definition sentAt d r h G :=
 further (dP d) (rowPrice d r (h+3)) (feeAt d r h) (savedAt d r h G).
Definition keptAt d r h := returnGap (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Lemma row_slots d r h G :
 h mod 4=1 ->
 slot3 d r h G=((h+3)/2,sixGap (dP d),Some (feeAt d r h),Some (savedAt d r h G)).
Proof.
 intro H. destruct (slot_offsets h H) as (A & B & C).
 unfold slot3. rewrite three_slots. replace (h+3) with (S (S (S h))) by lia.
 unfold feeAt,savedAt,rowPrice. rewrite <-A,<-B,<-C. reflexivity.
Qed.
Lemma row_view d r h z G a b :
 present d r h z -> visible z=(h/2,G,a,b) ->
 z=lvOf (dP d) (rowList d r h,G,a,b)::tl z.
Proof.
 intros A E. destruct (ledger_shape _ _ _ _ _ _ (proj1 A)) as (g & i & j & t & -> & H).
 rewrite visible_row in E. injection E as _ -> -> ->. reflexivity.
Qed.
Lemma row_slots_paid d r h : rowFund d r h ->
 scanned d (rowIn d r h) (rowList d r h).
Proof.
 intros [B M]. split;[exact B|]. split;[exact M|].
 destruct (price_position d r h (proj1 (proj2 (proj1 B)))) as [F J]. exact (eq_trans F (eq_sym J)).
Qed.
Lemma row_clock d r h z G :
 present d r h z -> (exists m,visible z=(m,G,None,None)) ->
 visible z=(h/2,G,None,None).
Proof.
 intros A (m & E). destruct (ledger_shape _ _ _ _ _ _ (proj1 A)) as (g & a & b & t & -> & B).
 rewrite visible_row in E |- *. unfold ledger in *. rewrite map_length,seq_length in E |- *.
 injection E as <- -> -> ->. reflexivity.
Qed.
End lin3e570_slots.

Module lin3e570_tune.
Import lin3e41_tow lin3e257_gate lin3e558_chain.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e227_upper.tollL lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e252_amount.budget4
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition permits d x g :=
 exists f,LvD f /\ dP f=dP d /\ dlam f=dlam d /\ dkap f=dkap d /\
    dcl f=dcl d /\ dlo f=dlo d /\ dM f=dM d /\ dD0 f=dD0 d /\ lands f x g.
Lemma row_join P f u q n a p z d g v b e w :
 rowActions P f u q a p z d g v -> rowActions P f (u+q) n d g v b e w ->
 rowActions P f u (q+n) a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z T Y.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r in Y. exact Y.
 - destruct T as (c & i & t & V & R).
   exists c,i,t. split;[exact V|]. apply (IH (S u) c i t R).
   replace (S u+q) with (u+S q) by lia. exact Y.
Qed.
End lin3e570_tune.

Module lin3e570_block.
Import lin3e41_tow lin3e549_fee lin3e39_link lin3e552_max lin3e566_core lin3e566_stream lin3e570_row lin3e570_slots lin3e570_tune lin3e561_cash.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e271_full.train_cost lin3e288_reserve.save
 lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition blockPaid d r h :=
 (forall u,localDate h<=u<localDate h+4 -> rowFund d r u) /\
 permits d (rowPrice d r (localDate h+3)) (feeAt d r (localDate h)).
Lemma block_lv d r h : blockPaid d r h -> LvD d.
Proof.
 intros [F _]. exact (proj1 (proj1 (F (localDate h) ltac:(lia)))).
Qed.
Lemma price_bounds d r h : rowFund d r h -> (0<=rowPrice d r h<=dM d)%Z.
Proof.
 intros [B M]. rewrite <-(proj1 (price_position d r h (proj1 (proj2 (proj1 B))))).
 exact (conj (credited _ _ _ B) (last_bounded _ _ _ B)).
Qed.
Lemma row_diagonal d r h :
 (2<=dlam d)%Z ->
 let x:=rowCore d r h in let u:=localDate h in let l:=dlam d in let c:=dkap d in
 rowPrice d r u=reG l c x /\ rowPrice d r (S u)=rbG l c x /\
 rowPrice d r (S (S u))=rcG l c x /\ rowPrice d r (u+3)=rdG l c x.
Proof. exact (diagonal (dlam d) (dkap d) r h). Qed.
Lemma kept_gap d r h : (2<=dlam d)%Z -> keptAt d r (localDate h)=rowGap d r h.
Proof.
 intro L. destruct (row_diagonal d r h L) as (_ & B & C & E).
 unfold keptAt,feeAt. rewrite B,C,E. reflexivity.
Qed.
Lemma sent_gap d r h G :
 (2<=dlam d)%Z -> sentAt d r (localDate h) G=toRow d (rowCore d r h) G.
Proof.
 intro L. destruct (row_diagonal d r h L) as (A & B & C & E).
 unfold sentAt,feeAt,savedAt. rewrite A,B,C,E. reflexivity.
Qed.
End lin3e570_block.

Module lin3e570_ready.
Import lin3e41_tow lin3e42_fast lin3e566_core lin3e566_stream lin3e288_reserve lin3e566_weight lin3e570_block.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e271_full.train_cost save
 lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Lemma block_rich d r h :
 RegA (dP d) -> blockPaid d r h -> rich (dP d) (rowGap d r h).
Proof.
 intros R A. rewrite <-kept_gap by exact (proj1 (proj2 (block_lv _ _ _ A))).
 destruct A as [F (f & _ & E & _ & _ & _ & _ & _ & _ & _ & U & _)].
 rewrite E in U. apply rich_return;[exact R| |exact U].
 exact (proj1 (price_bounds d r (localDate h+3) (F (localDate h+3) ltac:(lia)))).
Qed.
Definition childClock d r h := childTerm (dP d) (dlam d) (dkap d) r h.
End lin3e570_ready.

Module lin3e572_short.
Import lin3e229_hit lin3e41_tow lin3e288_class lin3e570_row lin3e570_slots lin3e570_tune lin3e570_block lin3e93_sweep.
Local Open Scope nat_scope.
Definition shortGate d r :=
 (forall h,1<=h<=4 -> rowFund d r h) /\
 permits d (rowPrice d r 4) (feeAt d r 1) /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
Lemma price_cap d r h : rowFund d r h ->
 (0<=rowPrice d r h /\ 4*rowPrice d r h<=4^Z.of_nat (dP d))%Z.
Proof.
 intro A. pose proof (price_bounds d r h A). pose proof (max_width _ (proj1 (proj1 A))). lia.
Qed.
Local Transparent lin3e257_gate.outR.
End lin3e572_short.

Module lin3e572_step.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e565_seed lin3e566_weight lin3e570_block lin3e572_short lin3e27_geo
 lin3e39_inst.
Local Open Scope nat_scope.
Definition nextRow d f :=
 dP f=Pnx (dP d) /\ dlam f=lamNext (dlam d) /\ dkap f=kapLv (dlam d) (dkap d) (dP d).
Definition nextBase d r := childStart (dP d) (dlam d) (dkap d) r.
Definition rowGuard d r i n m p :=
 RegA (dP d) /\ spacing (dP d) p /\ p+6<=PEof (dP d) /\
 loneAdmission d r /\ shortGate d r /\
 (forall l,l<=m -> blockPaid d r l) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
End lin3e572_step.

Module lin3e572_start.
Import lin3e20_zone lin3e536_flow lin3e539_limit lin3e41_tow lin3e42_fast lin3e537_cross lin3e520_gaps lin3e299_loose lin3e521_scale lin3e558_quiet
 lin3e558_chain lin3e560_gap lin3e560_touch lin3e560_bank lin3e570_row.
Local Open Scope nat_scope.
Definition singleton P v := [loose P v].
Lemma fresh_present d r y :
 stocked (dP d) (dM d) (fresh y) -> present d r 1 (fresh y).
Proof.
 intro H. split;[|exact H]. split;[|reflexivity].
 exists (@nil Z),(N.of_nat (y-2)),(@None N),(@None N),(@nil lev).
 split;[reflexivity|]. split;[constructor|].
 split;[reflexivity|]. split;[exact (Nat.le_0_l 1)|exact (le_n 1)].
Qed.
Theorem row_contact d r p v :
 RegA (dP d) -> spacing (dP d) p -> loneAdmission d r -> narrowSeed (dP d) v ->
 exists y,strongPrice (dbHeight (dP d) p) y /\
  rowActions (dP d) (rowIn d r) 0 1 false p (singleton (dP d) v)
    true (dbHeight (dP d) p) (fresh y) /\
  present d r 1 (fresh y).
Proof.
 intros R S0 A N. destruct (contact_stock d p r v R S0 A N) as (_ & V & B & Y).
 exists (Z.to_nat (reward (dP d) p r v)). split;[exact Y|].
 split;[|exact (fresh_present _ _ _ B)].
 exists true,(dbHeight (dP d) p),(paidContact (dP d) p r v). split;[exact V|].
 repeat split;reflexivity.
Qed.
End lin3e572_start.

Module lin3e576_mixed.
Import lin3e229_hit lin3e41_tow lin3e570_row lin3e570_slots lin3e273_local lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Definition allows d x g :=
 exists f,LvD f /\ dP f=dP d /\ dlam f=dlam d /\ dkap f=dkap d /\
    dcl f=dcl d /\ dlo f=dlo d /\ dM f=dM d /\ dD0 f=dD0 d /\ lin3e273_local.landing f x g.
Definition combinedGate d r :=
 (forall h,1<=h<=4 -> rowFund d r h) /\
 allows d (rowPrice d r 4) (feeAt d r 1) /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
End lin3e576_mixed.

Module lin3e584_row.
Import lin3e41_tow lin3e42_fast lin3e572_step lin3e267_class lin3e38_lvl lin3e270_range lin3e35_kap lin3e40_w3 lin3e40_x lin3e39_ncfz
 lin3e270_complete lin3e581_range.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition rowIndex z := S (S z).
Definition rowClass z := match z with O=>ucf3A | S _=>ucb3 end.
Definition profile k z :=
 descriptor k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0.
Lemma profile_zero k : profile k 0=d5K k 0 0 0.
Proof.
 unfold profile,d5K. replace (span k (rowIndex 0)) with (k+11) by (unfold span,rowIndex;lia).
 reflexivity.
Qed.
Lemma profile_next k z : nextRow (profile k z) (profile k (S z)).
Proof. split;[reflexivity|]. split;reflexivity. Qed.
Lemma profile_width k z :
 60<=k -> z<=k ->
 let j:=childH k (rowIndex z) in
 2*S j<=PbK k /\ j<=PL k 2 /\ k+3<=3*P0K k.
Proof.
 intros K H j. pose proof (P3_ka k ltac:(lia)).
 unfold j,childH,span,rowIndex,PbK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
Qed.
Theorem profile_ok k z :
 60<=k -> z<=k -> LvD (profile k z) /\ RegA (dP (profile k z)).
Proof.
 intros K H. destruct (profile_width k z K H) as (U & V & _).
 unfold childH in U,V. split;[|exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))].
 destruct z as [|z].
 - rewrite profile_zero. apply fifth_ok. lia.
 - unfold profile. apply valid_descriptor;try lia.
   + exact (clsX_D _ (or_introl eq_refl)).
   + exact (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia)).
Qed.
End lin3e584_row.

Module lin3e587_edge.
Import lin3e41_tow lin3e570_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition inRange d r u := (dlo d<=r /\ rowPrice d r u<=dM d)%Z.
End lin3e587_edge.

Module lin3e590_bound.
Import lin3e579_speed lin3e584_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma row_speed z : speed (S (rowIndex z))=64*2^z.
Proof.
 unfold speed,rowIndex. rewrite !Nat.pow_succ_r by lia. lia.
Qed.
End lin3e590_bound.

Module lin3e595_start.
Import Individual62 lin3r_rules lin3e36_res lin3e96_ind lin3e137_cnt lin3e216_room lin3e359_return lin3e366_join lin3e371_drain lin3e221_loop
 lin3e91_chain lin3e476_step lin3e221_blocks lin3e228_loop lin3e491_slot lin3e491_instances lin3e499_train lin3e371_lift lin3e371_row lin3e369_depth
 lin3e368_origin lin3e227_start lin3e494_front lin3e223_cycle lin3e502_tower lin3e500_price lin3e506_start lin3e540_entry lin3e532_entry
 lin3e540_touch lin3e525_bridge lin3e502_date lin3e501_instances lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem priced_start n i src :
 let ka:=level n in 6<=ka -> entryAt n i src ->
 exists j c, lin3e506_start.reserve ka j /\ src -[tm]->+ c /\
 stage n (Fb1R (S n)) i 0 true (firstHeight ka) (zStart ka j) c.
Proof.
 intros ka K (bare & q & gd & (_ & E & _) & <- & G & ->).
 destruct (le_dec 20 ka) as [H|H].
 - destruct (regular_raised36 n gd (right_at bare q) (reserve_at bare q) K E G)
      as (j & h & ([Y Hi] & Cost) & A & _ & s & m & C & V & P).
   destruct (store_train (throughD ka (depthD ka)) h (right_at bare q)
       j (right_finite bare q)) as (R & Stored & Eq).
   fold ka in P. rewrite (Eq ka) in P.
   exists j. eexists. split;[exact (conj Y Hi)|].
   split;[exact P|]. exists R. split.
   + exists h,bare,q. exact (conj eq_refl (conj (first_credit _ _ _ Cost) Stored)).
   + unfold freeAt. fold ka.
     assert (D:0<first_date ka) by (unfold first_date;apply Nat.div_str_pos;lia).
     rewrite (proj2 (Nat.ltb_lt _ _) D).
     split;[exact A|]. exists s,m. exact (conj C (conj V eq_refl)).
 - assert (Limit:ka<=19) by lia. clear H.
   destruct (regular_return28 n gd (right_at bare q) (reserve_at bare q) K E G)
    as (f & W & s & x & u & v & j & h & (Far & _) & _ & C & Sm & Band & (V & Cost & Val & _) & Path).
   rename E into Cap. set (R:=right_at bare q) in *. set (z:=depthD ka). set (E:=throughD ka z).
   assert (J:3<=j).
   { pose proof (compare_p4 1 (S E) ltac:(lia)) as H. change (4<=p4 (S E))%Z in H.
     fold ka z E in V. clear - V H. lia. }
   assert (I:i0K ka+4<=firstIndex false 14).
   { change (i0K ka+4<=28). unfold i0K. pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (L:2*fourMore 14<=cntA (S n) false)
     by (pose proof (kL_ge (S n));unfold cntA,fourMore;destruct (Nat.even (S n));lia).
   pose proof (proj2 (bounds20 ka K) Limit) as B.
   pose proof (window_checks ka 20 3 5 ltac:(lia) B) as Check.
   pose proof (window_both ka false 18 20 3 5 ltac:(unfold firstIndex,origin in *;lia) eq_refl B) as Fits.
   assert (A:pairBase ka false 14+10<=pairBase ka false 18+10)
    by (unfold pairBase,firstIndex,origin;lia).
   assert (S0':stripe ka 26 5=blocks ka 26 5).
   { change (i0K ka+4<=28) in I. eapply stripe_blocks;[lia|lia|exact Fits|].
     unfold pairBase,firstIndex,origin. lia. }
   fold ka z E in Path. rewrite S0' in Path.
   destruct (lift_token n false 14 _ 20 3 (Lres (S n) (Fb1R (S n))) (trainE E h R) u v j
     I eq_refl L Fits A (proj1 (Check 0 ltac:(lia))) (proj1 (Check 1 ltac:(lia))) C J)
     as (dst & Q & Next).
   destruct (store_train E h R j (right_finite bare q)) as (Rt & Stored & Eq). rewrite (Eq ka) in Next.
   exists j,dst. split.
   + split;[exact V|]. rewrite Val. exact (train_price _ _ _ _ _ K Sm Band).
   + split;[exact (progress_trans _ _ _ _ Path Q)|]. exists Rt. split.
     * exists h,bare,q. split;[reflexivity|]. split;[|exact Stored].
       apply first_credit. eapply Z.le_trans;[|exact Cost]. apply Z.sub_le_mono_r. exact Far.
     * unfold freeAt. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) (proj2 (correct_date ka 0) ltac:(lia))).
       exact Next.
Qed.
End Far.
End lin3e595_start.

Module lin3e695_law.
Import Individual62 lin3e41_tow lin3e257_measured lin3e504_hist lin3e570_row lin3e227_upper lin3e9_unit.
Local Open Scope nat_scope.
Definition rootFirst k C :=
 let d:=lowD k 3 in let x:=rowPrice d (lin3e504_hist.due k 0) C in
 (tollL (dP d)<=x)%Z \/ (C mod 2=1 /\ (AP (dP d)<x)%Z).
End lin3e695_law.
