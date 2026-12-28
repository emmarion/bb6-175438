(* 8 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit
 e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e38_to_e239_charge e38_to_e38_fin
 e39_to_w48_pow e407_to_e490_ten e424_to_e580_sound e495_to_e498_short e522_to_e596_marker e540_to_e559_prefix e558_to_e583_call e595_to_e595_mass
 e595_to_e595_range e74_to_e96_ind e83_to_e105_model e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e578_gap.
Import List lin3e534_land lin3e549_bounds lin3e551_read lin3e551_path lin3e551_gap lin3e557_fields lin3e578_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma gap_call k u z w :
 4<=k -> rootCall k u z -> sent k (callDate u) z w -> restoredHead k (S u) w.
Proof.
 intros K T A. pose proof (proj1 (call_fields _ _ _ T)) as X.
 rewrite request_fields in X by exact K.
 assert (B:fundedHead k w) by (apply (proj2 A);rewrite X;reflexivity).
 destruct T as (_ & v & (G & V & _) & E).
 unfold launch in V. rewrite (proj1 (markers_four (S (S u)))) in V.
 pose proof (sight_step _ _ _ _ K A) as Y. rewrite E in Y.
 apply (gap_cycle k (S u) G v w K V B).
 replace (4*S (S u)+4) with (S (callDate u)) by (unfold callDate;lia). exact Y.
Qed.
End lin3e578_gap.

Module lin3e595_calls.
(* what the walk needs of the root row: it holds, with room, at the date of call x *)
Import List lin3e525_tick lin3e255_tick lin3e546_gate lin3e546_cut lin3e223_place lin3e549_bounds lin3e540_touch lin3e551_read lin3e551_path
 lin3e551_gap lin3e551_call lin3e550_first lin3e544_head lin3e514_deficit lin3e555_age lin3e34_tr lin3e556_head lin3e558_idle lin3e558_pass
 lin3e558_root lin3e544_write lin3e551_stamp lin3e578_head lin3e578_idle lin3e578_gap lin3e582_flow lin3e583_pass lin3e583_call lin3e595_mass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e257_gate.outR lin3e553_scan.upperAmount lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue ageValue lin3e257_forget.atR
 lin3e257_forget.moveR lin3h15_e504_hist.due lin3h15_e505_pay.exitPay lin3e257_div.token lastPaid.
Local Transparent lin3e257_exit.exitR.
Definition callsOK k x := rootLimit k (callDate x) /\ lin3e525_relay.roomAt (k-4) (callDate x).
Lemma calls_room n x q : callsOK (lin3e221_loop.level n) x -> q<=callDate x -> lin3e525_relay.roomAt n q.
Proof. intros [_ R] H. replace (lin3e221_loop.level n-4) with n in R by (unfold lin3e221_loop.level;lia). exact (lin3e525_depth.earlier_room n q _ H R). Qed.
Lemma regular_limit k x q :
 4<=k -> callsOK k x -> q<=callDate x -> rootLimit k q.
Proof. intros K X H. exact (prior_limit k q (callDate x) K H (proj1 X)). Qed.
(* the walk's condition follows from the refusal index where the root row outlives the second row *)
Lemma calls_from_price k x : lin3e550_first.firstPrice k (x) -> 6<=k -> callsOK k x.
Proof.
 intros X K. pose proof (proj2 (proj2 (lin3e550_first.second_before_root k x K X))) as L.
 split.
 - exact (prior_limit k (callDate x) (callDate (lin3e550_first.beyond x)) ltac:(lia) ltac:(unfold callDate,lin3e550_first.beyond;lia) L).
 - assert (E:lin3e221_loop.level (k-4)=k) by (unfold lin3e221_loop.level;lia).
   assert (A:rootLimit k (callDate x-1)) by exact (prior_limit k (callDate x-1) (callDate (lin3e550_first.beyond x)) ltac:(lia) ltac:(unfold callDate,lin3e550_first.beyond;lia) L).
   rewrite <-E in A.
   pose proof (proj2 (lin3e548_count.ceiling_count (k-4) (callDate x-1) ltac:(lia) A)) as R.
   replace (S (callDate x-1)) with (callDate x) in R by (unfold callDate;lia). exact R.
Qed.

(* A root call supplies the same row, payment and input to each kind of continuation. *)
Lemma call_terms ka u rs G a b t :
 let P:=upperP ka in let r:=atDate ka (callDate u) in
 4<=ka -> rootCall ka u (lvOf P (rs,G,a,b)::t) -> rootLimit ka (callDate u) ->
 exists g gf i h k, a=Some g /\ b=Some gf /\ G=sixGap P /\ (4100<=g)%N /\
   lin3e526_scan.scanned (root ka i h k) r rs /\
   lin3e257_gate.enough (root ka i h k) (lastPaid P r rs) g gf /\
   ageBase ka u=further P (lastPaid P r rs) g gf.
Proof.
 intros P r K T L.
 pose proof (regular_call_gate _ _ _ K T L) as A.
 unfold rootGate in A. rewrite <-(proj1 (call_fields _ _ _ T)),visible_row in A.
 destruct a as [g|],b as [gf|];try contradiction.
 destruct A as (E & B & i & h & k & Pay).
 pose proof (proj1 T) as R. pose proof (proj1 (root_exit _ _ _ _ _ _ _ K R)) as H.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as (M & F).
 exists g,gf,i,h,k. split;[reflexivity|]. split;[reflexivity|]. split;[exact E|]. split;[exact B|].
 split;[exact (conj (M i h k) (conj F (eq_trans H (root_out ka (callDate u) i h k (length rs)))))|].
 unfold r,P. rewrite H. split;[exact Pay|].
 rewrite <-(regular_amount _ _ _ K T L). unfold onCall,sight. rewrite visible_row. reflexivity.
Qed.
Theorem regular_accept ka u a p z b e w :
 4<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 routeAt (upstairs ka) (ageBase ka u) a p (tl z) b e w ->
 exists v, routeAt (upperP ka) (atDate ka (callDate u)) a p z b e v /\ rootStock ka v /\ tl v=w /\
    rootShape ka (S (callDate u)) v /\ sent ka (callDate u) z v.
Proof.
 intros K T L V.
 destruct (proj1 T) as (rs & G & a0 & f & t & -> & _).
 destruct (call_terms _ _ _ _ _ _ _ K T L) as (g & gf & i & h & k & -> & -> & -> & B & Scan & Pay & E).
 rewrite E in V.
 pose proof (proj1 T) as R.
 exists (lvOf (upperP ka) (afterCarry (upperP ka) (atDate ka (callDate u)) rs g)::w).
 split.
 - exact (transfer_route (root ka i h k) (atDate ka (callDate u)) rs g gf a p t b e w
     Scan B (prior_pay _ _ _ _ Pay) V).
 - split;[exact (carry_stock _ _ _ _ _ w Pay)|]. split;[reflexivity|]. split.
   + exact (write_drop ka (callDate u) rs _ g (Some gf) t _ 0%N w K R (proj2 (budget_solid _ _ _ (proj1 Scan)))).
   + exact (sent_full _ _ _ _ _ _ _ _ K R (proj1 (proj2 (proj1 Pay)))).
Qed.
Lemma start_call k u x z :
 4<=k -> callsOK k x -> u<=x -> rootShape k (launch u) z ->
 rootStock k z -> restoredHead k u z ->
 exists y,tl y=tl z /\ rootCall k u y /\
   forall b e, routeActions (upperP k) (atDate k) (launch u) 3 b e z b e y.
Proof.
 intros K X U R B G.
 assert (J:launch u mod 4=0) by (unfold launch;rewrite Nat.mul_comm;apply Nat.mod_mul;lia).
 destruct (idle_end k (launch u) 3 z K R
    (fun i I=>regular_limit k x i K X ltac:(unfold launch,callDate in *;lia))
    ltac:(lia) B) as (y & H & C & Y & A & _).
 exists y. split;[exact H|]. split.
 - split;[exact C|exists z;exact (conj G Y)].
 - exact A.
Qed.
Theorem regular_call k u x a p z b e w :
 4<=k -> callsOK k x -> u<x -> rootCall k u z ->
 routeAt (upstairs k) (ageBase k u) a p (tl z) b e w ->
 exists y,routeActions (upperP k) (atDate k) (callDate u) 4 a p z b e y /\
   rootCall k (S u) y /\ tl y=w.
Proof.
 intros K X U T V. assert (K0:4<=k) by lia.
 destruct (regular_accept _ _ _ _ _ _ _ _ K T
    (regular_limit k x (callDate u) K X ltac:(unfold callDate;lia)) V) as (v & A & B & E & R & D).
 pose proof (gap_call _ _ _ _ K0 T D) as G.
 replace (S (callDate u)) with (launch (S u)) in R by (unfold callDate,launch;lia).
 destruct (start_call k (S u) x v K X U R B G) as (y & H & C & L).
 exists y. split;[|exact (conj C (eq_trans H E))].
 exists b,e,v. split;[exact A|].
 replace (S (callDate u)) with (launch (S u)) by (unfold callDate,launch;lia). exact (L b e).
Qed.
Theorem regular_calls k u q x a p z b e w :
 4<=k -> callsOK k x -> u+q<=x -> rootCall k u z ->
 routeActions (upstairs k) (ageBase k) u q a p (tl z) b e w ->
 exists y,routeActions (upperP k) (atDate k) (callDate u) (4*q) a p z b e y /\
   rootCall k (u+q) y /\ tl y=w.
Proof.
 intros K X. revert u a p z. induction q as [|q IH];intros u a p z U T V.
 - destruct V as (-> & -> & <-). rewrite Nat.add_0_r. exists z.
   split;[repeat split|exact (conj T eq_refl)].
 - destruct V as (g & h & v & A & F).
   destruct (regular_call k u x _ _ _ _ _ _ K X ltac:(lia) T A) as (s & W & D & E).
   rewrite <-E in F.
   destruct (IH (S u) g h s ltac:(lia) D F) as (y & B & C & J).
   exists y. replace (u+S q) with (S u+q) by lia. split;[|exact (conj C J)].
   replace (4*S q) with (4+4*q) by lia.
   apply (route_join _ _ _ 4 (4*q) _ _ _ g h s _ _ _ W).
   replace (callDate u+4) with (callDate (S u)) by (unfold callDate;lia). exact B.
Qed.
End lin3e595_calls.

Module lin3e572_frame.
Import lin3e41_tow lin3e514_deficit lin3e437_six lin3e554_source lin3e555_age lin3e559_prefix lin3e566_law lin3e570_row lin3e572_start lin3e572_real.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma size_second k : dP (secondD k)=upstairs k.
Proof. reflexivity. Qed.
Lemma seed_second k j : singleton (upstairs k) (firstSeed k j)=firstAbove k j.
Proof. reflexivity. Qed.
Lemma input_second k : rowIn (secondD k) (initialUpper k)=ageBase k.
Proof. unfold rowIn. rewrite scale3_here,offset3_here. reflexivity. Qed.
End lin3e572_frame.

Module lin3e583_frame.
Import lin3e514_deficit lin3e555_age lin3e476_step lin3e559_prefix lin3e572_depth lin3e572_real lin3e572_frame lin3e583_pass lin3e583_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e553_scan.upperAmount
 lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue ageValue.
Local Transparent lin3e257_exit.exitR.
Lemma route_second_path k x h j b e w :
 routeDepth (secondData k x) (firstSeed k j) h b e w ->
 routeActions (upstairs k) (ageBase k) 0 h false (jump_at k) (firstAbove k j) b e w.
Proof.
 unfold routeDepth. cbv beta iota zeta delta [desc base height secondData].
 rewrite input_second,size_second,seed_second. exact (fun H=>H).
Qed.
End lin3e583_frame.

Module lin3e614_lift.
Import lin3e595_calls lin3e223_place lin3e514_deficit lin3e540_touch lin3e550_first lin3e551_gap lin3e555_age lin3e578_head lin3e583_pass lin3e544_head
 lin3e558_idle.
Local Open Scope nat_scope.
Local Opaque firstPrice rootShape rootStock restoredHead ageBase upperP atDate.
Definition resumeAt k u z :=
 rootShape k (launch u) z /\ rootStock k z /\ restoredHead k u z.
Theorem resume_calls k u x q z w :
 4<=k -> lin3e595_calls.callsOK k x -> u+q<=x -> resumeAt k u z ->
 routeActions (upstairs k) (ageBase k) u q false 0 (List.tl z) false 0 w ->
 exists s,routeActions (upperP k) (atDate k) (launch u) (3+4*q) false 0 z false 0 s /\
   rootCall k (u+q) s /\ List.tl s=w.
Proof.
 intros K X L (R & B & G) T.
 destruct (start_call k u x z K X ltac:(lia) R B G) as (y & H & Call & A).
 rewrite <-H in T.
 destruct (regular_calls k u q x false 0 y false 0 w K X L Call T) as (s & V & N).
 exists s. split;[|exact N].
 exact (route_join _ _ (launch u) 3 (4*q) _ _ _ _ _ _ _ _ _
   (A false 0) V).
Qed.
End lin3e614_lift.

Module lin3e615_root.
Import lin3e223_place lin3e227_start lin3e476_step lin3e540_entry lin3e540_touch lin3e549_bounds lin3e558_chain lin3e582_flow lin3e583_pass lin3e614_lift
 lin3e615_edit.
Local Open Scope nat_scope.
Lemma resume_paid k h z v :
 resumeAt k h z -> List.tl z<>[] ->
 resumeAt k h (paidRows v z) /\ List.tl (paidRows v z)=paidRows v (List.tl z).
Proof.
 intros ((rs & G & a & b & t & -> & B) & S0 & H) N.
 change (t<>[]) in N. rewrite paid_cons by exact N. split;[|reflexivity].
 split;[|exact (conj S0 H)]. exists rs,G,a,b,(paidRows v t). exact (conj eq_refl B).
Qed.
Definition plans k j h p e (post:list lin3e20_zone.lev -> Prop) :=
 exists z w,routeActions (upperP k) (atDate k) 0 (callDate h) true (firstHeight k) (zStart k j) true p z /\
 routeAt (upperP k) (atDate k (callDate h)) true p z false e w /\ post w.
End lin3e615_root.

Module lin3e595_route.
(* Lift a short visit from the second row to the root. Both pricing it and
   resuming with a changed token use this same prefix and final visit. *)
Import List lin3r_rules lin3e221_loop lin3e227_start lin3e476_step lin3e514_deficit lin3e540_entry lin3e546_gate lin3e549_bounds lin3e550_first lin3e551_gap
 lin3e555_age lin3e558_chain lin3e559_bill lin3e559_prefix lin3e560_gap lin3e571_last lin3e578_gap lin3e578_head lin3e582_flow lin3e582_visit lin3e583_chain
 lin3e583_pass lin3e595_calls lin3e595_handoff lin3e602_drive lin3e602_plan lin3e614_lift lin3e615_root lin3e91_chain.
Local Open Scope nat_scope.
Lemma regular_plan k j x h p t e v :
 6<=k -> firstPrice k x -> openingFour k j -> strongPrice (jump_at k) (firstToken k j) ->
 h<=x -> routeActions (upstairs k) (ageBase k) 0 h false (jump_at k) (firstAbove k j) true p t ->
 routeAt (upstairs k) (ageBase k h) true p t false e v ->
 rootLimit k (callDate h) /\ plans k j h p e (fun w=>resumeAt k (S h) w /\ tl w=v).
Proof.
 intros K X O Y H A V. pose proof (calls_from_price k x X K) as C.
 destruct (regular_prefix k j (le_4_6 _ K) O (proj1 Y)) as (a & P & E).
 pose proof (from_schedule k 0 j _ _ _ ltac:(lia) P) as B.
 rewrite <-E in A.
 destruct (regular_calls k 0 h x _ _ _ _ _ _ (le_4_6 _ K) C H B A) as (z & D & J & Eq).
 rewrite Nat.add_0_l in J. rewrite <-Eq in V.
 pose proof (regular_limit k x (callDate h) (le_4_6 _ K) C ltac:(unfold callDate;lia)) as R.
 destruct (regular_accept _ _ _ _ _ _ _ _ (le_4_6 _ K) J R V) as (w & Step & Stock & W & Shape & Sent).
 split;[exact R|]. exists z,w. split.
 - replace (callDate h) with (callDate 0+4*h) by (unfold callDate;lia).
   exact (route_join _ _ 0 (callDate 0) (4*h) _ _ _ _ _ _ _ _ _ (prefix_actions _ _ _ _ _ _ _ _ _ P) D).
 - replace (S (callDate h)) with (launch (S h)) in Shape by (unfold callDate,launch;lia).
   exact (conj Step (conj (conj Shape (conj Stock (gap_call k h z w ltac:(lia) J Sent))) W)).
Qed.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem regular_cover n bare u f c j x :
 let k:=level n in let i:=reserve_at bare u in
 6<=k -> firstPrice k x -> openingFour k j -> strongPrice (jump_at k) (firstToken k j) ->
 measured n (Fb1R (S n)) bare u f 0 true (firstHeight k) (zStart k j) c ->
 routeCovered (upstairs k) (ageBase k) i x 0 false (jump_at k) (firstAbove k j).
Proof.
 intros k i K X O Y M q p t e v H Cap A V N.
 destruct (regular_plan k j x q p t e v K X O Y ltac:(lia) A V)
   as (_ & z & w & P & Step & _ & E).
 rewrite <-E in N |- *. apply price_tail;[|exact N].
 exact (route_price n _ bare u f c (callDate q) _ _ _ _ _ _ _
     (calls_room n x (callDate q) (calls_from_price k x X K) ltac:(unfold callDate;lia)) Cap P Step M).
Qed.
End Far.
End lin3e595_route.

Module lin3e595_depth.
Import lin3e41_tow lin3e288_class lin3e255_tick lin3e259_index lin3e505_pay lin3e546_gate lin3e38_fin lin3e223_place lin3e550_scale lin3e550_first
 lin3e514_deficit lin3e437_six lin3e554_source lin3e476_step lin3e221_loop lin3e559_bill lin3e560_gap lin3e366_train lin3e230_fire lin3e521_scale lin3e42_fast
 lin3e570_row lin3e572_start lin3e513_gap lin3e572_real lin3e572_frame lin3e583_chain lin3e583_depth lin3e507_seq lin3e557_band lin3e595_range lin3e512_range
 lin3e233_train lin3e373_return lin3e536_flow lin3e595_route.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e551_call.onCall lin3e553_scan.upperAmount
 lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue lin3e555_age.ageValue Nat.add Nat.mul Nat.pow Nat.sub
 Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi
 lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e580_sound.allGate
 lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma regular_narrow k d v :
 4<=k -> rootLimit k (2*d+3) -> strongPrice (jump_at k) v ->
 narrowSeed (upstairs k) (lin3e513_gap.rest k d v).
Proof.
 intros K U P.
 assert (H:S (upstairs k)+2<=jump_at k) by
    (unfold jump_at,jumpSize,sizeD,z3,upstairs,third;lia).
 assert (L:4<=k) by lia.
 destruct (actual_range k (2*d) d (2*d+3) L ltac:(lia) U
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A B].
 pose proof (at_four k d L U) as R.
 destruct (proj1 (regular_lands k d K R)) as [M [N _]].
 destruct R as (_ & [F _] & T & _).
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as W.
 change (4*M2K k<=4^Z.of_nat (upperP k))%Z in W.
 unfold lin3h17_e513_gap.rest,lin3h16_e513_gap.saved. rewrite lock_value.
 exact (proj2 (narrow_return (upperP k) (jump_at k) v
    (exitPay k (2*d) d) (exitPay k (2*d+1) (S d)) (payout k d) (fee k d)
    (regA_PL k 1 ltac:(lia)) (start_spacing k) H P A ltac:(lia) F ltac:(lia) M N)).
Qed.
Import lin3e540_entry lin3e602_drive lin3e227_start lin3e558_chain lin3e91_chain.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR
 lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K
 lin3e83_law.pK lin3e223_place.upperP lin3e580_sound.allGate lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund
 lin3e270_range.span.
Lemma regular_origin n bare u f c j x :
 let k:=level n in let i:=reserve_at bare u in
 6<=k -> firstPrice k x -> openingFour k j -> strongPrice (jump_at k) (firstToken k j) ->
 measured n (Fb1R (S n)) bare u f 0 true (firstHeight k) (zStart k j) c ->
 routeFrom (secondData k x) i (firstSeed k j).
Proof.
 intros k i K X O B C. split;[exact (regular_narrow k 2 _ (lin3r_rules.le_4_6 _ K) (safe_small k 7 ltac:(lia) ltac:(lia)) B)|].
 change (routeCovered (dP (secondD k)) (rowIn (secondD k) (initialUpper k)) i x 0 false (jump_at k)
   (singleton (dP (secondD k)) (firstSeed k j))).
 rewrite input_second,size_second,seed_second. exact (regular_cover n bare u f c j x K X O B C).
Qed.
End Far.
End lin3e595_depth.
