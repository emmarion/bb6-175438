(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e110_to_h08_path e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e185_to_e650_third
 e206_to_e742_upper e208_to_e371_end e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform e229_to_e233_mark e229_to_e302_slope e232_to_e493_land
 e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e27_to_xv8_fall e318_to_e675_turn e343_to_e695_law e38_to_e579_speed
 e394_to_e633_odd e398_to_e607_rise e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core e445_to_i49_final e472_to_e741_even
 e491_to_e706_join e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e549_to_i12_two e558_to_h89_step e565_to_exv_law e569_to_e597_land
 e570_to_e617_path e583_to_e619_place e585_to_e684_depth e586_to_e762_edge e599_to_e688_lift e601_to_zh2_arm e610_to_h07_all e619_to_e762_size
 e629_to_e636_short e630_to_e674_lift e685_to_e687_link e687_to_x04_spent e74_to_e196_spill e84_to_zq_form.
From L3 Require lin3e689_arm.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e619_band.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e288_reserve lin3e525_tick lin3e537_cross lin3e570_slots lin3e572_short lin3e566_core lin3e582_route
 lin3e583_block lin3e93_sweep lin3e614_save lin3e619_guard lin3e216_room lin3e274_return lin3e619_cut lin3e214_end lin3e619_fee lin3e297_saved
 lin3e297_interval.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL lin3e619_balance.savedWord lin3e271_full.train_cost lin3e619_balance.mergeFee
 lin3e229_hit.hitY lin3e229_hit.hitValue lin3e230_cost.thirdGap lin3e35_kap.P0K.
Lemma transfer_band P v a b z g :
 let C:=Pnx P in let u:=further P z g (save P (N.of_nat v) a b) in
 RegA P -> wideCredit P v -> Z.of_nat v<=p4 (Pnx C) ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 route P z g ->
 3072*p4 (C+C)<=u<=2*p4 (Pnx C).
Proof.
 intros C u R L V A K B U (X & H & _).
 pose proof (saved_bounds P (N.of_nat v) a b R A B U) as M.
 pose proof (bill_interval _ _ _ R X H) as F.
 pose proof (lin3e274_return.next_scale P) as T. rewrite <-p4plus in T.
 assert (G:(S C<=C+C)%nat) by (unfold C,Pnx;lia).
 pose proof (compare_p4 _ _ G) as J. fold C in F,T.
 unfold wideCredit in L.
 replace (4+PEof (Pnx P))%nat with (8+(C+C))%nat in L by (unfold C,PEof;lia).
 rewrite p4plus in L. change (p4 8) with 65536 in L.
 rewrite <-p4_eq in K. pose proof (compare_p4 P (Pnx C) ltac:(unfold C,Pnx;lia)).
 replace (Z.of_N (N.of_nat v)) with (Z.of_nat v) in M by lia.
 unfold u,further. lia.
Qed.
Theorem transfer_short d r h v f :
 let P:=dP d in let t:=localDate h in let u:=sentAt d r t (N.of_nat v) in
 RegA P -> wideCredit P v -> Z.of_nat v<=p4 (Pnx (Pnx P)) ->
 routePaid d r h -> dP f=Pnx P -> RegA (dP f) ->
 forall x,loneAdmission f x -> shortInterval (dP f) x u.
Proof.
 intros P t u R W Top (F & L) E K x X.
 destruct (price_cap d r t (F t ltac:(unfold t;lia))) as [A V].
 destruct (price_cap d r (S t) (F (S t) ltac:(unfold t;lia))) as [B U].
 pose proof (transfer_band _ _ _ _ _ _ R W Top A V B U L) as D.
 change (3072*p4 (Pnx P+Pnx P)<=u<=2*p4 (Pnx (Pnx P))) in D.
 rewrite <-E in D. pose proof (fee_bounds f x K X).
 rewrite short_exact. unfold shortEnd. lia.
Qed.
End lin3e619_band.

Module lin3e688_clock.
Import Individual62 lin3e687_plan lin3e688_plan lin3e614_tower lin3e617_path lin3e599_lift lin3e549_bounds lin3e551_gap.
Local Opaque lin3e597_height.contactHeight lin3e584_plan.altitude lin3e93_sweep.p4 lin3e687_row.dbAt lin3e612_all.exitRear.
Lemma call_hours z :
 S (localAsk z)+3=duration (S (S z)).
Proof.
 assert (A:forall d,Nat.iter d parentDate 4+4=duration d).
 { intro d. induction d as [|d IH];[reflexivity|].
   change (parentDate (Nat.iter d parentDate 4)+4=4*duration d).
   change (9+4*(Nat.iter d parentDate 4)+3+4=4*duration d). lia. }
 unfold localAsk. pose proof (A (S (S z))). lia.
Qed.
Lemma caller_time ds :
 clockAt ds 3+3=6*4^(length ds).
Proof.
 induction ds as [|d ds IH];[reflexivity|].
 change (lin3e565_seed.thirdDate (clockAt ds 3)+3=6*4^S (length ds)).
 rewrite Nat.pow_succ_r'. unfold lin3e565_seed.thirdDate. lia.
Qed.
Lemma request_hours ds z : length ds=S (S (S z)) ->
 clockAt ds 3=S (localAsk z)+2*duration (S (S z)) /\
 callDate (clockAt ds 3-1)+5=1536*4^z.
Proof.
 intro E. pose proof (caller_time ds) as C. rewrite E,!Nat.pow_succ_r' in C.
 pose proof (call_hours z).
 assert (D:forall d,duration d=8*4^d).
 { intro d. induction d as [|d IH];[reflexivity|].
   change (4*duration d=8*4^S d). rewrite Nat.pow_succ_r'. lia. }
 specialize (D (S (S z))). rewrite !Nat.pow_succ_r' in D.
 unfold callDate. split;lia.
Qed.
Lemma touch_launch z : S (touchDate z)=launch (S (localAsk z)).
Proof.
 change (S (callDate (localAsk z))=launch (S (localAsk z))).
 unfold callDate,launch. lia.
Qed.
End lin3e688_clock.

Module lin3e688_credit.
Import Individual62 lin3e20_zone lin3e41_tow lin3e476_step lin3e584_row lin3e584_plan lin3e42_fast lin3e686_room lin3e550_first lin3e597_cut
 lin3e213_train lin3e214_end lin3e216_room lin3e614_save lin3e619_band lin3e619_guard lin3e621_exit lin3e618_range lin3e687_plan lin3e687_range
 lin3e688_leaf lin3e93_sweep.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left p4 lin3e687_row.dbAt.
Theorem paid_band k z bare q gd v :
 let P:=dP (profile k z) in
 6<=k -> z+7<=k -> fitsDepth k z bare q gd ->
 exitBand q (altitude k (S z)) v ->
 wideCredit P v /\ (Z.of_nat v<=p4 (Pnx (Pnx P)))%Z.
Proof.
 intros P K L (A & B & _) [Lo Hi].
 destruct (touch_prices k z) as [D E]. fold P in D,E.
 pose proof (proj2 (reserve_space k z K ltac:(lia))) as T. fold P in T.
 unfold reserve_at in A. unfold sizeLimit in B.
 split.
 - eapply Z.le_trans;[|exact Lo]. apply compare_p4. unfold Pnx,PEof. destruct bare;lia.
 - eapply Z.le_trans with (p4 (q+altitude k (S z)+5)).
   + rewrite p4plus. change (p4 5) with 1024%Z. pose proof (four_pos (q+altitude k (S z))). lia.
   + apply compare_p4. unfold PEof in T. unfold Pnx. destruct bare;lia.
Qed.
Theorem short_payment k z bare q gd v x y :
 6<=k -> z+7<=k -> firstPrice k x -> thirdLimit k x y ->
 fitsDepth k z bare q gd -> exitBand q (altitude k (S z)) v ->
 shortInterval (dP (profile k (S z))) (rowClock k z 0) (sendAt k z v).
Proof.
 intros K L X Y G V. destruct (paid_band _ _ _ _ _ _ K L G V) as [B T].
 destruct (caller_data k x y z K X Y L) as (_ & _ & _ & H).
 exact (transfer_short (profile k z) (amount k z) 0 v (profile k (S z))
    (regA_PL k (S (S (rowIndex z))) ltac:(lia)) B T (H 0 ltac:(lia)) (proj1 (profile_next k z))
    (regA_PL k (S (S (rowIndex (S z)))) ltac:(lia)) _ (child_admts k z K L)).
Qed.
End lin3e688_credit.

Module lin3e688_law.
Import Individual62 lin3r_rules lin3e221_loop lin3e584_plan lin3e606_gate lin3e612_all lin3e615_edit lin3e91_chain lin3b2_rle lin3e687_range
 lin3e621_exit lin3e550_first lin3e688_plan lin3e688_leaf lin3e688_entry lin3e688_credit lin3e623_resume lin3e617_path lin3e617_lift lin3e614_seed
 lin3e619_guard lin3e41_tow lin3e584_row lin3e688_clock lin3e597_cut.
Local Opaque lin3e597_height.contactHeight altitude lin3e93_sweep.p4 lin3e687_row.dbAt exitRear.
Section Far. Context {ic:lin3e476_step.Far}.
Definition mergedAt n bare q rho t dst :=
 let k:=level n in let d:=profile k (S t) in let g:=rowClock k t in
 exists R v ds x, snd (exitRear bare q (altitude k (S t)) rho)=den R 0inf /\
 exitBand q (altitude k (S t)) v /\ firstPrice k x /\ length ds=S (S (S t)) /\
 due ds 3 /\ clockAt ds 3<=x /\
 shortInterval (dP d) (g 0) (sendAt k t v) /\
 lin3e617_lift.pending n (Fb1R (S n)) R ds (dP d) g 1 (merged (dP d) (g 0) (sendAt k t v)) dst.
Theorem depth_merge n bare q gd rho src t :
 let k:=level n in
 LevelInv n bare q gd rho src -> t+7<=k -> fitsDepth k t bare q gd ->
 exists dst,src -[tm]->+ dst /\ mergedAt n bare q rho t dst.
Proof.
 intros k A L G. assert (K:7<=k) by lia.
 destruct (paid_entry_depth n bare q gd rho src t A L G)
    as (s & Run & R & v & w & x & Rear & B & J & X & Hours & Free).
 destruct (J v (proj1 (paid_band k t bare q gd v (PeanoNat.Nat.lt_le_incl _ _ K) L G B))) as [Rest T].
 rewrite touch_launch in Free.
 destruct (resume_three n (Fb1R (S n)) R _ _ _ (S (S t)) (S (localAsk t)) x (paidRows v w) s
   (PeanoNat.Nat.lt_le_incl _ _ K) X ltac:(lia) Rest T Free) as (ds & c & Len & D & Path & Pending).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (short_payment k t bare q gd v x y (PeanoNat.Nat.lt_le_incl _ _ K) L X Y G B) as Short.
 exists c. split;[exact (progress_trans _ _ _ _ Run Path)|].
 exists R,v,ds,x. refine (conj Rear (conj B (conj X (conj Len (conj D _))))).
 split;[rewrite (proj1 (request_hours ds t Len));exact Hours|exact (conj Short Pending)].
Qed.
End Far.
End lin3e688_law.

Module lin3e689_next.
Import lin3e41_tow lin3e42_fast lin3e550_first lin3e584_row lin3e584_plan lin3e570_ready lin3e521_scale lin3e619_short lin3e229_hit lin3e614_gate
 lin3e572_step lin3e566_weight lin3e686_pay lin3e688_leaf lin3e688_credit lin3e687_range lin3e689_arm lin3e621_exit lin3e686_room lin3e597_cut
 lin3e570_row lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque rowPrice profile hitY hitValue.
Lemma clock_child k z : rowClock k z=rowIn (profile k (S z)) (amount k (S z)).
Proof.
 destruct (profile_next k z) as (_ & D & E).
 unfold rowClock,rowIn,childClock,childTerm. rewrite D,E.
 change (amount k (S z)) with (nextBase (profile k z) (amount k z)).
 reflexivity.
Qed.
Definition atPrice k z := rowPrice (profile k (S z)) (amount k (S z)) 2.
Theorem ready_at_depth k z bare q gd v x :
 let d:=profile k (S z) in let P:=dP d in let g:=rowClock k z in
 6<=k -> z+7<=k -> firstPrice k x -> fitsDepth k z bare q gd ->
 exitBand q (altitude k (S z)) v ->
 armed d (sendAt k z v) (g 0) (g 1) (g 2) (atPrice k z) /\
 (4*hitY P (g 0%nat) (g 1%nat) (atPrice k z)<=p4 (2*S P+2))%Z /\
 spacing P (altitude k (S z)).
Proof.
 intros d P g K L X G B.
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (caller_data k x y z K X Y L) as (_ & _ & _ & T).
 destruct (positive_row k (S z) K ltac:(lia)) as (V & D & _).
 assert (R:RegA (dP (profile k z))) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 destruct (wide_row_gate _ _ _ v _ R (proj1 (profile_next k z)) D V (T 0 ltac:(lia))
     (proj1 (paid_band k z bare q gd v K L G B))) as (_ & Seed & _).
 destruct (arm_at_depth k (S z) (sendAt k z v) K ltac:(lia) ltac:(lia) Seed) as [A H].
 unfold g. rewrite clock_child. exact (conj A (conj H (proj1 (reserve_space k (S z) K ltac:(lia))))).
Qed.
End lin3e689_next.

Module lin3e738_exact.
Import lin3r_rules lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_row lin3e570_lift lin3e630_seed lin3e583_pass lin3e551_read
 lin3e257_forget lin3e636_ports lin3e640_stop lin3e729_quiet lin3e570_slots.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save fourFund lin3e631_shape.widthBudget payBand
 lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount sentAt keptAt rowIn visits.
Definition exactTen d r h z :=
 visible z=advanceFields d r (h+4) (6-h) ((h+4)/2,keptAt d r h,None,None).
Theorem saved_block d r h p R v z c A :
 let P:=dP d in let C:=Pnx P in
 RegA P -> RegA C -> 3<=h<=5 -> h mod 2=1 ->
 20<=p -> p+6<=S C -> payBand p (S C) v -> lastPrices d r h ->
 emptySlots d r h (N.of_nat v) z [] ->
 flatVisits P (rowIn d r) 10 A -> A R h z c ->
 exists dst w,c -[tm]->+ dst /\ A R 10 w dst /\ atTen d r h v w /\ exactTen d r h w.
Proof.
 intros P C RP RC H M U L Band [F B] E Flat Start.
 destruct (paid_block d r h v p z RP RC U L Band F M E)
    as (s & First & (P0 & Vis & Tl) & Seed & Gap & Fail).
 assert (J:phaseR (visible s)=0) by (rewrite Vis;reflexivity).
 destruct (quiet_exact d r (h+4) (6-h) s (fun i I=>B i ltac:(lia)) P0 ltac:(lia))
   as (w & Rest & Out & T & Fields).
 pose proof (route_join _ _ _ 4 (6-h) _ _ _ _ _ _ _ _ _ First Rest) as Run.
 destruct (Flat R h z c (4+(6-h)) false 0 w ltac:(lia) ltac:(lia) Start Run) as (dst & Move & End).
 replace (h+4+(6-h)) with 10 in Out by lia.
 replace (h+(4+(6-h))) with 10 in End by lia.
 rewrite Vis in Fields.
 exists dst,w. split;[exact Move|]. split;[exact End|]. split;[|exact Fields].
 split;[exact Out|]. split.
 - rewrite Fields. assert (O:h=3 \/ h=5) by (pose proof (Nat.div_mod h 2 ltac:(lia));lia). destruct O as [->| ->];reflexivity.
 - exact (conj (eq_trans T Tl) (conj Seed (conj Gap Fail))).
Qed.
End lin3e738_exact.

Module lin3e762_post.
Import lin3e221_loop lin3e584_plan lin3e91_chain lin3e606_gate lin3e615_edit lin3e623_detail lin3e617_path lin3e584_row lin3e41_tow lin3e689_next
 lin3e688_leaf lin3e688_law lin3e687_range lin3r_rules lin3e626_kind lin3e42_fast lin3e629_move lin3e638_origin lin3e684_depth lin3e762_size
 lin3e630_paid lin3e638_slots.
Local Opaque altitude amount profile rowClock lin3e20_zone.Pnx sendAt paidRows dP.
Section Far. Context {ic:lin3e476_step.Far}.
Definition atPaid n bare q rho z dst :=
 let k:=level n in let e:=altitude k (S z) in
 let s:=nextKind (Swept bare) rho in let p:=nextSize (Swept bare) q e rho in
 exists D digit,length D=S (S (S z)) /\ due D 3 /\
 postShort n D (profile k (S z)) (amount k (S z)) s p digit (k-1) dst.
Theorem shifted_start n bare q gd rho src z :
 let k:=level n in
 LevelInv n bare q gd rho src -> z+7<=k -> fitsDepth k z bare q gd ->
 exists dst,src -[tm]->+ dst /\ atPaid n bare q rho z dst.
Proof.
 intros k A L G. assert (K:7<=k) by lia.
 destruct (depth_merge n bare q gd rho src z A L G)
   as (s & Run & R & v & D & x & Rear & B & X & Len & Due & H & Gap & Pending).
 destruct (ready_at_depth k z bare q gd v x (PeanoNat.Nat.lt_le_incl _ _ K) L X G B) as (Armed & Hit & Space).
 destruct (detailed_request n (Fb1R (S n)) R D (profile k (S z)) (rowClock k z) (sendAt k z v)
    s x (altitude k (S z)) (atPrice k z) (PeanoNat.Nat.lt_le_incl _ _ K) X H Pending Due Armed Gap Hit Space)
    as (row & c & Move & W & O & N & T).
 rewrite swept_transition in Rear.
 pose proof (shifted_budget k z bare q gd rho L G) as Size.
 assert (Reg:RegA (dP (profile k (S z)))) by (rewrite price_at;apply regA_PL;lia).
 destruct (next_visit n D _ _ 2 row _ _ (altitude k (S z)) c R x (PeanoNat.Nat.lt_le_incl _ _ K) X H Reg (proj1 Size) Rear W N)
   as (digit & a & Rt & u & dst & Dig & Low & Date & Tail & _ & Pay & Path & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Move Path))|].
 unfold atPaid. fold k. exists D,digit. split;[exact Len|]. split;[exact Due|].
 unfold postShort. replace (S (k-1)) with k by lia. split;[exact Size|]. split;[exact Low|].
 exists Rt,u,(paidRows u row). split;[exact Tail|]. split;[exact Pay|].
 rewrite clock_child in Armed,O,End. split;[|exact End].
 pose proof (armed_present _ (amount k (S z)) _ _ Armed) as Z0.
 exact (after_payment _ _ 3 _ row u _ Reg (proj1 (proj1 (proj1 (proj2 (proj2 Armed)))))
    eq_refl Z0 O T Pay).
Qed.
End Far.
End lin3e762_post.

Module lin3f47_edge.
Import lin3e41_tow lin3e221_loop lin3e570_row lin3e583_four lin3e584_row lin3e584_plan lin3e42_fast lin3e550_first lin3e555_age lin3e514_deficit
 lin3e636_base lin3e635_stream lin3e640_stop lin3e637_depth lin3r_rules lin3e20_zone lin3b2_rle lin3e636_ports lin3e606_gate lin3e762_ten
 lin3e762_edge lin3e756_wide lin3e617_path lin3e763_chain lin3e763_prices lin3e687_range lin3e762_post lin3e643_chain lin3e690_price lin3e619_join
 lin3e763_law lin3e628_ratio lin3e638_origin lin3e626_kind lin3e738_exact.
Local Opaque firstPrice lin3e565_tail.thirdLength lin3e642_pay.visits_left lin3e583_block.routePaid lin3e644_row.rowFacts initialBill lastPrices
 lin3e630_seed.fourFund rowFund amount altitude profile dP Pnx.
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
 pose proof (proj1 (clock_visits n D P (rowIn d r) 10 x K X L U)) as Flat.
 destruct (saved_block d r 3 p R v t c A G RC ltac:(lia) eq_refl (proj1 (proj2 St))
    (proj1 (proj2 (proj2 St))) Pay F Empty Flat Start) as (dst & w & Move & End & Out & Ex).
 exists v,R,dst,w. exact (conj Pay (conj Tail (conj Move (conj End (conj Out Ex))))).
Qed.
(* a visit of row z at date 10, the far side read as s, p *)
Definition visitTen s p n D z dst :=
 let k:=level n in let d:=originD k z in let r:=originR k z in let q:=S (Pnx (dP d)) in
 exists rho v R w,rho<4 /\ payBand p q v /\ suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 clockState n D (dP d) (rowIn d r) R 10 w dst /\ atTen d r 3 v w /\ stableSize s p q /\ exactTen d r 3 w /\ lastPrices d r 3.
Theorem paid_edge_v n z D s p digit c :
 let k:=level n in 6<=k ->
 postShort n D (originD k z) (originR k z) s p digit (k-1) c ->
 priceGuard k D z -> exists dst,c -[tm]->+ dst /\ visitTen s p n D z dst.
Proof.
 intros k K Start ((x & X & L) & U & F). destruct (both_regular k (S z) ltac:(lia)) as [G RC].
 destruct (initial_row_v n D _ _ _ _ _ _ c x ltac:(fold k;lia) X L U G RC F Start)
   as (v & R & dst & w & Band & Tail & Move & End & Ten & Ex).
 exists dst. split;[exact Move|]. exists digit,v,R,w.
 exact (conj (proj1 (proj2 Start)) (conj Band (conj Tail (conj End (conj Ten (conj (proj1 (proj1 Start)) (conj Ex F))))))).
Qed.
Theorem wide_age_ten_v n t u g r z h src :
 let k:=level n in k=z+7 -> Wide n t u g r z h src -> h<>Early ->
 exists dst,src -[tm]->+ dst /\ visitTen (nextKind (Swept t) r) (nextSize (Swept t) u (altitude k (S z)) r) n (windowRows k z) z dst.
Proof.
 intros k E [A B] Later.
 assert (Fit:fitsDepth k z t u g) by (destruct h;[| |contradiction];destruct B as (_ & _ & F);exact (proj2 (bracket _ _ _ _ _) F)).
 destruct (exact_frame k z E (window_prices k z E)) as (L & N & G).
 destruct (shifted_start n t u g r src z A ltac:(fold k;lia) Fit)
    as (c & Run & D & digit & Size & _ & Budget & Low & R & v & w & Tail & Pay & Slots & State).
 destruct (paid_edge_v n z (windowRows k z) (nextKind (Swept t) r) (nextSize (Swept t) u (altitude k (S z)) r) digit c
   ltac:(fold k;lia)) as (dst & Step & End);[|exact G|exact (ex_intro _ dst (conj (progress_trans _ _ _ _ Run Step) End))].
 split;[exact Budget|]. split;[exact Low|]. exists R,v,w.
 refine (conj Tail (conj Pay (conj Slots _))).
 exact (identify_pending _ _ _ D _ _ _ _ _ (windowRows k z) State (eq_trans Size (eq_sym L)) N
   (lin3e619_join.paid_prefix _ 3 10 ltac:(lia) (proj1 (proj2 G)))).
Qed.
End Far.
End lin3f47_edge.

Module lin3zh0_arrive.
(* Arrival at level 6: the train stops over the row d4K; the contact row is profile k 0. Any level k >= 6. Inv6 is lin3e606_gate.LevelInv with 2 <= n and
   a reserve for the d4K row only. *)
Import Individual62 lin3e584_space lin3e573_guard lin3e686_chain lin3e599_lift lin3e578_four lin3e546_gate lin3e596_reserve lin3e602_seed
 lin3e615_root lin3e623_root lin3e688_lift lin3e233_mark lin3e366_train lin3e224_rear lin3e394_rows lin3e526_path lin3e233_train lin3e582_path
 lin3e529_room lin3e279_rows lin3e610_shift lin3e13_turn lin3r_round lin3e529_join lin3e621_rows lin3e620_light lin3e605_split lin3e223_place
 lin3e540_touch lin3e401_scale lin3e525_relay lin3e582_flow lin3e602_drive lin3e615_cross lin3e688_back lin3e525_depth lin3e540_entry lin3e548_count
 lin3e607_prefix lin3e606_run lin3e227_start lin3e525_bridge lin3e687_row lin3e688_route lin3e614_tower lin3e20_zone lin3e476_step lin3e42_fast
 lin3e686_room lin3e213_train lin3e214_end lin3e216_room lin3e614_save lin3e619_band lin3e618_range lin3e687_plan lin3e93_sweep lin3r_rules
 lin3e221_loop lin3e584_plan lin3e606_gate lin3e612_all lin3e615_edit lin3e91_chain lin3b2_rle lin3e687_range lin3e621_exit lin3e550_first
 lin3e688_plan lin3e688_leaf lin3e688_entry lin3e688_credit lin3e623_resume lin3e617_path lin3e617_lift lin3e614_seed lin3e619_guard lin3e41_tow
 lin3e584_row lin3e688_clock lin3e597_cut.
Local Opaque rowClock sendAt atDate bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt lin3e529_join.newRows paidRows
 touchDate duration lin3e35_kap.P0K lin3e642_pay.visits_left lin3e597_height.contactHeight lin3e93_sweep.p4 lin3e687_row.dbAt exitRear.
Definition d6 k := lin3e41_fin.d4K k 0 0 0.
Definition r6 k := lin3e572_step.nextBase (lin3e437_six.secondD k) (lin3e554_source.initialUpper k).
Definition p6 k := lin3e521_scale.dbHeight (dP (d6 k)) (lin3e564_request.riseHeight k).
Definition e6 k := lin3e573_guard.nextHeight k.
Definition g6 k := lin3e570_ready.childClock (d6 k) (r6 k).
Definition snd6 k v := lin3e570_slots.sentAt (d6 k) (r6 k) 5 (N.of_nat v).
Definition ask6 := Nat.iter 1 lin3e599_lift.parentDate 4.
Definition touch6 := lin3e601_depth.returnDate 1 4.
Definition fits6 k bare q gd := p6 k+3<=reserve_at bare q /\ q<=sizeLimit bare (e6 k) /\ (Z.of_nat gd<=p4 (e6 k-3))%Z.
Definition Inv6 n bare q gd (rho:nat) (src:Q*tape) :=
 let I:=reserve_at bare q in
 2<=n /\ c0 -[tm]->+ src /\ lin3e502_close.reserve_fits n bare q /\ lin3e358_entry.room_after n gd (3*p4 I)%Z /\
 src=lin3e96_ind.DthAt (S n) (Fb1R (S n)) false gd (right_at bare q) /\ p6 (level n)+3<=I /\ rho=gd mod 4.
Definition resume6 k := lin3e623_root.resumesThree (dP (profile k 0)) (g6 k) (snd6 k) k ask6 1 (dP (d6 k)).
Lemma prices6 k : p6 k=lin3e564_request.riseHeight k+2*dP (d6 k)+5 /\ e6 k=p6 k+4*dP (d6 k)+12.
Proof.
 pose proof (lin3e596_reserve.successive_height (dP (d6 k)) (lin3e564_request.riseHeight k)) as E.
 change (e6 k=lin3e564_request.riseHeight k+6*dP (d6 k)+17) in E. unfold p6,lin3e521_scale.dbHeight,lin3e371_end.endHeight,lin3e20_zone.PEof. lia.
Qed.
Lemma size6 k : dP (d6 k)=4*lin3e514_deficit.upstairs k+8.
Proof. change (dP (d6 k)) with (Pnx (lin3e514_deficit.upstairs k)). unfold Pnx. lia. Qed.
Lemma space6 k : 6<=k -> lin3e564_request.riseHeight k+6<=PEof (dP (d6 k)).
Proof.
 intro K. pose proof (proj1 (lin3e596_reserve.reserve_prices k)) as E. rewrite size6.
 pose proof (lin3e514_deficit.exponent_distance k) as J. assert (5<=lin3e35_kap.P0K k) by (pose proof (lin3e681_scale.scale_large6 k K);lia).
 unfold PEof in *. lia.
Qed.
Lemma conditions6 k bare q gd : fits6 k bare q gd -> 64<=q-2 /\ far_scale (e6 k) (farSize bare q).
Proof.
 intros (P & Q & _). destruct (prices6 k) as [D E]. pose proof (size6 k) as S0.
 assert (U:8<=lin3e514_deficit.upstairs k) by (unfold lin3e514_deficit.upstairs,lin3e223_place.upperP,Pnx;lia).
 unfold reserve_at in P. unfold sizeLimit in Q. unfold far_scale,farSize. destruct bare;repeat split;lia.
Qed.
Theorem opening6 n bare q gd rho src : Inv6 n bare q gd rho src ->
 exists f j c,f<=gd /\ f mod 4=rho /\ src -[tm]->+ c /\ lin3e602_seed.measuredSeed n bare q f j c.
Proof.
 intros (N & _ & (_ & Fit & _) & Room & Start & _ & ->).
 assert (K:6<=level n) by (unfold level;lia).
 destruct (lin3e473_tower.enough_depth _ _ Fit) as (B & T).
 destruct (lin3e368_regular.budget_start _ _ B) as (A & F).
 pose proof (lin3e607_parent.initial_parent (S n) (Fb1R (S n)) gd (right_at bare q) _
   (Z.of_nat gd,(Z.of_nat gd mod 4)%Z) src A Room (conj (Z.le_refl _) eq_refl) Start) as P.
 assert (M:1<=S n) by lia.
 pose proof (lin3e407_stack.regular_four_more_tag _ _ _ _ _ _ M P) as U.
 pose proof (lin3e407_stack.regular_stack_law_tag _ _ _ _ _ _ M F U) as S0.
 pose proof (lin3e607_stack.preserve_odd (S n) _ _ _ _ _ K S0) as O.
 pose proof (lin3e607_stack.preserve_saved (S n) _ _ _ _ _ K B O) as V.
 pose proof (lin3e607_joinv.preserve_join n _ _ _ _ _ K V) as J.
 pose proof (lin3e607_train.preserve_return n _ _ _ _ _ K T J) as E.
 destruct (lin3e607_seed.tag_seed n src bare q _ K E) as (f & j & c & L & R).
 exists f,j,c. destruct L as [U1 V1]. split;[exact (proj2 (Nat2Z.inj_le _ _) U1)|].
 split;[|exact R]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. exact V1.
Qed.
Theorem lone6 k x : 6<=k -> k<60 -> firstPrice k x -> lin3e537_cross.loneAdmission (profile k 0) (g6 k 0).
Proof.
 intros K W X. pose proof (lin3e642_short.pay_lone6 k K W) as L.
 assert (A:g6 k 0=amount k 0).
 { unfold g6,lin3e570_ready.childClock. destruct (profile_next k 0) as (_ & _ & _). change (amount k 0) with (lin3e572_step.nextBase (d6 k) (lin3e566_law.thirdValue k 0)).
   unfold r6. rewrite <-(lin3e597_fund.start_regular k x ltac:(lia) X). reflexivity. }
 rewrite A. exact L.
Qed.
Theorem leaf6 k x y I v :
 let R:=lin3e572_real.thirdData k x in let d:=lin3e572_depth.desc R in let r:=lin3e572_depth.base R in let p:=lin3e572_depth.height R in let f:=lin3e584_row.profile k 0 in
 6<=k -> 21<=lin3e572_depth.limit R -> 3<=lin3e565_tail.thirdLength y -> lin3e550_first.firstPrice k x -> lin3e597_cut.thirdLimit k x y ->
 lin3e537_cross.loneAdmission f (lin3e570_ready.childClock d r 0) ->
 lin3e583_depth.routeFrom R I v ->
 lin3e623_lift.callPlan (lin3e41_tow.dP f) (lin3e570_ready.childClock d r) (fun q=>lin3e570_slots.sentAt d r 5 (N.of_nat q)) R v 4
  (lin3e521_scale.dbHeight (lin3e41_tow.dP d) p) (lin3e521_scale.dvHeight (lin3e41_tow.dP d) p) 0 (lin3e41_tow.dP d).
Proof.
 intros R d r p f K Lm L3 X Y Lone V.
 pose proof (lin3e583_link.prior_link _ _ _ (lin3e597_link.regular_third_link k x y _ K X Y (le_n _))) as L.
 destruct L as (N & _ & _ & Rg & Sp & _ & F & Ini & Pay & _ & _).
 assert (R5:5<=lin3e41_tow.dP d) by (pose proof (proj1 (proj1 Rg)) as Q;change (5<=lin3e41_tow.dP d);unfold d,R;lia).
 unfold f in Lone |- *; rewrite lin3e584_row.profile_zero in Lone |- *.
 refine (lin3e623_top.calls_leaf _ d r (lin3e572_depth.limit R) p I v R5 Rg Sp F Ini _ (proj1 N) _ Lone Lm V).
 - intros i J. apply Pay. exact (Nat.le_trans _ _ _ J L3).
 - exact (lin3e42_fast.regA_PL k (S (S (lin3e584_row.rowIndex 0))) ltac:(lia)).
Qed.
Theorem plan6 n bare u f j c :
 let k:=level n in let i:=reserve_at bare u in
 6<=k -> k<60 -> lin3e602_seed.measuredSeed n bare u f j c -> p6 k+3<=i ->
 exists x,firstPrice k x /\ S ask6+2*duration 1<=x /\ rootLimit k touch6 /\ plans k j ask6 (p6 k) (e6 k) (resume6 k).
Proof.
 intros k i K W A C. destruct (prices6 k) as [M N]. destruct (lin3e596_reserve.reserve_prices k) as [J1 _].
 destruct (lin3e602_seed.seed_origin n bare u f j c K ltac:(fold k i;lia) A) as (O & B & x & X & R).
 fold k i in X,R.
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (lin3e688_lift.stack_projection (dP (profile k 0)) (g6 k) (snd6 k) i
   (fun t=>match t with 0=>lin3e572_real.secondData k x | S _=>lin3e572_real.thirdData k x end) 1 _
   ltac:(intros [|t] T;[exact (lin3e583_link.prior_link _ _ _ (lin3e577_embed.include_link _ _ _ (lin3e596_link.regular_link k x i K X ltac:(lia))))|lia]) R) as (v & V & F).
 assert (Q:21<=lin3e565_tail.thirdLength x /\ 3<=lin3e565_tail.thirdLength y).
 { destruct (lin3e641_early.third_room6 k (k-6) x y ltac:(lia) X Y) as [Q1 Q2]. change (lin3e641_seed.bound_age (S (k-6))) with (4*lin3e641_seed.bound_age (k-6)+12) in Q1.
   assert (9<=lin3e641_seed.bound_age (k-6)) by (destruct (k-6) as [|b];[exact (le_n _)|change (9<=4*lin3e641_seed.bound_age b+12);lia]). lia. }
 pose proof (F 4 _ _ _ _ (leaf6 k x y i v K (proj1 Q) (proj2 Q) X Y (lone6 k x K W X) V)) as P.
 rewrite Nat.add_0_r in P.
 exists x. split;[exact X|]. split;[exact (proj1 P)|].
 exact (lin3e623_root.prepare_three _ _ _ k j x ask6 _ _ _ _ K X O B P).
Qed.
Lemma profile6 k ds : 6<=k -> sizeD (child_size ds) (p6 k-2)=e6 k -> RegA (dP (d6 k)) /\ child_size ds=S (Pnx (dP (d6 k))).
Proof.
 intros K H. split;[exact (regA_PL k 3 ltac:(lia))|]. destruct (prices6 k) as [E D]. unfold sizeD,z3 in H. unfold Pnx. lia.
Qed.
Local Transparent lin3e529_join.newRows paidRows.
Theorem bounded6 n bare j Q p b c d ds row ss u x :
 let k:=level n in let r:=atDate k Q in
 let e:=sizeD (child_size (d::ds)) (p-2) in let Rt:=right_at bare j in
 let w:=newRows (d::ds) (row::ss) r p in
 6<=k -> p=p6 k -> e=e6 k ->
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat b<=p4 (z3 (child_size (d::ds)) (p-2)))%Z ->
 shortPath d ds row ss r -> scales3 (child_size (d::ds)) (p-2) ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 crossed_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) p b Rt c ->
 exists R v last,snd (exitRear bare j e (b mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k r e Rt w K E Alt Room Min Size Top Short Scale Carry Rows.
 destruct (profile6 k (d::ds) K ltac:(rewrite <-E;exact Alt)) as [Reg Width].
 pose proof (short_light _ _ _ _ _ _ Reg Width Short) as Light.
 destruct (restore_paid _ _ _ _ _ _ _ _ bare j c Scale Min Size Top Light Rows)
   as ((R & F) & v & Bs & dst & Low & Price & Ge & Run & Exit & Gap).
 specialize (Gap R (upperP k)). rewrite <-F in Gap.
 assert (B:exitBand j e v) by exact Price.
 exists R,v. unfold w,newRows. rewrite (change_token _ _ _ _ _ _ _ Short).
 destruct Exit as [(tail & Eq & D)|D].
 - rewrite Eq in Gap. replace v with (v+2-2) in Gap at 1 by lia.
   destruct (shift_room n (Fb1R (S n)) Q u x Bs (v+2) tail R _
     Room Carry Ge ltac:(lia) Gap) as (last & Path & A).
   rewrite D in Run. exists last. exact (conj F (conj B (conj (progress_trans _ _ _ _ Run Path) A))).
 - rewrite <- (lin3e13_turn.rs_tl0_rep v _) in Gap.
   destruct (shift_room_word n (Fb1R (S n)) Q u x Bs (repeat Tp (S v)) _ R _
      Room Carry Ge eq_refl Gap) as (last & Path & A).
   rewrite D in Run. exists last. exact (conj F (conj B (conj (progress_trans _ _ _ _ Run Path) A))).
Qed.
Local Opaque lin3e529_join.newRows paidRows.
Theorem route6 n bare j f Q z w c :
 let k:=level n in let p:=p6 k in let e:=e6 k in
 6<=k -> roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat f<=p4 (e-3))%Z -> p+3<=reserve_at bare j ->
 measured n (Fb1R (S n)) bare j f Q true p z c ->
 routeAt (upperP k) (atDate k Q) true p z false e w ->
 exists R v last,snd (exitRear bare j e (f mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k p e K Room Min Size Top P M V.
 destruct (forward_plan _ _ _ _ _ _ _ _ _ _ P M V)
    as (_ & s & Path & d & ds & row & ss & u & x & A & B & E & W & C & Rows).
 rewrite E in Size,Top. rewrite drop_height in Top.
 destruct (bounded6 n bare j Q p f s d ds row ss u x K eq_refl
   (eq_sym E) Room Min Size Top A B C Rows) as (R & v & last & F & L & T & At).
 exists R,v,last. rewrite E,W. exact (conj F (conj L (conj (progress_trans _ _ _ _ Path T) At))).
Qed.
Definition resumed6 n bare q rho last :=
 let k:=level n in let e:=e6 k in
 exists R v w x, snd (exitRear bare q e rho)=den R 0inf /\
 exitBand q e v /\ resume6 k w /\ firstPrice k x /\
 S (ask6)+2*duration (1)<=x /\
 freeAt n (Fb1R (S n)) R (S (touch6)) (paidRows v w) last.
Theorem entry6 n bare q gd rho src :
 let k:=level n in k<60 ->
 Inv6 n bare q gd rho src -> fits6 k bare q gd ->
 exists dst,src -[tm]->+ dst /\ resumed6 n bare q rho dst.
Proof.
 intros k W0 A D. destruct (conditions6 _ _ _ _ D) as [Min Size].
 destruct D as [H [_ Cap]].
 assert (K:6<=k) by (destruct A as (N & _);unfold k,level;lia).
 destruct (opening6 _ _ _ _ _ _ A) as (f & j & c & U & M & P & Seed).
 destruct (plan6 n bare q f j c K W0 Seed H) as (x & X & Hours & Bound & z & w & T & V & G).
 pose proof (proj2 (ceiling_count n (touch6) ltac:(fold k;lia) Bound)) as Room.
 set (p:=p6 k) in *. set (e:=e6 k) in *.
 destruct (marked_run n (Fb1R (S n)) bare q f 0 (touch6) true (firstHeight k) (zStart k j)
    true p z c (fun _=>earlier_room n (0+touch6-1) (S (touch6)) ltac:(lia) Room) H T (proj2 Seed))
    as (b & s & B & Digit & Run & Money).
 assert (Top:(Z.of_nat b<=p4 (e-3))%Z) by
    exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) (Nat.le_trans _ _ _ B U)) Cap).
 destruct (route6 n bare q b (touch6) z w s K
    (earlier_room n _ _ (Nat.le_succ_diag_r _) Room) Min Size Top H Money V)
    as (R & v & last & F & Y & Path & Free).
 rewrite Digit,M in F. exists last. split.
 - exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Run) Path).
 - exists R,v,w,x. exact (conj F (conj Y (conj G (conj X (conj Hours Free))))).
Qed.
Theorem band6 k bare q gd v :
 let P:=dP (d6 k) in
 6<=k -> fits6 k bare q gd ->
 exitBand q (e6 k) v ->
 wideCredit P v /\ (Z.of_nat v<=p4 (Pnx (Pnx P)))%Z.
Proof.
 intros P K (A & B & _) [Lo Hi].
 destruct (prices6 k) as [D E]. fold P in D,E.
 pose proof (space6 k K) as T. fold P in T.
 unfold reserve_at in A. unfold sizeLimit in B.
 split.
 - eapply Z.le_trans;[|exact Lo]. apply compare_p4. unfold Pnx,PEof. destruct bare;lia.
 - eapply Z.le_trans with (p4 (q+e6 k+5)).
   + rewrite p4plus. change (p4 5) with 1024%Z. pose proof (four_pos (q+e6 k)). lia.
   + apply compare_p4. unfold PEof in T. unfold Pnx. destruct bare;lia.
Qed.
Theorem payment6 k bare q gd v x y :
 6<=k -> k<60 -> firstPrice k x -> thirdLimit k x y ->
 fits6 k bare q gd -> exitBand q (e6 k) v ->
 shortInterval (dP (profile k 0)) (g6 k 0) (snd6 k v).
Proof.
 intros K W X Y G V. destruct (band6 _ _ _ _ _ K G V) as [B T].
 pose proof (lin3e583_link.prior_link _ _ _ (lin3e597_link.regular_third_link k x y _ K X Y (le_n _))) as L.
 destruct L as (_ & _ & _ & _ & _ & _ & _ & _ & H & _).
 exact (transfer_short (d6 k) (r6 k) 0 v (profile k 0)
    (regA_PL k 3 ltac:(lia)) B T (H 0 (Nat.le_0_l _)) eq_refl
    (regA_PL k (S (S (rowIndex 0))) ltac:(lia)) _ (lone6 k x K W X)).
Qed.
Lemma hours6 ds : length ds=2 -> clockAt ds 3=S ask6+2*duration 1.
Proof. intro E. pose proof (caller_time ds) as C. rewrite E in C. change (4^2) with 16 in C. change ask6 with (lin3e599_lift.parentDate 4). unfold lin3e599_lift.parentDate,lin3e565_seed.thirdDate. cbn [duration]. lia. Qed.
Definition merged6 n bare q rho dst :=
 let k:=level n in let d:=profile k 0 in let g:=g6 k in
 exists R v ds x, snd (exitRear bare q (e6 k) rho)=den R 0inf /\
 exitBand q (e6 k) v /\ firstPrice k x /\ length ds=S (1) /\
 due ds 3 /\ clockAt ds 3<=x /\
 shortInterval (dP d) (g 0) (snd6 k v) /\
 lin3e617_lift.pending n (Fb1R (S n)) R ds (dP d) g 1 (merged (dP d) (g 0) (snd6 k v)) dst.
Theorem merge6 n bare q gd rho src :
 let k:=level n in k<60 ->
 Inv6 n bare q gd rho src -> fits6 k bare q gd ->
 exists dst,src -[tm]->+ dst /\ merged6 n bare q rho dst.
Proof.
 intros k W0 A G. assert (K:6<=k) by (destruct A as (N & _);unfold k,level;lia).
 destruct (entry6 n bare q gd rho src W0 A G)
    as (s & Run & R & v & w & x & Rear & B & J & X & Hours & Free).
 destruct (J v (proj1 (band6 k bare q gd v K G B))) as [Rest T].
 change (S touch6) with (lin3e551_gap.launch (S ask6)) in Free.
 destruct (resume_three n (Fb1R (S n)) R _ _ _ (1) (S (ask6)) x (paidRows v w) s
   K X ltac:(lia) Rest T Free) as (ds & c & Len & D & Path & Pending).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (payment6 k bare q gd v x y K W0 X Y G B) as Short.
 exists c. split;[exact (progress_trans _ _ _ _ Run Path)|].
 exists R,v,ds,x. refine (conj Rear (conj B (conj X (conj Len (conj D _))))).
 split;[rewrite (hours6 ds Len);exact Hours|exact (conj Short Pending)].
Qed.
End lin3zh0_arrive.
