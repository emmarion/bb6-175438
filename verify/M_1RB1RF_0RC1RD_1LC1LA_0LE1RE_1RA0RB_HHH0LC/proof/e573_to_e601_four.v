(* 15 former files, each a module of its old name. *)
From L3 Require lin3w11_mass lin3e540_visit.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e110_to_e766_turn e12_to_e12_place e137_to_e293_walk e15_to_e17_bval e197_to_e356_size
 e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e252_to_e620_drop e270_land_to_land e270_to_e615_leaf e27_to_e38_up
 e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor
 e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e445_to_i49_final e478_to_e478_gen e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e495_to_e498_short
 e508_to_e510_size e516_to_e581_gate e53_to_e231_rear e540_to_e559_prefix e556_to_i44_tape e560_to_e565_chain e595_to_e595_mass e724_to_xv5_poly
 e83_to_e105_model e89_to_e493_accept e9_to_e16_pi ex6_to_ex6_row ex6_to_ex6_wave h17_to_x17_mark h42_to_xg2_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f34_rows.
(* Selling the gap leaves a reduced fee in the last slot. *)
Import lin3e257_budget lin3e767_walk.
Definition paidFields P x g : fields :=
 match spentSlot P x g with
 | (G::_,a,b) => (0,G,a,b)
 | ([],a,b) => (0,0%N,a,b)
 end.
End lin3f34_rows.

Module lin3e588_cost.
Import lin3e38_lvl lin3e39_inst lin3e41_tow lin3e41_fin lin3e40_w4 lin3e42_fast
 lin3e437_six lin3e476_step lin3e566_stream
 lin3e573_order lin3e584_row lin3e584_plan lin3w11_mass lin3i25_sizes.
(* The inward walk and the return use the same row indices, starting
   with j = 0 for row two. Only their stopping rules differ. *)
Definition rD := lin3e267_class.descriptor.
Fixpoint rowValue o k j :=
 match j with
 | 0=>@lin3h22_values.amountAt o k 0
 | S i=>rowSend (rD k i) (rowValue o k i) 0
 end.
Definition rR := rowValue false.
Definition lineR := rowValue true.
Definition rH := ordinaryHeight.
Lemma row_width k j : dP (rD k j)=rowP (lin3e20_zone.Pnx (lin3e223_place.upperP k)) j.
Proof.
 induction j as [|j IH];[reflexivity|]. cbn [rowP]. rewrite <-IH. reflexivity.
Qed.
End lin3e588_cost.

Module lin3e698_toll.
Import lin3e27_geo lin3e38_sz lin3e39_inst lin3e227_upper.
Local Open Scope Z_scope.
Lemma toll_bound P l a :
 RegSz P -> 2<=l -> a<=l*4^Z.of_nat P ->
 vL l a (tollL P)<=16*(l*4^Z.of_nat P).
Proof.
 intros R L A. unfold vL,tollL. rewrite (UK_R _ R).
 pose proof (L_A _ R). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 nia.
Qed.
End lin3e698_toll.

Module lin3e648_mark.
Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e41_fin lin3e42_fast lin3e40_w4 lin3e437_six lin3e570_row
 lin3e573_order lin3e587_inside lin3e588_cost lin3e644_floor
 lin3h32_line lin3h32_rows lin3ex6_wave lin3w11_mass lin3e581_paid lin3e229_hit.
Local Opaque rowFund rowPrice.
Import lin3x17_row lin3xk4_tight.
Local Open Scope Z_scope.
(* The minimum, the final price and the marker tests are all that
   the prefix needs. Only the exponent at the first opening differs. *)
Lemma prefix b k j r : (j+4<=k)%nat ->
 let d:=rD k j in let W:=entryMass b k j in let U:=prefixLimit k j in
 capital d r=W -> rowPrefix d W r U.
Proof.
 intros J d W U Origin. assert (K:(4<=k)%nat) by lia.
 pose proof (proj1 (tower_descriptor k j K ltac:(lia))) as D.
 destruct (scaled b k j K) as [[Pos _] Carried]. fold W in Pos,Carried.
 split;[exact D|]. split;[exact (regA_PL k (S (S j)) ltac:(lia))|]. split;[lia|]. split.
 - split.
   + destruct j as [|j].
     * exact (level_floor k 0 2 (lin3h68_root.startMassL b k)
        (lin3e15_inst.ucz3 lin3k_phi.pA) _ K (lin3h68_root.start_positive b k K) ltac:(lia) eq_refl Origin).
     * exact (level_floor k (S j) 3 _ (classAt (S j)) r K (proj1 (proj1 (scaled b k j K)))
        ltac:(lia) ltac:(destruct j as [|[|z]];reflexivity) Origin).
   + apply (proj2 (lin3e586_gain.price_strict _ (dkap d) _ _ (proj1 (proj2 D)))).
     change (capital d (valueAt d r U (U/2))<vL (dlam d) (dkap d) (dM d+1)).
     rewrite mass_mark,Origin by (assumption || (apply Nat.Div0.div_le_upper_bound;lia)).
     exact (priced b k j J).
 - split;[exact Origin|].
   exact (conj (carried_ok k j W K ltac:(lia) Carried) (carried_hit k j W K ltac:(lia) Carried)).
Qed.

(* The first two blocks of a paid prefix determine the entire next
   clock. Both origins can always pay for the first call. *)
Theorem inward b k j : (j+4<=k)%nat ->
 rowPrefix (rD k j) (entryMass b k j) (rowValue b k j) (prefixLimit k j).
Proof.
 intro J. induction j as [|i IH].
 - apply (prefix b k 0 _ J).
   pose proof (@lin3h20_adm.call_mass b k 0 ltac:(lia)
     (lin3h68_root.origin_early b k 10 ltac:(lia) ltac:(lia))) as A.
   rewrite Z.pow_0_r,Z.mul_1_l in A. exact A.
 - apply (prefix b k (S i) _ J).
   exact (lin3h42_mass.clock_mass _ _ _ _ (IH ltac:(lia)) (prefix_room k i ltac:(lia))).
Qed.
End lin3e648_mark.

Module lin3e686_room.
Import Individual62 lin3e20_zone lin3e35_kap lin3e41_tow lin3e476_step lin3e514_deficit lin3e521_scale
 lin3e584_plan lin3e588_cost lin3e684_depth.
Local Opaque altitude.
Lemma reserve_space k j : 4<=k -> j+4<=k ->
 spacing (dP (rD k j)) (rH k j) /\ rH k j+6<=PEof (dP (rD k j)).
Proof.
 intros K J.
 assert (R:forall t,t+4<=k -> rH k t+6<=PEof (dP (rD k t))).
 { intros t L. pose proof (height_line k t).
   change (ordinaryHeight k t+6<=PEof (lin3e38_lvl.PL k (S (S t)))).
   pose proof (lin3e92_crossz.lK_lin k ltac:(lia)). unfold P0K,PEof in *. lia. }
 split;[|exact (R j J)].
 induction j as [|j IH];[exact (start_spacing k)|].
 exact (proj2 (proj2 (spacing_step _ _ (IH ltac:(lia)))) (R j ltac:(lia))).
Qed.
End lin3e686_room.

Module lin3e767_fund.
Import lin3e41_tow lin3e570_row lin3e525_tick lin3e288_reserve lin3e565_seed lin3e565_tail lin3e729_caller lin3e566_stream.
Definition slotFee d r y :=
 let h:=thirdLength y in let v:=thirdDate h in
 hold (dP d) (rowGap d r h) (rowPrice d r v).
Local Opaque lin3e570_row.rowPrice.
Lemma phase_one d r y :
 y=S (thirdDate (thirdLength y)) ->
 returnFields d r y=(S (thirdDate (thirdLength y)/2),sixGap (dP d),Some (slotFee d r y),None).
Proof.
 intro H. unfold returnFields. cbv zeta.
 replace (y-thirdDate (thirdLength y)) with 1 by lia. reflexivity.
Qed.
Local Transparent lin3e570_row.rowPrice.
End lin3e767_fund.

Module lin3f59_rows.
(* Plain digits depend on the shape of a row and its opening value.
   The scale and the stopping rule enter only when the row is read. *)
Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e42_fast lin3e570_row lin3e39_inst
 lin3e588_cost lin3e664_prefix lin3e725_tag lin3e735_plain.
Definition basicRow d r u : Prop :=
 RegA (dP d) /\ plainRow d r /\ forall i,i<u -> rowFund d r i.
Lemma plain_prefix k j W r U : 4<=k ->
 lin3x17_row.rowPrefix (rD k j) W r U -> plainRow (rD k j) r.
Proof.
 intros K Paid. split;[exact (lin3i37_row.rect_viable _ _ _ _ Paid)|].
 split;[|exact (tier_residue k (S j) K)].
 change (PL k (S (S j)) mod 4=0).
 apply Nat.mod_divide;[lia|]. exists (PL k (S j)+2). rewrite lin3e681_scale.show_PL. unfold Pnx. lia.
Qed.
End lin3f59_rows.

Module lin3zh2_arm.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e93_sweep lin3e221_loop lin3e223_place lin3e233_mark
 lin3e279_rows lin3e437_six lin3e526_stop lin3e540_visit lin3e549_bounds lin3e570_row lin3e572_start
 lin3e583_pass lin3e588_cost lin3e614_save lin3e636_ports lin3e636_base lin3e626_kind
 lin3e626_direct lin3e626_leaf lin3e628_ratio lin3e725_tag lin3e619_place lin3h05_origin
 lin3h15_e504_hist lin3h52_chain lin3x17_row lin3xk4_tight lin3f59_rows lin3i13_top.
Local Open Scope nat_scope.
Local Opaque child_size.
Section Far. Context {ic:lin3e476_step.Far}.
Definition firstDeal W s p := Deal (S (Pnx W)) (largeToken W) (fun R=>suffix s p=den R 0inf).
Definition lastDeal s p q (good:nat->Prop) :=
 Deal q (fun a=>payBand p q (N.to_nat (a-2)))
  (fun T=>exists rho,good rho /\ suffix (nextKind s rho) (nextSize s p q rho)=den T 0inf).
Lemma stable_guard s p q : stableSize s p q -> directGuard s p q.
Proof. unfold stableSize,directGuard,scales3,lin3e292_room.separation. destruct s;cbn [slack];lia. Qed.
(* A client can retain any property of the digit read at the last
   payment. The size estimates work for all digits. *)
Definition readings P r z (good:nat->Prop) :=
 forall d ds row ss,dP d=P -> shortPath d ds row ss r ->
 z=zoneT (d::ds) (row::ss) [] -> good (bres (leafReading (d::ds) (row::ss) r)).
Lemma direct_issue o n s p q (good:nat->Prop) R Q z :
 let k:=level n in let r:=@due o k Q in
 roomAtO o n Q -> directGuard s p q -> suffix s p=den R 0inf ->
 readings (upperP k) r z good ->
 issue (upperP k) (@due o k) (lastDeal s p q good) (freeAtO o n R) (freeAtO o n) Q z.
Proof.
 intros k r Room Guard Rear Read wf c (d & ds & row & ss & J & A & Width & Eq & W) Free.
 rewrite Eq in Free. set (rho:=bres (leafReading (d::ds) (row::ss) r)).
 change (child_size (d::ds)=q) in Width.
 destruct (read_exit o n Q d ds row ss R c (payBand p q)
    (suffix (nextKind s rho) (nextSize s p q rho)) Room J A Free)
   as (T & v & dst & Tail & Band & Run & End).
 { intros l src Mid Cap Hold. rewrite <-Rear in Hold. rewrite <-Width in Guard |- *.
   exact (direct_leaf s p _ _ _ _ _ Guard Mid Cap Hold). }
 exists (N.of_nat (v+2)),T,dst. split.
 - cbn [price lastDeal]. replace (N.to_nat (N.of_nat (v+2)-2)) with v by lia. exact Band.
 - split;[exists rho;exact (conj (Read _ _ _ _ J A Eq) Tail)|].
   split;[exact Run|]. rewrite W. exact End.
Qed.
(* Two visits prepare the contact. The third pays. Only the final
   seven visits need a continuation beyond the third call. *)
Theorem ten_base d W r U u s p good R (B A:visitState) m c :
 let P:=dP d in let g:=rowIn d r in let q:=S (Pnx P) in
 let D:=lastDeal s p q good in
 rowPrefix d W r U -> 9<=U -> plainRow d r -> largeEntry P u ->
 20<=p -> p+6<=q -> B R 0 (singleton P u) c ->
 2<=m -> canStep regularFees P g m 0 (fun _ _=>B R) ->
 (forall T z b,B T 3 z b -> A T 3 z b) -> flatVisits P g 10 A ->
 issue P g D (B R) B 2 (readyPair P (g 0) (g 1) u) ->
 exists R dst w,rear D R /\ c -[tm]->+ dst /\ A R 10 w dst /\ holdAt P w.
Proof.
 intros P g q D Paid H Plain Entry L High Init M Step Next Flat Pay.
 destruct (ten_plan regularFees d W r U u p false Paid H Plain Entry L High) as (wf & Plan & Exit & Finish).
 destruct (run_plan Step Plan Init M (le_n _)) as (b & Steps & Pair).
 destruct (Pay wf b Exit Pair) as (a & T & mid & Value & Tail & Run & Done).
 destruct (Finish a Value) as (w & Seven & Held).
 destruct (run_plan (Flat T) Seven (Next _ _ _ Done) (le_n _) (le_n _)) as (dst & Move & End).
 exists T,dst,w. split;[exact Tail|]. split;[|exact (conj End Held)].
 exact (evstep_progress_trans _ _ _ _ Steps (progress_evstep_trans _ _ _ _ Run Move)).
Qed.
End Far.

Section Far. Context {ic:lin3e476_step.Far}.
Theorem ten_calls n R u c s p (A:visitState) (good:nat->Prop) :
 let k:=level n in let d:=secondD k in let r:=@lin3h22_values.amountAt false k 0 in let P:=dP d in
 let g:=rowIn d r in let q:=S (Pnx P) in let Start:=callState false n in
 Start R 0 (singleton P u) c -> largeEntry P u ->
 stableSize s p q -> suffix s p=den R 0inf ->
 (forall T z b,Start T 3 z b -> A T 3 z b) -> flatVisits P g 10 A ->
 readings (upperP k) (@due false k (callDate 2))
   (@lin3h52_root.rowD false k 8 (readyPair P (g 0) (g 1) u)) good ->
 exists rho Rt dst w,good rho /\
   suffix (nextKind s rho) (nextSize s p q rho)=den Rt 0inf /\
   c -[tm]->+ dst /\ A Rt 10 w dst /\ holdAt P w.
Proof.
 intros k d r P g q Start Init Entry Size Rear Next Flat Read.
 assert (K:4<=k) by (unfold k,level;lia).
 assert (Cap:funded false n 3) by exact (conj
    (lin3e550_scale.safe_early k 23 K ltac:(lia))
    (lin3e548_count.early_room n 23 ltac:(lia))).
 pose proof (lin3e648_mark.inward false k 0 K) as Paid.
 destruct (ten_base d _ _ _ u s p good R Start A 3 c Paid
   ltac:(unfold prefixLimit;pose proof (lin3e641_seed.age_floor (k-4-0));lia)
   (plain_prefix k 0 _ _ _ K Paid) Entry (proj1 (proj2 Size)) (proj1 (proj2 (proj2 Size)))
   Init ltac:(lia) (root_flat false n 3 Cap R) Next Flat)
   as (T & dst & w & (rho & Digit & Tail) & Done).
 - apply (root_issue false n 3 Cap _ (freeAtO false n R) 2 _ ltac:(lia)).
   exact (direct_issue false n s p q good R (callDate 2) _ (lin3e548_count.early_room n 19 ltac:(lia))
      (stable_guard _ _ _ Size) Rear Read).
 - exists rho,T,dst,w. exact (conj Digit (conj Tail Done)).
Qed.
End Far.
End lin3zh2_arm.

Module lin3e623_top.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e221_loop lin3e223_place
 lin3e521_scale lin3e536_flow lin3e537_cross lin3e540_visit lin3e549_bounds lin3e560_bank
 lin3e565_seed lin3e570_row lin3e570_ready lin3e570_chain lin3e572_start lin3e583_pass
 lin3e583_block lin3e583_four lin3e583_five lin3e583_nine lin3e614_save lin3e626_direct
 lin3e636_ports lin3e636_base lin3e641_seed lin3e725_tag lin3h05_origin lin3h12_route
 lin3h15_e504_hist lin3h50_lift lin3h52_chain lin3h53_stack lin3h56_five lin3i13_top
 lin3x17_row lin3xw3_top lin3ex6u_c_h50_bridge lin3zh2_arm lin3e588_cost lin3xk4_tight.
Local Open Scope nat_scope.

Section Rows.
Context {ic:lin3e476_step.Far}.
Variables (o:bool) (n:nat) (H:nat->nat) (M:nat).
Local Notation k := (level n).
Local Notation D := (rD k).
Local Notation R := (rowValue o k).
Local Notation N := (S M).
Local Notation P i := (dP (D i)).
Local Notation f i := (rowIn (D i) (R i)).
Local Notation F := (fees o).
Local Notation E := (dbHeight (P M) (H M)).
Hypothesis Level : k=M+5.
Lemma row_paid i : i<=N -> rowPrefix (D i) (entryMass o k i) (R i) (bound_age (N-i)).
Proof.
 intro I. replace (N-i) with (k-4-i) by lia. exact (lin3e648_mark.inward o k i ltac:(lia)).
Qed.
(* A parent makes nine visits before its first child visit, and
   four more for each visit of that child. The last paid index
   is therefore eight plus four times the child's visit count. *)
Lemma budgets i l : i+l=M ->
 loneAdmission (D i) (R i) /\ initialBill (D i) (R i) /\
 RegA (P i) /\ forall j,j<=start l -> routePaid (D i) (R i) j.
Proof.
 intro I. pose proof (row_paid i ltac:(lia)) as Paid.
 split;[exact (rect_lone _ _ _ _ Paid)|].
 split;[exact (rect_bill _ _ _ _ Paid ltac:(pose proof (age_floor (N-i));lia))|].
 split;[exact (proj1 (proj2 Paid))|].
 intros j B. apply (rect_paid _ _ _ _ Paid).
 rewrite start_age in B. replace (N-i) with (S l) by lia. cbn [bound_age]. lia.
Qed.
Hypothesis Shapes : forall i,i<=M -> H (S i)=dvHeight (P i) (H i) /\
 exists p,H i=contactHeight F p /\ spacing (P i) p /\ (o=false -> p+6<=PEof (P i)).
Variables (s:lin3e626_kind.suffixKind) (p:nat).
Local Notation q := (S (Pnx (P N))).
Local Notation First := (firstDeal (P M) s p).
Local Notation Last := (lastDeal s p q (fun _=>True)).
Hypothesis Price : 20<=p /\ p+6<=q.
Lemma final_row R0 u c (B:visitState) :
 largeEntry (P N) u -> B R0 0 (singleton (P N) u) c ->
 flatVisits (P N) (f N) 10 B ->
 canPay (P N) (f N) 10 Last (B R0) B ->
 exists T dst w,rear Last T /\ c -[tm]->+ dst /\ B T 10 w dst /\ holdAt (P N) w.
Proof.
 intros Entry Init Flat Pay. pose proof (row_paid N (le_n _)) as Paid.
 rewrite Nat.sub_diag in Paid.
 pose proof (ten_base (D N) _ (R N) 9 u s p (fun _=>True) R0 B B 10 c Paid (le_n _)) as Ten.
 refine (Ten (lin3f59_rows.plain_prefix k N _ _ _ ltac:(lia) Paid) Entry (proj1 Price) (proj2 Price) Init ltac:(lia)
   (Flat R0) (fun _ _ _ H=>H) Flat (Pay 2 _ ltac:(lia))).
Qed.

(* Each recursive call installs one prepared parent around both
   payments. At the bottom, four visits and the first payment
   buy four more, which put a large seed at the final row. *)
Theorem descend l i v : i+l=M -> narrowSeed (P i) v ->
 H i<=E /\
 forall A B c,serves F (P i) (f i) (start (S l)) E First Last A B ->
 A false (H i) 0 (singleton (P i) v) c ->
 exists T dst w,rear Last T /\ c -[tm]->+ dst /\
   layersAt D R i (S l) B T 10 w dst /\ holdAt (P N) w.
Proof.
 revert i v. induction l as [|l IH];intros i v I Seed;
   destruct (budgets i _ I) as (Lone & Bill & Reg & Fund);
   destruct (Shapes i ltac:(lia)) as (Height & h & Eq & Space & More);
   destruct (route_first F _ _ _ _ Reg Space Lone Bill Seed (contact_ready o _ _ _ _ Reg Space Lone Seed))
     as (row & Four & Shape & Short);
   rewrite <-Eq in Four.
 - replace i with M in * by lia.
   split;[exact (lin3e560_request.route_steps _ _ _ _ _ _ _ _ _ _ _ Four)|].
   intros A B c All Start. pose proof All as (Step & Issue & Flat & _).
   destruct (run_plan Step Four Start ltac:(change (4<=49);lia) (le_n _)) as (b & Run & Contact).
   destruct (Issue 4 _ ltac:(change (4<49);lia) _ b (tok_top _ _ _ Short) Contact)
     as (a & R0 & mid & Value & Tail & Pay & Back).
   destruct (birth_large regularFees _ _ _ a false Reg (Fund 0 (Nat.le_0_l _)) Shape Short Value)
     as (Entry & t & Plan & Over).
   destruct (run_plan (Flat R0) Plan Back ltac:(change (9<=49);lia) (le_n _)) as (c1 & Lift & Free).
   destruct (parent_service _ _ 10 Reg Fund _ _ _ _ _ _ All) as (_ & _ & Rest & LastPay).
   destruct (final_row R0 _ c1 _ Entry (ex_intro _ t (conj Over Free)) Rest (LastPay _ Tail))
     as (T & dst & w & Suffix & Finish & End).
   exists T,dst,w. split;[exact Suffix|]. split;[|exact End].
   exact (evstep_progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Pay
     (evstep_progress_trans _ _ _ _ Lift Finish))).
 - destruct (next_narrow o _ _ h _ Reg Space More (Fund 0 (Nat.le_0_l _)) Shape Short)
     as (z & u & Next & Over & Rest).
   rewrite <-Eq,<-Height in Rest.
   pose proof (plan_join F _ _ 0 4 5 _ _ _ _ _ _ _ _ _ Four Rest) as Plan.
   destruct (IH (S i) u ltac:(lia) Next) as [Cap Continue].
   split;[exact (Nat.le_trans _ _ _ (lin3e560_request.route_steps _ _ _ _ _ _ _ _ _ _ _ Plan) Cap)|].
   intros A B c All Start. rewrite start_S in All.
   destruct (run_plan (proj1 All) Plan Start ltac:(unfold thirdDate;lia) Cap) as (mid & Run & Ready).
   pose proof (parent_service _ _ (start (S l)) Reg Fund _ _ _ _ _ _ All) as NextRow.
   destruct (Continue _ _ mid NextRow (ex_intro _ z (conj Over Ready)))
     as (T & dst & w & Suffix & Finish & End).
   exists T,dst,w. exact (conj Suffix (conj (evstep_progress_trans _ _ _ _ Run Finish) End)).
Qed.

Theorem from_root A a h z c v : let m:=callDate (start N) in
 directGuard s p q ->
 (roomAtO o n m -> canStep F (upperP k) (@due o k) m E A /\
   canPay (upperP k) (@due o k) m First (A true E) (freeAtO o n)) ->
 narrowSeed (P 0) v ->
 rowPlan F (upperP k) (@due o k) 0 11 a h z false (H 0)
    (@lin3h52_root.rowD o k 4 (singleton (P 0) v)) ->
 A a h 0 z c ->
 exists T dst w,rear Last T /\ c -[tm]->+ dst /\
   layersAt D R 0 N (callState o n) T 10 w dst /\ holdAt (P N) w.
Proof.
 intros m Guard Serve Seed Plan Start.
 pose proof (scheduled o n ltac:(lia)) as Root. replace (k-4) with N in Root by lia.
 destruct (Serve (proj2 Root)) as [Step Pay].
 destruct (descend M 0 v eq_refl Seed) as [Cap Run].
 destruct (run_plan Step Plan Start ltac:(unfold m,callDate;lia) Cap) as (mid & Move & Ready).
 assert (All:serves F (P 0) (f 0) (start N) E First Last
    (fun b e=>atCall o n (A b e)) (callState o n)).
 { refine (root_service o n _ Root _ _ _ _ _ Step Pay _).
   intros T Rear j t J. refine (direct_issue o n s p q _ T j t
     (lin3e614_run.earlier_roomO o n j m ltac:(lia) (proj2 Root)) Guard Rear _).
   exact (fun _ _ _ _ _ _ _=>I). }
 destruct (Run _ _ mid All Ready) as (T & dst & y & Suffix & Finish & End).
 exists T,dst,y. exact (conj Suffix (conj (evstep_progress_trans _ _ _ _ Move Finish) End)).
Qed.
End Rows.
End lin3e623_top.

Module lin3e736_bare.
Import Individual62 lin3e20_zone lin3e42_fast lin3e105_skel lin3e714_train lin3e41_tow lin3e565_pass lin3e570_row lin3e570_slots lin3e722_price lin3e724_tok
 lin3e715_saved.
Local Opaque rowPrice.
Lemma gap_reserve d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 ->
 (forall i,h<i<h+4 -> earlyPrice P (rowPrice d r i)) ->
 taggedGap (Pnx P) (keptAt d r h).
Proof.
 intros P R D Pay.
 pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
   (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as [B M].
 unfold keptAt,feeAt,returnGap. fold P.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;pose proof (proj1 (proj1 R));lia)).
 split;[unfold ranged;lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
End lin3e736_bare.

Module lin3f54_fee.
Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e227_upper lin3e525_tick lin3b1_jump lin3e714_train lin3e715_saved lin3e105_skel lin3e93_sweep lin3f27_link
 lin3f31_pair lin3e38_sz lin3e297_threshold lin3e288_reserve.
Local Opaque p4.
Lemma cost_band P : RegSz P -> (0<=KR P+tollL P<=64*p4 P /\ (KR P+tollL P) mod 4=0)%Z.
Proof.
 intro R. pose proof (costs_positive P R) as [A B].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U. pose proof (L_A P R) as L.
 unfold tollL. rewrite p4_eq. split;[lia|]. rewrite K,U.
 replace (24*Z.of_N (LpN P)-9*Z.of_nat P-4+(8*Z.of_N (LpN P)-3*Z.of_nat P-4))%Z
  with (4*(8*Z.of_N (LpN P)-3*Z.of_nat P-2))%Z by ring.
 rewrite Z.mul_comm. apply Z_mod_mult.
Qed.
Lemma next_scale P : (4096*p4 P<=p4 (Pnx P))%Z.
Proof.
 pose proof (p4_le (P+6) (Pnx P) ltac:(unfold Pnx;lia)) as H.
 rewrite !p4_eq in *. rewrite Nat2Z.inj_add,Z.pow_add_r in H by lia.
 change (4^Z.of_nat 6)%Z with 4096%Z in H. lia.
Qed.
Lemma hold_value P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 (Z.of_N (hold P G a)=Z.of_N G-4+4*a-(KR P+tollL P) /\
  Z.of_N G-4-64*p4 P<=Z.of_N (hold P G a)<=Z.of_N G)%Z.
Proof.
 intros R [[Lo Hi] _] A0 A1. destruct (cost_band P R) as [[C0 C1] _].
 pose proof (next_scale P) as S4.
 pose proof (KR_R P R) as K. pose proof (L_A P R) as L. pose proof (n_A P R) as N.
 pose proof (costs_positive P R) as [_ T0].
 unfold hold,gz. rewrite Z2N.id by lia. rewrite p4_eq in *. split;lia.
Qed.
Theorem hold_fee P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 lin3i42_link.feeRange P (hold P G a) /\ rN (hold P G a)=3.
Proof.
 intros R T A0 A1. destruct (hold_value P G a R T A0 A1) as [E [Lo Hi]].
 destruct T as [[G0 G1] Gr]. destruct (cost_band P R) as [_ Cm].
 pose proof (next_scale P) as S4. pose proof (proj1 R) as L976.
 pose proof (big_price P ltac:(lia)) as B.
 split.
 - unfold lin3i42_link.feeRange. lia.
 - apply Nat2Z.inj. unfold rN in *. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z.
   apply (f_equal Z.of_nat) in Gr. rewrite N_nat_Z,N2Z.inj_mod in Gr. change (Z.of_N 4) with 4%Z in Gr.
   rewrite E. change (Z.of_nat 3) with 3%Z in *.
   replace (Z.of_N G-4+4*a-(KR P+tollL P))%Z with (Z.of_N G+(-(KR P+tollL P))+(a-1)*4)%Z by ring.
   rewrite Z_mod_plus_full. rewrite Z.add_mod,Gr by lia.
   rewrite (Z.mod_opp_l_z _ 4) by (lia||exact Cm). reflexivity.
Qed.

(* A held price is enough for every one-fee slot, including the root. *)
Lemma held_slot P n G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 let v:=(n,sixGap P,Some (hold P G a),None) in
 lin3i42_link.botOKG P (FE,3) v /\ lin3i42_link.botG (FE,3) v=(FV,3).
Proof.
 intros R T A0 A1 v. destruct (hold_fee P G a R T A0 A1) as (Fee & Res).
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact Fee].
 - cbn [v lin3i42_link.botG fst snd]. rewrite Res. reflexivity.
Qed.
End lin3f54_fee.

Module lin3i43_root.
Import Znumtheory Zpow_facts lin3e9_unit lin3e41_tow.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Lemma pos_wide (d:ldat) (r:Z) u : 2<=u -> (valueAt d r u 0<=APz (dP d))%Z -> 0<wideMarker d r u.
Proof.
 intros U F. unfold lin3e659_bound.wideMarker.
 pose proof (lin3e653_find.boundary_spec (fun i=>(valueAt d r u i<=?APz (dP d))%Z) (u/2)) as H.
 cbv beta zeta in H. destruct H as (_ & E & _). revert E.
 generalize (lin3e653_find.boundary_at (fun i=>(valueAt d r u i<=?APz (dP d))%Z) (u/2)).
 intros b E. destruct b as [|b];[|clear;lia].
 exfalso. destruct E as [E|E].
 - assert (1<=u/2) by (apply Nat.div_le_lower_bound;clear - U;lia). clear - E H. lia.
 - apply Z.leb_gt in E. clear - E F. lia.
Qed.
End lin3i43_root.

Module lin3i12_rows.
Import lin3e565_seed lin3e736_bare lin3e41_tow lin3e42_fast lin3e715_saved lin3e38_lvl lin3e20_zone lin3e570_row lin3e729_caller lin3e722_price lin3e570_block
 lin3e566_core lin3e566_stream.
Local Opaque rowPrice returnFields.
Theorem none_bottom d r j :
 let P:=dP d in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z ->
 (forall i,1<=i<thirdDate j -> earlyPrice P (rowPrice d r i)) ->
 returnFields d r (thirdDate j)=(thirdDate j/2,rowGap d r j,None,None) /\ taggedGap (Pnx P) (rowGap d r j).
Proof.
 intros P R D Lm Pay. split;[exact (lin3i09_fee.fields_none d r j)|].
 rewrite <-(kept_gap d r j Lm).
 apply (lin3e736_bare.gap_reserve d r (localDate j) R D).
 intros i I. apply Pay. unfold localDate,thirdDate in *. lia.
Qed.
End lin3i12_rows.

Module lin3h78_wide.
Import Znumtheory Zpow_facts lin3d25_window lin3e9_unit lin3b1_jump lin3e227_upper lin3e38_lvl lin3e38_sz lin3h32_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma toll_form n : RegSz n -> 3*tollL n=32*4^Z.of_nat n-9*Z.of_nat n-20.
Proof.
 intro R. unfold tollL. pose proof (lin3e38_sz.UK_R n R) as U. pose proof (lin3e38_sz.L_A n R) as A.
 revert U A. generalize (lin3d25_window.UoN n) (lin3s6_kd.KdC n) (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
Lemma ap_form n : RegSz n -> AP n=8*4^Z.of_nat n-3*Z.of_nat n-12.
Proof.
 intro R. rewrite (lin3e127_toti.AP_R n R). pose proof (lin3e38_sz.L_A n R) as A.
 revert A. generalize (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
End lin3h78_wide.

Module lin3v10_slot.
Import Individual62 lin3e223_place lin3e257_measured lin3e525_tick lin3e720_land lin3e722_price lin3e724_origin lin3e551_gap lin3e668_law
 lin3e257_forget lin3e257_gate lin3e42_fast lin3e548_cut lin3e288_reserve lin3e504_hist lin3e549_second lin3e259_index.
Lemma slots_one k C : 4<=k -> 12<=C -> C mod 4=1 ->
 let u:=S (finalCall C) in let v:=launch u in let d:=lowD k 3 in let n:=markerAt 2 v in
 slots k C=(S n,sixGap (upperP k),
   Some (hold (upperP k) (Z.to_N (normalGap k u)) (outR d (lin3e504_hist.due k v) n)),None).
Proof.
 intros K L M u v d n. unfold slots,slotsO. rewrite (tail_phase C L),M. cbv zeta. fold u.
 replace (2*(2*u+2+2)) with v by (unfold v,launch;lia).
 replace (2*u+2+2) with n by (unfold n,v,launch;rewrite (proj1 (lin3e534_land.markers_four (S (S u))));lia).
 rewrite (lin3e595_mass.normal_refund k u K). reflexivity.
Qed.
Theorem root_slots_one k C :
 4<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.FV,3).
Proof.
 intros K F L M. rewrite (slots_one k C K L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+1=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 pose proof (regA_PL k 1 ltac:(lia)) as R.
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v))).
 { exact (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)). }
 pose proof (return_price k C u K F (proj2 V)) as Rt.
 pose proof (lin3i20_kinds.rich_tagged _ _ Rt) as T.
 destruct E as (X0 & X1 & _).
 exact (lin3f54_fee.held_slot (upperP k) _ _ _ (proj1 R) T X0 X1).
Qed.
End lin3v10_slot.
