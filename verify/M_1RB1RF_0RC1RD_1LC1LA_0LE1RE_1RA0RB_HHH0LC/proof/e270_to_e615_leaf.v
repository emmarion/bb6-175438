(* 69 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e112_to_e216_room e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e225_to_e226_exit e237_to_xx0_contact e270_land_to_land e27_to_e38_up e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e37_to_e127_toti
 e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow e494_to_h10_route e495_to_e498_short e508_to_e510_size e516_to_e581_gate e522_to_e596_marker
 e53_to_e231_rear e540_to_e559_prefix e558_to_e583_call e83_to_e105_model e89_to_e493_accept.
From L3 Require lin3e267_class lin3e270_merge lin3e582_flow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e562_history.
Import lin3e271_full lin3e288_reserve lin3e514_deficit lin3e554_guard.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque upperValue.
Definition lastAt k u := upperValue k u (u/2).
Definition askingFee k u := train_cost (upstairs k) (lastAt k (S u)) (lastAt k (S (S u))).
Definition askingGap k u G := save (upstairs k) G (lastAt k u) (lastAt k (S u)).
End lin3e562_history.

Module lin3e563_numeric.
Import lin3e230_cost lin3e257_div lin3e514_deficit lin3e562_history.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque thirdGap bill.
Definition childGap k u G := thirdGap (upstairs k) (askingGap k u G).
Definition childFlow k u G :=
 (childGap k u G-bill (upstairs k) (lastAt k (u+3)) (askingFee k u)/15)%Z.
End lin3e563_numeric.

Module lin3e565_pass.
Import lin3e257_div lin3e562_history lin3e514_deficit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque token.
Definition returnGap P x g := (Z.to_N (token P x g)-2)%N.
Definition nextGap k u := returnGap (upstairs k) (lastAt k (u+3)) (askingFee k u).
End lin3e565_pass.

Module lin3e565_seed.
Import lin3e35_kap lin3e20_zone lin3e563_numeric lin3e514_deficit lin3e565_pass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition thirdSize k := Pnx (upstairs k).
Definition thirdDate h := 9+4*h.
Definition thirdInput k h := childFlow k (thirdDate h) (nextGap k (5+4*h)).
End lin3e565_seed.

Module lin3e562_fields.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma odd_offsets u :
 u mod 2=1 ->
 S (u/2)=S u/2 /\ S (u/2)=S (S u)/2 /\ S (S (u/2))=S (S (S u))/2.
Proof.
 intro E.
 pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S u)) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S u)) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S (S u))) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S (S (S u))) 2 ltac:(lia)). lia.
Qed.
Lemma slot_offsets u :
 u mod 4=1 ->
 S (u/2)=S u/2 /\ S (u/2)=S (S u)/2 /\ S (S (u/2))=S (S (S u))/2.
Proof. intro E. apply odd_offsets. pose proof (Nat.div_mod u 4 ltac:(lia)). symmetry. apply (Nat.mod_unique _ _ (2*(u/4)));lia. Qed.
End lin3e562_fields.

Module lin3e566_stream.
Import lin3e41_tow lin3e27_geo lin3e39_link lin3e39_inst lin3e549_fee lin3e549_weight lin3e549_error lin3e549_field.
Local Open Scope Z_scope.
Definition rowCore d r h := cycleCore d r (4+4*h) (1+2*h).
Definition rowGap d r h := paidGap d (rowCore d r h).
Definition rowSend d r h := toRow d (rowCore d r (S h)) (rowGap d r h).
Definition rowReady d r h := cycleReady d (rowCore d r h) (rowGap d r h).
Lemma step_core d r h : 2<=dlam d ->
 rowCore d r (S h)=nextCore d (rowCore d r h).
Proof.
 intro L. unfold rowCore.
 replace (4+4*S h)%nat with (S (S (S (S (4+4*h))))) by lia.
 replace (1+2*S h)%nat with (S (S (1+2*h))) by lia.
 destruct (lin3e549_four.cycle_payments (dlam d) (dkap d) r L (4+4*h) (1+2*h) ltac:(lia))
   as (_ & _ & _ & _ & E). exact E.
Qed.
Theorem row_mass d r h :
 rowReady d r h -> upMass d (rowSend d r h)=projected d (rowCore d r h).
Proof.
 intro H. unfold rowSend. rewrite step_core by exact (proj1 (proj2 (proj1 H))).
 apply ordinary_mass;[exact H|]. apply restored_token. exact (proj2 (proj2 (proj2 (proj2 H)))).
Qed.
Theorem row_step d r h :
 rowReady d r h -> rowReady d r (S h) ->
 rowSend d r (S h)=sendNext d (rowSend d r h).
Proof.
 intros H B. pose proof (proj1 (proj2 (proj1 H))) as L.
 pose proof (lamNext_ge _ L) as M.
 apply (Z.mul_reg_l _ _ (lamNext (dlam d)-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ (kapLv (dlam d) (dkap d) (dP d)))).
 change (upMass d (rowSend d r (S h))=upMass d (sendNext d (rowSend d r h))).
 rewrite (row_mass _ _ _ B),step_core by exact L.
 unfold upMass,sendNext. rewrite vL_scG. fold (upMass d (rowSend d r h)).
 rewrite (row_mass _ _ _ H). unfold projected,nextCore. rewrite vL_T4G. ring.
Qed.
End lin3e566_stream.

Module lin3e566_core.
Import lin3e530_ledger lin3e41_tow lin3e39_inst lin3e550_gain lin3e41_fin lin3e437_six lin3e554_source lin3e562_history lin3e562_fields
 lin3e563_numeric lin3e565_pass lin3e565_seed lin3e549_fee lin3e549_field lin3e566_stream lin3e39_link lin3e549_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K lastAt.
Definition coreAt k h := rowCore (secondD k) (initialUpper k) h.
Definition localDate h := (5+4*h)%nat.
Local Transparent lastAt.
Definition lastTerm l c r u := passAt l c r u (u/2).
Lemma diagonal l c r h : 2<=l ->
 let x:=passAt l c r (4+4*h) (1+2*h) in let u:=localDate h in
 lastTerm l c r u=reG l c x /\ lastTerm l c r (S u)=rbG l c x /\
 lastTerm l c r (S (S u))=rcG l c x /\ lastTerm l c r (u+3)=rdG l c x.
Proof.
 intros L x u. set (q:=(4+4*h)%nat). set (j:=(1+2*h)%nat).
 destruct (cycle_payments l c r L q j
     ltac:(unfold q,j;lia)) as (A & B & C & X & _).
 assert (U:(u mod 4=1)%nat) by (symmetry;apply (Nat.mod_unique _ _ (1+h));unfold u,localDate;lia).
 destruct (slot_offsets u U) as (D & E & F).
 assert (T:(u/2=S j)%nat) by
   (symmetry;apply (Nat.div_unique _ _ _ 1);unfold u,localDate,j;lia).
 unfold lastTerm. replace (u+3)%nat with (S (S (S u))) by lia. rewrite <-D,<-E,<-F,T.
 exact (conj A (conj B (conj C X))).
Qed.
Theorem pay_cycle k h :
 let x:=coreAt k h in let u:=localDate h in let l:=lam3 in let c:=kap3K k in
 lastAt k u=reG l c x /\ lastAt k (S u)=rbG l c x /\
 lastAt k (S (S u))=rcG l c x /\ lastAt k (u+3)=rdG l c x.
Proof.
 unfold coreAt,rowCore,cycleCore. change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T. exact (diagonal lam3 (kap3K k) (initialUpper k) h (proj1 high_scale)).
Qed.
Lemma gap_cycle k h :
 nextGap k (localDate h)=rowGap (secondD k) (initialUpper k) h.
Proof.
 destruct (pay_cycle k h) as (_ & B & C & X).
 unfold nextGap,askingFee. rewrite B,C,X. unfold rowGap,paidGap,fromRow,trainAt.
 change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T. reflexivity.
Qed.
Lemma flow_cycle k h G :
 childFlow k (localDate h) G=toRow (secondD k) (coreAt k h) G.
Proof.
 destruct (pay_cycle k h) as (A & B & C & X).
 unfold childFlow,childGap,askingGap,askingFee. rewrite A,B,C,X. unfold toRow,trainAt.
 change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T. reflexivity.
Qed.
Lemma real_send k h : thirdInput k h=rowSend (secondD k) (initialUpper k) h.
Proof.
 unfold thirdInput. change (5+4*h)%nat with (localDate h).
 replace (thirdDate h) with (localDate (S h)) by (unfold thirdDate,localDate;lia).
 rewrite gap_cycle,flow_cycle. reflexivity.
Qed.
End lin3e566_core.

Module lin3e561_cash.
Import lin3e41_tow lin3e525_tick lin3e545_layout lin3e34_tr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid.
Lemma credited d r rs : budgeted d r rs -> 0<=lastPaid (dP d) r rs.
Proof.
 intros ((_ & _ & _ & L & _) & _ & _ & B). rewrite Forall_forall in B.
 assert (F:newL (dP d) r rs<>[]).
 { intro H. pose proof (more (dP d) r rs). rewrite H in H0. discriminate. }
 assert (I:In (last (newL (dP d) r rs) 0) (newL (dP d) r rs)).
 { pose proof (app_removelast_last 0 F) as Y.
   rewrite Y at 2. apply in_or_app. right. left. reflexivity. }
 exact (Z.le_trans _ _ _ L (proj1 (proj1 (B _ I)))).
Qed.
End lin3e561_cash.

Module lin3e562_exit.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate lin3e39_inst lin3e550_gain lin3e41_fin lin3e554_source lin3e555_age lin3e34_tr
 lin3e552_max lin3e514_deficit lin3e554_guard.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque outR lam3 kap3K.
Lemma upper_paid k u i j l :
 lastPaid (upstairs k) (ageBase k u) (upperList k u)=upperValue k u (u/2) /\
 outR (d3K k i j l) (ageBase k u) (length (upperList k u))=upperValue k u (u/2).
Proof.
 unfold ageBase,upperList,upperValue.
 split.
 - apply (last_ledger lam3 (kap3K k) (initialUpper k) (proj1 high_scale)).
   pose proof (Nat.Div0.mul_div_le u 2);lia.
 - rewrite (out_eq k (d3K k i j l) (initialUpper k) u _ (eq_sym lam3_T)
      (eq_sym (kap3K_T k))).
   unfold ledger. rewrite map_length,seq_length. reflexivity.
Qed.
Definition paidLedger d r z :=
 z<>[] /\ forall rs G a b t,
 z=lvOf (dP d) (rs,G,a,b)::t ->
 lastPaid (dP d) r rs=outR d r (length rs).
End lin3e562_exit.

Module lin3e569_scan.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e503_direct lin3e15_ucls lin3e34_tr lin3e537_cross lin3e552_max lin3e525_pass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid.
Definition fundedScan d r rs :=
 budgeted d r rs /\ merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs).
Lemma individual_land d v :
 loneAdmission d v -> (dlo d<=v<=dM d)%Z /\ lin3e15_ucls.LandG (dcl d) (dP d) (Z.to_N v).
Proof.
 intros [[_ [_ [_ B]]] _]. change (newL (dP d) v []) with [v] in B.
 exact (Forall_inv B).
Qed.
Local Transparent lastPaid.
Theorem scan_ledger d l c r h m :
 (2<=l)%Z -> m<=h ->
 (forall j,j<m -> (dlo d<=passAt l c r (h-1) j<=dM d)%Z) ->
 (forall j,j<=m -> loneAdmission d (passAt l c r h j)) ->
 fundedScan d (inputAt l c r h) (ledger l c r h m).
Proof.
 intros L M B F. destruct (F m (le_n _)) as [[D [H _]] A].
 split.
 - split;[exact D|]. split;[exact H|].
   unfold tested. rewrite rewrite_ledger by assumption.
   unfold ledger,tagged. rewrite !Forall_map,!Forall_forall.
   replace (S h-1) with h by lia. split;intros j J;apply in_seq in J.
   + apply B;lia.
   + apply individual_land. apply F;lia.
 - unfold lastPaid. rewrite last_ledger by assumption. exact A.
Qed.
Theorem scan_final d l c r h m :
 (2<=l)%Z -> m<=h ->
 budgeted d (inputAt l c r h) (ledger l c r h m) ->
 (passAt l c r h m<=dM d)%Z.
Proof.
 intros L M B. pose proof (last_bounded _ _ _ B) as A.
 rewrite last_ledger in A by assumption. exact A.
Qed.
End lin3e569_scan.

Module lin3e570_row.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate lin3e562_exit lin3e558_quiet lin3e552_scan lin3e552_keep lin3e552_start lin3e551_read
 lin3e569_scan lin3e569_track.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid outR.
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

Module lin3e557_fields.
Import lin3e41_tow lin3e271_full lin3e288_reserve lin3e525_tick lin3e257_gate lin3e257_budget lin3e257_forget lin3e257_measured lin3e505_pay
 lin3e534_land lin3e223_place lin3e549_second lin3e505_step lin3e551_gap lin3e504_hist lin3e556_head lin3e507_seq.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay outR.
Definition rootAge u := 2*S (S u).
Lemma three_updates ka q v : 4<=ka ->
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
Lemma request_fields ka u : 4<=ka ->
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

Module lin3e540_start.
Import lin3e525_depth lin3e529_join lin3e540_touch lin3e540_visit lin3e540_blocks lin3e540_entry lin3e526_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma before_visit ka Q q a p z w b e u :
 bills ka Q q z w -> visit ka (Q+q) a p w b e u ->
 schedule ka Q (S q) a p z b e u.
Proof.
 revert Q z. induction q as [|q IH];intros Q z.
 - intros -> V. rewrite Nat.add_0_r in V.
   exists b,e,u. split;[exact V|repeat split].
 - intros (s & A & B) V. exists a,p,s. split;[exact (onward _ _ _ _ _ _ A)|].
   apply IH;[exact B|]. rewrite Nat.add_succ_r in V. exact V.
Qed.
Definition firstReturn ka j :=
 newRows [descriptor ka] [requestRow ka j] (atDate ka 3) (firstHeight ka).
End lin3e540_start.

Module lin3e558_chain.
Import lin3e540_entry lin3e227_start lin3e540_start lin3e476_step lin3e558_action.
Export lin3e540_blocks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition openingFour ka j :=
 schedule ka 0 4 true (firstHeight ka) (zStart ka j)
   false (jump_at ka) (firstReturn ka j).
End lin3e558_chain.

Module lin3e562_move.
Import lin3e41_tow lin3e525_tick lin3e545_layout lin3e41_cyc lin3e551_read lin3e257_forget lin3e562_exit lin3e257_budget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
Lemma active_rise P r z w : Rise P r z w -> z<>[] ->
 phaseR (visible z)<>3 -> phaseR (visible w)<>0.
Proof.
 intros V. destruct V as [P r B C D|d r rs G b t A B|d r rs g t A B F|d r rs g gf t v A B F J T];
  intros H0' U;try contradiction;try discriminate.
 destruct b;discriminate.
Qed.
End lin3e564_forward.

Module lin3e570_quiet.
Import lin3e41_tow lin3e525_tick lin3e257_forget lin3e257_budget lin3e562_move lin3e558_action lin3e558_quiet lin3e558_chain lin3e552_scan
 lin3e551_read lin3e569_track lin3e564_forward lin3e570_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
Local Opaque train_cost save.
Definition feeAt d r h := train_cost (dP d) (rowPrice d r (S h)) (rowPrice d r (S (S h))).
Definition savedAt d r h G := save (dP d) G (rowPrice d r h) (rowPrice d r (S h)).
Definition sentAt d r h G :=
 further (dP d) (rowPrice d r (h+3)) (feeAt d r h) (savedAt d r h G).
Definition keptAt d r h := returnGap (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Lemma odd_slots d r h G :
 h mod 2=1 ->
 slot3 d r h G=((h+3)/2,sixGap (dP d),Some (feeAt d r h),Some (savedAt d r h G)).
Proof.
 intro H. destruct (odd_offsets h H) as (A & B & C).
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

Module lin3e570_block.
Import lin3e41_tow lin3e549_fee lin3e39_link lin3e552_max lin3e566_core lin3e566_stream lin3e570_row lin3e570_slots lin3e561_cash.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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

Module lin3e570_lift.
Import lin3e551_read lin3e570_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition emptySlots d r h G z t :=
 present d r h z /\ visible z=(h/2,G,None,None) /\ tl z=t.
End lin3e570_lift.

Module lin3e570_chain.
Import lin3e565_seed lin3e566_stream lin3e570_lift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition overRow d r h z t :=
 emptySlots d r (thirdDate h) (rowGap d r h) z t.
End lin3e570_chain.

Module lin3e566_weight.
Import lin3e523_paid lin3e524_update lin3e530_ledger lin3e41_tow lin3e27_geo lin3e39_inst lin3e302_pure lin3e549_weight lin3e549_error lin3e549_field
 lin3e566_stream.
Local Open Scope Z_scope.
Definition childWeight P l V := factor P l*(muL l*(l^3*V)).
Definition childStart P l k r :=
 (childWeight P l (vL l k r)-kapLv l k P)/(lamNext l-1).
Definition childTerm P l k r h :=
 inputAt (lamNext l) (kapLv l k P) (childStart P l k r) h.
Lemma start_mass d r : rowReady d r 0 ->
 upMass d (rowSend d r 0)=childWeight (dP d) (dlam d) (vL (dlam d) (dkap d) r).
Proof.
 intro H. rewrite (row_mass _ _ _ H).
 pose proof (proj1 (proj2 (proj1 H))) as L.
 unfold childWeight,projected,rowCore,cycleCore,passAt,inputAt.
 rewrite exit_mass,scaled_mass by lia.
 change (Z.of_nat (1+2*0)) with 1.
 change (Z.of_nat (4+4*0-(1+2*0))) with 3. ring.
Qed.
Lemma start_payment d r : rowReady d r 0 ->
 rowSend d r 0=childStart (dP d) (dlam d) (dkap d) r.
Proof.
 intro H. pose proof (lamNext_ge _ (proj1 (proj2 (proj1 H)))) as M.
 unfold childStart. rewrite <-(start_mass _ _ H).
 unfold upMass,vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
Theorem stream_law d r h :
 (forall i,(i<=h)%nat -> rowReady d r i) ->
 rowSend d r h=childTerm (dP d) (dlam d) (dkap d) r h.
Proof.
 induction h as [|h IH];intro H.
 - exact (start_payment d r (H 0%nat (le_n _))).
 - rewrite row_step by (apply H;lia). rewrite IH by (intros;apply H;lia).
   reflexivity.
Qed.
Theorem stream_mass d r h :
 (forall i,(i<=h)%nat -> rowReady d r i) ->
 upMass d (rowSend d r h)=lamNext (dlam d)^Z.of_nat h*
  childWeight (dP d) (dlam d) (vL (dlam d) (dkap d) r).
Proof.
 intro H. rewrite (stream_law d r h H).
 unfold childTerm,inputAt,upMass. rewrite scaled_mass.
 rewrite <-(start_payment d r (H 0%nat ltac:(lia))).
 rewrite <-(start_mass _ _ (H 0%nat ltac:(lia))). reflexivity.
Qed.
End lin3e566_weight.

Module lin3e570_ready.
Import lin3e41_tow lin3e566_weight.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition childClock d r h := childTerm (dP d) (dlam d) (dkap d) r h.
End lin3e570_ready.

Module lin3e534_rise.
Import lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4.
Lemma paid_large p z x : p+2<=z -> (p4 (S z)<=x)%Z ->
 (64*p4 p<=Z.of_nat (Z.to_nat x))%Z.
Proof.
 intros B M. pose proof (compare_p4 (p+3) (S z) ltac:(lia)) as H.
 replace (p+3) with (S (S (S p))) in H by lia. rewrite !fourS in H. rewrite fourS in M.
 pose proof (four_pos p). rewrite Z2Nat.id by lia. lia.
Qed.
End lin3e534_rise.

Module lin3e560_gap.
Import lin3e229_hit lin3e230_cost lin3e288_reserve lin3e42_fast lin3e525_tick lin3e213_train lin3e299_loose lin3e20_zone lin3e274_return
 lin3e521_scale lin3e508_dist lin3e536_flow lin3e534_rise lin3e297_threshold lin3e297_interval lin3e297_saved lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque thirdGap.
Definition strongPrice z y := p4 (S z)<=Z.of_nat y<=80*p4 z.
Lemma narrow_return P z y a b x g :
 let C:=Pnx P in let gf:=save P (N.of_nat (y-2)) a b in
 RegA P -> spacing C z -> (S C+2<=z)%nat -> strongPrice z y ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 p4 (S C)<=2*thirdGap P gf /\ narrowSeed C (further P x g gf).
Proof.
 intros C gf R [_ [S0 _]] L [Y B] A U D T H V.
 pose proof (paid_large (S C) z (Z.of_nat y) L Y) as W. rewrite Nat2Z.id in W.
 pose proof (lin3e297_saved.saved_bounds P (N.of_nat (y-2)) a b R A D T) as M.
 fold gf in M. rewrite p4plus in M.
 pose proof (lin3e274_return.next_scale P) as E. fold C in E.
 pose proof (bill_interval _ _ _ R H V) as F. fold C in F.
 pose proof (toll_room C (proj2 (proj2 R))) as J.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as K.
 pose proof (quad_le _ _ S0) as O. rewrite p4plus in O. change (p4 5) with 1024 in O.
 pose proof (quad_le P z ltac:(unfold C,Pnx in L;lia)) as I.
 rewrite <-p4_eq in U. pose proof (four_pos (S C)). pose proof (four_pos z).
 unfold further,narrowSeed. lia.
Qed.
End lin3e560_gap.

Module lin3e560_touch.
Import lin3e41_tow lin3e42_fast lin3e525_tick lin3e540_cross lin3e299_loose lin3e520_gaps lin3e521_scale lin3e539_limit lin3e558_action lin3e536_flow
 lin3e536_block lin3e537_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paidContact C p x v := lin3e520_gaps.fresh (Z.to_nat (reward C p x v)).
Theorem narrow_contact d p x v :
 let C:=dP d in RegA C -> spacing C p -> loneAdmission d x -> narrowSeed C v ->
 (forall w,~Rise C x [loose C v] w) /\
 actionAt C x false p [loose C v] true (dbHeight C p) (paidContact C p x v).
Proof.
 intros C R S0 A N. split.
 - intros w. exact (no_upper_merge C v x w R N).
 - pose proof (proj1 (merge_debt C v x R N (proj1 (proj2 (lone_range d x A))))) as L.
   exact (turnContact C x [] [] C x v p (lin3e540_cross.touch d x v R A L) S0).
Qed.
End lin3e560_touch.

Module lin3e560_bank.
Import lin3e41_tow lin3e42_fast lin3e525_tick lin3e213_train lin3e288_class lin3e299_loose lin3e520_gaps lin3e34_tr lin3e558_quiet lin3e521_scale
 lin3e539_limit lin3e227_room lin3e558_action lin3e536_flow lin3e536_block lin3e214_end lin3e537_cross lin3e560_gap lin3e560_touch lin3e216_room
 lin3e560_reward lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fresh_stock P M y e :
 RegA P -> (4*M<=4^Z.of_nat P)%Z -> 2*P+7<=e ->
 (p4 (S e)<=Z.of_nat y)%Z ->
 stocked P M (lin3e520_gaps.fresh y).
Proof.
 intros R A E Y.
 change (B0of P M<=Z.of_N (N.of_nat (y-2)))%Z.
 apply large_B0;[exact R|exact A|].
 pose proof (compare_p4 (P+P+7) (S e) ltac:(lia)) as D.
 rewrite !p4plus in D. change (p4 7) with 16384%Z in D.
 pose proof (four_pos P). nia.
Qed.
Theorem contact_stock d p x v :
 let C:=dP d in let e:=dbHeight C p in
 RegA C -> spacing C p -> loneAdmission d x -> narrowSeed C v ->
 (forall w,~Rise C x [loose C v] w) /\
 actionAt C x false p [loose C v] true e (paidContact C p x v) /\
 stocked C (dM d) (paidContact C p x v) /\
 strongPrice e (Z.to_nat (reward C p x v)).
Proof.
 intros C e R S0 A N.
 destruct (narrow_contact d p x v R S0 A N) as [F B].
 pose proof (proj1 (merge_debt C v x R N (proj1 (proj2 (lone_range d x A))))) as L.
 destruct (contact_price d p x v R S0 A L) as [Low Hi]. fold C e in Low,Hi.
 assert (Y:strongPrice e (Z.to_nat (reward C p x v))).
 { unfold strongPrice. pose proof (four_pos e). pose proof (four_pos (S e)).
   rewrite Z2Nat.id by lia. lia. }
 split;[exact F|]. split;[exact B|]. split;[|exact Y].
 exact (fresh_stock C (dM d) _ e R (max_width d (proj1 (proj1 A)))
   (proj1 (proj1 (db_scale _ _ S0))) (proj1 Y)).
Qed.
End lin3e560_bank.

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

Module lin3e614_seed.
Import Individual62 lin3e42_fast lin3e227_upper lin3e525_tick lin3e41_tow lin3e261_birth lin3e34_tr lin3e41_cyc lin3e537_cross lin3e572_start
 lin3e582_flow.
Local Open Scope nat_scope.
Definition merged P x u :=
 [lvOf P (mgS P x [] (Z.to_N (u-tollL P)))].
Lemma paid_child d u :
 seedRoom d u -> readyGap d (seedRow d u).
Proof.
 intros [_ H]. split;[reflexivity|].
 change ((4100<=Z.to_N (u-tollL (dP d)))%N /\
   (MRof (dP d) (dM d)+4<=Z.of_N (Z.to_N (u-tollL (dP d))))%Z).
 lia.
Qed.
Lemma birth d u a p :
 RegA (dP d) -> seedRoom d u ->
 routeAt (dP d) u a p [] a p (singleton (dP d) u).
Proof.
 intros R [L H]. apply ascendAt. refine (rise_sound _ _ _ _ _). apply RiseTop;[pose proof (proj1 (proj1 R));lia|lia|lia].
Qed.
Theorem paid_merge d u x a p :
 seedRoom d u -> loneAdmission d x ->
 routeAt (dP d) x a p (singleton (dP d) u) a p (merged (dP d) x u).
Proof.
 intros U (B & X). apply ascendAt. refine (rise_sound _ _ _ _ _).
 exact (RiseMerge d x [] (Z.to_N (u-tollL (dP d))) [] B (paid_child d u U) X).
Qed.
End lin3e614_seed.

Module lin3e619_place.
Import lin3e41_tow lin3e525_tick lin3e537_cross lin3e261_birth lin3e614_seed lin3e34_tr lin3e41_cyc lin3e227_upper lin3e525_raw lin3e271_full
 lin3e619_balance.
Local Open Scope nat_scope.
Local Opaque tollL.
Definition readyPair P x y u :=
 [lvOf P ([y],sixGap P,Some (train_cost P x y),Some (savedWord P x u))].
Lemma stock_merge d x u :
 seedRoom d u -> loneAdmission d x ->
 readyGap d ([],ownS (dP d) x [],None,Some (savedWord (dP d) x u)).
Proof.
 intros Seed ((D & U & L) & M).
 exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z x []
    (Z.to_N (u-tollL (dP d))) [] (paid_child d u Seed) L M)).
Qed.
Theorem arm_pair d x y u :
 seedRoom d u -> loneAdmission d x -> budgeted d y [] ->
 Rise (dP d) y (merged (dP d) x u) (readyPair (dP d) x y u) /\
 (4100<=train_cost (dP d) x y)%N.
Proof.
 intros Seed A B. pose proof (stock_merge _ _ _ Seed A) as H.
 split.
 - exact (RisePlace d y [] (ownS (dP d) x []) (Some (savedWord (dP d) x u)) [] B H).
 - destruct B as (D & U & L).
   exact (proj2 (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z y [] (ownS (dP d) x [])
    (Some (savedWord (dP d) x u)) [] H L))).
Qed.
End lin3e619_place.

Module lin3e548_cut.
Import lin3e546_gate lin3e546_cut lin3e83_law lin3e547_product lin3e547_unit lin3e547_bounds lin3e35_kap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition firstOver k C := (forall q, q<C -> rootLimit k q) /\ ~rootLimit k C.
Theorem first_over k : 4<=k -> exists! C, firstOver k C.
Proof.
 intro K. assert (F:~rootLimit k (S (P0K k))).
 { apply late_date;[exact K|lia|unfold slow,pK;lia]. }
 assert (B:forall h, ~rootLimit k h -> exists C, firstOver k C).
 { intro h. induction h as [|h IH];intro X.
   - exists 0. split;[intros;lia|exact X].
   - destruct (Z_le_dec (increase h*startMass k) (limitMass k)) as [T|T].
     + exists (S h). split;[|exact X]. intros q Q.
       exact (prior_limit k q h K ltac:(lia) (proj2 (full_limit k h) T)).
     + apply IH. intro Y. exact (T (proj1 (full_limit k h) Y)). }
 destruct (B _ F) as (C & T). exists C. split;[exact T|].
 intros q [A U]. destruct T as [V W].
 destruct (Nat.lt_trichotomy C q) as [L|[E|G]];[exfalso;exact (W (A _ L))|exact E|exfalso;exact (U (V _ G))].
Qed.
Theorem at_cut k C q : 4<=k -> firstOver k C -> (rootLimit k q <-> q<C).
Proof.
 intros K [A F]. split;[|exact (A q)].
 intro T. destruct (lt_dec q C);[assumption|].
 exfalso. exact (F (prior_limit k C q K ltac:(lia) T)).
Qed.
End lin3e548_cut.

Module lin3e550_rate.
Import lin3e27_geo lin3e39_inst lin3e302_pure lin3e534_land lin3e223_place lin3e549_bounds lin3e547_product lin3e549_second lin3e549_normal
 lin3e547_unit lin3e311_factor lin3e309_factors.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition initialRise := muL lam2^6*lam2^5.
Lemma at_call u :
 increase (callDate u)=initialRise*lam3^Z.of_nat u.
Proof.
 unfold increase,callDate. cbv zeta.
 rewrite (proj2 (proj2 (proj2 (markers_four (S (S u)))))).
 replace (4*S (S u)+3-(2*S (S u)+2))%nat with (5+2*u)%nat by lia.
 replace (2*S (S u)+2)%nat with (6+2*u)%nat by lia.
 change lam3 with ((lam2*muL lam2)^2).
 rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. change (Z.of_nat 5) with 5. change (Z.of_nat 6) with 6.
 unfold initialRise. ring.
Qed.
Lemma rate_numbers :
 2^125*initialRise<=2^20*lam2^3*lam3^2*(muL lam2*lam2^2).
Proof. vm_compute. discriminate. Qed.
Local Opaque factor lam3 initialRise startMass.
Lemma rate_floor ka : (4<=ka)%nat ->
 2^125*root_power ka^3*initialRise*startMass ka<=basePrice ka.
Proof.
 intro K. destruct (initial_ratio ka K) as (P & _ & T & _).
 pose proof (factor_floor (upperP ka) lam2 ltac:(unfold lam2;lia)) as A.
 change (2^20*root_power ka^3*lam2^3*lam3^2<=factor (upperP ka) lam2) in A.
 unfold basePrice.
 replace (2^125*root_power ka^3*initialRise*startMass ka)
   with (2^125*initialRise*(root_power ka^3*startMass ka)) by ring.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;
    [apply Z.pow_nonneg|];lia|exact rate_numbers]|].
 replace (2^20*lam2^3*lam3^2*(muL lam2*lam2^2)*(root_power ka^3*startMass ka))
  with (2^20*root_power ka^3*lam2^3*lam3^2*(muL lam2*(lam2^2*startMass ka))) by ring.
 apply Z.mul_le_mono_nonneg_r;[unfold muL,lam2;lia|exact A].
Qed.
Theorem price_floor_at ka u :
 (4<=ka)%nat ->
 2^125*root_power ka^3*(increase (callDate u)*startMass ka)<=regularPrice ka u.
Proof.
 intro K. rewrite at_call. unfold regularPrice.
 replace (2^125*root_power ka^3*(initialRise*lam3^Z.of_nat u*startMass ka))
 with (lam3^Z.of_nat u*(2^125*root_power ka^3*initialRise*startMass ka)) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof (lamNext_ge lam2 ltac:(unfold lam2;lia));change (2<=lam3) in H;lia|exact (rate_floor _ K)].
Qed.
End lin3e550_rate.

Module lin3e550_compare.
Import lin3e39_inst lin3e546_gate lin3e549_bounds lin3e547_product lin3e549_normal lin3e547_bounds lin3e547_unit lin3e550_scale lin3e550_rate
 lin3e550_gain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma compare_scales X A D N V :
 0<X -> 0<A -> 0<=N -> 0<V -> 2^9*V<=N ->
 2^125*X^3*A<=D -> N*D<2^165*X^4 ->
 V*A<=2^31*X.
Proof.
 intros P U E J L B H.
 assert (M:2^9*V*(2^125*X^3*A)<2^165*X^4).
 { eapply Z.le_lt_trans;[|exact H]. apply Z.mul_le_mono_nonneg;
    [lia|exact L|apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]|exact B]. }
 apply (proj2 (Z.mul_le_mono_pos_l _ _ _ (Z.mul_pos_pos (2^134) (X^3)
    ltac:(lia) (Z.pow_pos_nonneg X 3 P ltac:(lia))))).
 replace (2^134*X^3*(V*A)) with (2^9*V*(2^125*X^3*A)) by ring.
 replace (2^134*X^3*(2^31*X)) with (2^165*X^4) by ring. lia.
Qed.
Local Opaque lam3.
Lemma lead_bound u t : 9+148*Z.of_nat t<=extraBits u ->
 2^9*lam3^Z.of_nat t<=2^extraBits u.
Proof.
 intro H. eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[lia|apply (Z.pow_le_mono_l lam3 (2^148));pose proof high_scale;lia].
 - rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Local Opaque regularPrice increase.
Theorem root_lead ka u t :
 (4<=ka)%nat -> accepts ka u -> 9+148*Z.of_nat t<=extraBits u ->
 rootLimit ka (callDate (u+t)).
Proof.
 intros K H N. apply full_limit.
 assert (V:0<lam3) by (pose proof high_scale;lia).
 assert (P:0<increase (callDate u)).
 { pose proof (lower_speed (callDate u)) as B.
   pose proof (Z.pow_pos_nonneg 2 (slow (callDate u)) ltac:(lia) ltac:(unfold slow;lia)). lia. }
 assert (E:increase (callDate (u+t))=lam3^Z.of_nat t*increase (callDate u)).
 { rewrite !at_call,Nat2Z.inj_add,Z.pow_add_r by lia. ring. }
 rewrite E,<-Z.mul_assoc.
 eapply Z.le_trans;[|exact (proj1 (ceiling_bounds ka K))].
 destruct (initial_ratio ka K) as (X & _ & S0 & _).
 exact (compare_scales _ _ (regularPrice ka u) (2^extraBits u) (lam3^Z.of_nat t) X (Z.mul_pos_pos _ _ P S0)
    (Z.pow_nonneg 2 (extraBits u) ltac:(lia)) (Z.pow_pos_nonneg lam3 (Z.of_nat t) V ltac:(lia))
    (lead_bound u t N) (price_floor_at ka u K)
    (Z.lt_le_trans _ _ _ (extra_cost ka u K H) (second_ceiling ka K))).
Qed.
End lin3e550_compare.

Module lin3e550_first.
Import lin3e549_gate lin3e546_gate lin3e549_bounds lin3e549_normal lin3e92_crossz lin3e83_law lin3e549_curve lin3e550_scale lin3e550_gain
 lin3e550_compare lin3e548_cut lin3e550_early.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition firstPrice ka x := forall u, accepts ka u <-> u<x.
Definition beyond x := x+(x-200)/180.
Lemma forward_price ka u :
 6<=ka -> accepts ka u -> rootLimit ka (callDate (beyond (S u))).
Proof.
 intros K A. destruct (lt_dec u 199) as [U|U].
 - apply safe_small;[exact K|]. unfold callDate,beyond.
   rewrite Nat.div_small by lia. lia.
 - replace (beyond (S u)) with (u+S ((S u-200)/180)) by (unfold beyond;lia).
   apply (root_lead ka u _ (lin3r_rules.le_4_6 _ K) A).
   unfold extraBits. rewrite Nat.Div0.div_div.
   pose proof (Nat.Div0.mul_div_le (S u-200) 180).
   pose proof (Nat.div_mod u (2*3) ltac:(lia)).
   pose proof (Nat.mod_upper_bound u (2*3) ltac:(lia)). lia.
Qed.
Lemma price_dec ka u : {accepts ka u}+{~accepts ka u}.
Proof. unfold accepts,priceTest. apply Z_lt_dec. Defined.
Theorem first_price ka : 6<=ka -> exists! x, firstPrice ka x.
Proof.
 intro K. destruct (first_over ka (lin3r_rules.le_4_6 _ K)) as (C & E & _).
 assert (F:~accepts ka C).
 { intro H. pose proof (proj1 (at_cut ka C _ (lin3r_rules.le_4_6 _ K) E) (forward_price _ _ K H)).
   unfold callDate,beyond in *. lia. }
 assert (D:forall h, ~accepts ka h -> exists x, firstPrice ka x).
 { intro h. induction h as [|h IH];intro N.
   - exists 0. intro u. split;[intro H;exact (False_rect _ (N (earlier_accepts ka 0 u (lin3r_rules.le_4_6 _ K) ltac:(lia) H)))|lia].
   - destruct (price_dec ka h) as [A|A];[|exact (IH A)].
     exists (S h). intro u. split.
     + intro H. destruct (lt_dec u (S h));[assumption|].
       exact (False_rect _ (N (earlier_accepts ka (S h) u (lin3r_rules.le_4_6 _ K) ltac:(lia) H))).
     + intro U. exact (earlier_accepts ka u h (lin3r_rules.le_4_6 _ K) ltac:(lia) A). }
 destruct (D C F) as (x & X). exists x. split;[exact X|].
 intros y Y. apply Nat.le_antisymm;apply Nat.nlt_ge;intro B.
 - exact (Nat.lt_irrefl y (proj1 (Y y) (proj2 (X y) B))).
 - exact (Nat.lt_irrefl x (proj1 (X x) (proj2 (Y x) B))).
Qed.
Theorem second_before_root ka x :
 6<=ka -> firstPrice ka x ->
 (pK ka<149*Z.of_nat x+2*Z.of_nat ka+636)%Z /\
 200<x /\ rootLimit ka (callDate (beyond x)).
Proof.
 intros K J.
 assert (H:(pK ka<149*Z.of_nat x+2*Z.of_nat ka+636)%Z).
 { apply Z.lt_nge. intro D. exact (Nat.lt_irrefl x (proj1 (J x) (safe_second ka x (lin3r_rules.le_4_6 _ K) ltac:(lia)))). }
 split;[exact H|].
 assert (B:200<x).
 { apply (proj1 (J 200)). apply safe_second;[exact (lin3r_rules.le_4_6 _ K)|].
   pose proof (uK_l ka ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (A:(93100+6*Z.of_nat ka<=23*4^Z.of_nat ka)%Z).
   { clear Y H J. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia. }
 split;[exact B|]. destruct x as [|u];[lia|].
 exact (forward_price ka u K (proj2 (J u) ltac:(lia))).
Qed.
End lin3e550_first.

Module lin3e565_tail.
Import lin3e565_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition thirdLength x := (x-9)/4.
Lemma third_tail x : 9<=x -> thirdDate (thirdLength x)<=x<=thirdDate (thirdLength x)+3.
Proof.
 intro H. unfold thirdDate,thirdLength. pose proof (Nat.div_mod (x-9) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia.
Qed.
End lin3e565_tail.

Module lin3e566_law.
Import lin3e41_tow lin3e27_geo lin3e39_inst lin3e550_gain lin3e41_fin lin3e437_six lin3e514_deficit lin3e566_weight lin3e549_second lin3e40_w4.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Definition thirdBase k := childWeight (upstairs k) lam3 (basePrice k).
Definition thirdPrice k h := lamT 2^Z.of_nat h*thirdBase k.
Definition thirdValue k h := (thirdPrice k h-kapT k 2)/(lamT 2-1).
Lemma third_growth : 2<=lamT 2.
Proof. exact (lamNext_ge _ (proj1 high_scale)). Qed.
Lemma next_scale3 k : lamNext (dlam (secondD k))=lamT 2.
Proof. reflexivity. Qed.
Lemma next_offset3 k : kapLv (dlam (secondD k)) (dkap (secondD k)) (dP (secondD k))=kapT k 2.
Proof. cbn [secondD d3K dlam dkap dP]. exact (eq_sym (kapT_S k 1)). Qed.
Lemma scale3_here k : dlam (secondD k)=lam3.
Proof. exact (eq_sym lam3_T). Qed.
Lemma offset3_here k : dkap (secondD k)=kap3K k.
Proof. exact (eq_sym (kap3K_T k)). Qed.
End lin3e566_law.

Module lin3e583_pass.
Import lin3e558_chain lin3e582_flow.
Local Open Scope nat_scope.
Fixpoint routeActions P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, routeAt P (f u) a p z h i v /\
      routeActions P f (S u) l h i v b e w
 end.
Lemma route_join P f u q n a p z d g v b e w :
 routeActions P f u q a p z d g v -> routeActions P f (u+q) n d g v b e w ->
 routeActions P f u (q+n) a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z T Y.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r in Y. exact Y.
 - destruct T as (c & i & t & V & R).
   exists c,i,t. split;[exact V|]. apply (IH (S u) c i t R).
   replace (S u+q) with (u+S q) by lia. exact Y.
Qed.
Lemma route_include P f u q a p z b e w :
 rowActions P f u q a p z b e w -> routeActions P f u q a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z A;[exact A|].
 destruct A as (c & i & t & V & R).
 exists c,i,t. exact (conj (include_action _ _ _ _ _ _ _ _ V) (IH _ _ _ _ R)).
Qed.
End lin3e583_pass.

Module lin3e583_lift.
Import lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e551_read lin3e552_scan lin3e558_chain lin3e561_cash lin3e274_return lin3e582_tick
 lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e558_quiet lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e582_route lin3e582_flow
 lin3e583_pass.
Local Open Scope nat_scope.
Definition routeGate d r h G :=
 (forall u,h<=u<h+4 -> rowFund d r u) /\
 route (dP d) (rowPrice d r (h+3)) (feeAt d r h) /\
 (0<=thirdGap (dP d) (savedAt d r h G))%Z.
(* Four rows from an odd date h: three quiet rows, then the row that pays the fee and carries. What the lower level does is left to the caller. *)
Theorem four_rows d r h G z a p t :
 h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 let f:=rowIn d r (h+3) in let rs:=rowList d r (h+3) in let g:=feeAt d r h in let gf:=savedAt d r h G in
 rowActions (dP d) (rowIn d r) h 3 a p z a p (lvOf (dP d) (rs,sixGap (dP d),Some g,Some gf)::t) /\
 scanned d f rs /\ lastPaid (dP d) f rs=rowPrice d r (h+3) /\ (4100<=g)%N /\
 (RegA (dP d) -> reserved d (lastPaid (dP d) f rs) g gf /\
   forall v,emptySlots d r (h+4) (keptAt d r h) (lvOf (dP d) (afterCarry (dP d) f rs g)::v) v).
Proof.
 intros H (F & L & B) (A & E & T) f rs g gf.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (odd_slots d r h G H) in D. pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0. rewrite Z0 in W,J.
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q. pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (proj1 (price_position d r (h+3) M)) as P.
 split;[exact W|]. split;[exact Q|]. split;[exact P|]. split;[pose proof (proj2 J) as O;apply read_stock in O;exact (proj2 O)|]. intro R.
 assert (Dd:reserved d (lastPaid (dP d) f rs) g gf).
 { rewrite <-P in L. exact (conj L (conj B (return_reserve _ (dM d) _ g R (max_width d (proj1 (proj1 Q))) (credited _ _ _ (proj1 Q)) (proj1 (proj2 L))))). }
 split;[exact Dd|]. intro v. replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J ltac:(eapply keeping;[reflexivity|exact (proj1 Q)]) (route_stock d _ _ _ _ v Dd)) as I0.
 split;[exact I0|]. split;[|reflexivity]. apply (row_clock _ _ _ _ _ I0). eexists. unfold afterCarry,keptAt. rewrite visible_row,<-P. reflexivity.
Qed.
Theorem route_four_detail d r h G z a p t b e v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAt (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w s,routeActions (dP d) (rowIn d r) h 3 a p z a p s /\
   routeAt (dP d) (rowIn d r (h+3)) a p s b e w /\ List.tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (four_rows d r h G z a p t H F E) as (W & Q & P & C & K). destruct (K R) as [D I0]. unfold sentAt in V. rewrite <-P in V.
 eexists _,_. exact (conj (route_include _ _ _ _ _ _ _ _ _ _ W) (conj (transfer_route d _ _ _ _ a p t b e v Q C D V) (conj eq_refl (I0 v)))).
Qed.
Theorem route_four d r h G z a p t b e v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAt (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) h 4 a p z b e w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (route_four_detail _ _ _ _ _ _ _ _ _ _ _ R H F E V) as (w & s & A & B & T & L).
 exists w. split;[|exact L].
 apply (route_join _ _ h 3 1 _ _ _ a p s _ _ _ A).
 exists b,e,w. split;[exact B|]. repeat split;reflexivity.
Qed.
End lin3e583_lift.

Module lin3e583_block.
Import lin3e565_seed lin3e41_tow lin3e42_fast lin3e288_class lin3e288_reserve lin3e566_weight lin3e566_stream lin3e570_row lin3e570_slots
 lin3e570_ready lin3e570_block lin3e566_core lin3e582_route lin3e583_lift lin3e549_fee.
Local Open Scope nat_scope.
Definition routePaid d r h :=
 (forall u,localDate h<=u<localDate h+4 -> rowFund d r u) /\
 route (dP d) (rowPrice d r (localDate h+3)) (feeAt d r (localDate h)).
Lemma route_lv d r h : routePaid d r h -> LvD d.
Proof.
 intros [F _]. exact (proj1 (proj1 (F (localDate h) ltac:(lia)))).
Qed.
Lemma route_prices d r h :
 routePaid d r h -> payable4 d (rowCore d r h).
Proof.
 intro A. destruct (row_diagonal d r h (proj1 (proj2 (route_lv _ _ _ A)))) as (B & C & D & E).
 destruct A as [F _]. unfold payable4. cbv zeta. rewrite <-B,<-C,<-D,<-E.
 exact (conj (proj1 (price_bounds d r (localDate h) (F (localDate h) ltac:(lia))))
   (conj (price_bounds d r (S (localDate h)) (F (S (localDate h)) ltac:(lia)))
   (conj (proj1 (price_bounds d r (S (S (localDate h))) (F (S (S (localDate h))) ltac:(lia))))
         (proj1 (price_bounds d r (localDate h+3) (F (localDate h+3) ltac:(lia))))))).
Qed.
Lemma route_rich d r h :
 RegA (dP d) -> routePaid d r h -> rich (dP d) (rowGap d r h).
Proof.
 intros R A. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ A))).
 destruct A as [F (_ & U & _)]. apply rich_return;[exact R| |exact U].
 exact (proj1 (price_bounds d r (localDate h+3) (F (localDate h+3) ltac:(lia)))).
Qed.
Lemma route_ready d r h :
 RegA (dP d) -> routePaid d r h -> routePaid d r (S h) -> rowReady d r h.
Proof.
 intros R A B. pose proof (route_lv _ _ _ A) as D.
 split;[exact D|]. split;[exact R|]. split;[exact (route_prices _ _ _ A)|].
 rewrite <-step_core by exact (proj1 (proj2 D)).
 exact (conj (route_prices _ _ _ B) (route_rich _ _ _ R A)).
Qed.
Lemma route_gate d r h :
 RegA (dP d) -> routePaid d r h -> routePaid d r (S h) ->
 routeGate d r (localDate (S h)) (rowGap d r h).
Proof.
 intros R A [F L]. split;[exact F|]. split;[exact L|].
 apply rich_gap;[exact R|exact (route_rich _ _ _ R A)| |].
 - exact (proj1 (price_bounds d r (localDate (S h)) (F (localDate (S h)) ltac:(lia)))).
 - pose proof (proj2 (price_bounds d r (S (localDate (S h))) (F (S (localDate (S h))) ltac:(lia)))).
   pose proof (max_width _ (route_lv _ _ _ A)). lia.
Qed.
Local Strategy -100 [rowSend].
Lemma route_sent d r h :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 sentAt d r (localDate (S h)) (rowGap d r h)=childClock d r h.
Proof.
 intros R A. rewrite sent_gap by exact (proj1 (proj2 (route_lv _ _ _ (A h ltac:(lia))))).
 apply stream_law. intros i I. exact (route_ready _ _ _ R (A i ltac:(lia)) (A (S i) ltac:(lia))).
Qed.
(** from row h to row h+1: the date is odd, the gate is open, the child's clock is what is sent, the gap kept is that of the next row *)
Lemma row_up d r h : RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 thirdDate h mod 2=1 /\ routeGate d r (thirdDate h) (rowGap d r h) /\ sentAt d r (thirdDate h) (rowGap d r h)=childClock d r h /\
 keptAt d r (thirdDate h)=rowGap d r (S h) /\ thirdDate (S h)=thirdDate h+4.
Proof.
 intros R F. replace (thirdDate h) with (localDate (S h)) by (unfold thirdDate,localDate;lia).
 split;[unfold localDate;symmetry;apply (Nat.mod_unique _ _ (4+2*h));lia|]. split;[exact (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia)))|].
 split;[exact (route_sent d r h R F)|]. split;[apply kept_gap;exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia)))))|unfold thirdDate,localDate;lia].
Qed.
End lin3e583_block.

Module lin3e564_small.
Import lin3e230_cost lin3e288_reserve lin3e42_fast lin3e213_train lin3e20_zone lin3e508_dist lin3e214_end lin3e297_saved lin3e560_gap lin3e371_end
 lin3e521_scale lin3e233_mark lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque thirdGap.
Lemma short_fit P p :
 spacing P p -> scales3 (S (Pnx P)) (dbHeight P p-2).
Proof. unfold spacing,scales3,dbHeight,endHeight,PEof,Pnx. lia. Qed.
Lemma low_contact P p y a b :
 let q:=S (Pnx P) in let A:=thirdGap P (save P (N.of_nat (y-2)) a b) in
 RegA P -> spacing P p -> strongPrice (dbHeight P p) y ->
 (0<=a<=4^Z.of_nat P)%Z -> (0<=b /\ 4*b<=4^Z.of_nat P)%Z ->
 (0<=A /\ 2*A<p4 q)%Z.
Proof.
 intros q A R S0 [Y U] [L D] [B E].
 destruct (proj1 (db_scale P p S0)) as [H T].
 pose proof (lin3e297_saved.saved_bounds P (N.of_nat (y-2)) a b R L B E) as M.
 fold A in M.
 pose proof (quad_le (P+P+7) (S (dbHeight P p)) ltac:(lia)) as X.
 rewrite p4plus in X. change (p4 7) with 16384%Z in X.
 pose proof (quad_le P (dbHeight P p) ltac:(lia)) as W. rewrite <-p4_eq in D.
 pose proof (quad_le (dbHeight P p+4) q ltac:(unfold q;lia)) as Q.
 rewrite p4plus in Q. change (p4 4) with 256%Z in Q.
 pose proof (four_pos (P+P)). pose proof (four_pos (dbHeight P p)). lia.
Qed.
End lin3e564_small.

Module lin3e572_short.
Import lin3e41_tow lin3e288_class lin3e570_row lin3e570_block.
Local Open Scope nat_scope.
Lemma price_cap d r h : rowFund d r h ->
 (0<=rowPrice d r h /\ 4*rowPrice d r h<=4^Z.of_nat (dP d))%Z.
Proof.
 intro A. pose proof (price_bounds d r h A). pose proof (max_width _ (proj1 (proj1 A))). lia.
Qed.
End lin3e572_short.

Module lin3e583_four.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e525_tick lin3e526_scan lin3e520_gaps lin3e521_scale
 lin3e558_quiet lin3e558_chain lin3e560_gap lin3e564_small lin3e570_row lin3e570_quiet lin3e570_slots lin3e572_short lin3e281_clear lin3e529_join
 lin3e582_route lin3e582_flow lin3e526_stop lin3e552_scan lin3e93_sweep.
Local Open Scope nat_scope.
Definition initialBill d r :=
 (forall h,1<=h<=4 -> rowFund d r h) /\
 route (dP d) (rowPrice d r 4) (feeAt d r 1) /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
Lemma route_choice d r rs x g gf p :
 let P:=dP d in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z -> spacing P p ->
 exists w, routeAt P r true (dbHeight P p) [lvOf P (rs,sixGap P,Some g,Some gf)]
    false (dvHeight P p) w /\ observed P r [lvOf P (rs,sixGap P,Some g,Some gf)] w /\ w<>[] /\ tl w=[].
Proof.
 intros P U B <- F J R [A D] Size.
 set (s:=(rs,sixGap P,Some g,Some gf)).
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 exists (newRows [d] [s] r (dbHeight P p)).
 split;[exact (shortAt P r d [] s [] _ eq_refl T (short_fit P p Size))|].
 split;[|split;discriminate || reflexivity].
 unfold newRows. cbn [zoneT cleared]. eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Lemma route_first d r p y :
 let P:=dP d in
 5<=P -> RegA P -> spacing P p -> initialBill d r ->
 strongPrice (dbHeight P p) y -> present d r 1 (fresh y) ->
 exists z w,rowActions P (rowIn d r) 1 3 true (dbHeight P p) (fresh y) true (dbHeight P p) z /\
   present d r 4 z /\ routeAt P (rowIn d r 4) true (dbHeight P p) z false (dvHeight P p) w /\
   observed P (rowIn d r 4) z w /\ w<>[] /\ tl w=[].
Proof.
 intros P U R S0 (F & L & B) Y A.
 destruct (row_three d r 1 (N.of_nat (y-2)) (fresh y) true (dbHeight P p)
    (fun u V=>F u ltac:(lia)) A eq_refl) as (s & W & J & T & D).
 rewrite (odd_slots d r 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite T in Z0.
 assert (C:(4100<=feeAt d r 1)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r 4 (F 4 ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (price_cap d r 1 (F 1 ltac:(lia))) as K.
 pose proof (low_contact P p y (rowPrice d r 1) (rowPrice d r 2) R S0 Y
    ltac:(unfold P;lia) (price_cap d r 2 (F 2 ltac:(lia)))) as X.
 destruct (route_choice d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat (y-2))) p U Q (proj1 (price_position d r 4 M))
    C L B X S0) as (w & V & H).
 exists s,w. split;[exact W|]. split;[exact J|]. rewrite Z0. exact (conj V H).
Qed.
End lin3e583_four.

Module lin3e564_receipt.
Import Individual62 lin3e41_tow lin3e281_clear lin3e551_read lin3e34_tr lin3e560_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition priceField p z :=
 exists m y, visible z=(m,N.of_nat (y-2),None,None) /\ strongPrice p y.
Lemma read_cleared d row r v p :
 strongPrice p (Z.to_nat v) ->
 priceField p [lvOf (dP d) (empty_row d r row (Z.to_N v))].
Proof.
 intro B. unfold empty_row. eexists. exists (Z.to_nat v). split;[|exact B].
 rewrite visible_row. replace (N.of_nat (Z.to_nat v-2)) with (Z.to_N v-2)%N by lia. reflexivity.
Qed.
End lin3e564_receipt.

Module lin3e571_last.
Import Individual62 lin3e20_zone lin3e564_receipt.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lastPrice p (z:list lev) :=
 exists t w,z=t++[w] /\ priceField p [w].
Lemma price_tail p z :
 lastPrice p z -> List.tl z<>[] -> lastPrice p (List.tl z).
Proof.
 intros ([|a t] & w & -> & B) H;[contradiction|].
 exists t,w. exact (conj eq_refl B).
Qed.
Lemma price_single p z :
 lastPrice p z -> List.tl z=[] -> priceField p z.
Proof.
 intros ([|a t] & w & -> & B) H;[exact B|].
 change (t++[w]=[]) in H. apply app_eq_nil in H. destruct H as [_ E]. discriminate.
Qed.
End lin3e571_last.

Module lin3e572_nine.
Import lin3e20_zone lin3e297_threshold lin3e536_flow lin3e42_fast lin3e525_tick lin3e558_action lin3e572_start.
Local Open Scope nat_scope.
Lemma new_single P p v :
 RegA P -> narrowSeed (Pnx P) v -> actionAt (Pnx P) v false p [] false p (singleton (Pnx P) v).
Proof.
 intros R [B _]. pose proof (proj2 (costs_positive _ (proj2 (proj2 R)))).
 apply onward. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
End lin3e572_nine.

Module lin3e422_light.
Import lin3e279_rows lin3e626_leaf lin3e93_sweep.
Local Open Scope nat_scope.
Definition light_rows ds ss r := (Z.of_nat (leafMass ds ss r)<=8*p4 (child_size ds))%Z.
End lin3e422_light.

Module lin3e297_weight.
Import lin3e216_room lin3e229_hit lin3e239_charge lin3e38_sz lin3e39_sz lin3e42_fast lin3e20_zone lin3e16_child lin3e237_value lin3e257_div lin3e274_return
 lin3e292_price lin3e93_sweep.
Local Open Scope Z_scope.
Lemma weight_limit P x g G :
 let q:=S (Pnx P) in
 RegA P -> 4*x<=4^Z.of_nat P -> 0<=hitValue P x (Z.of_N g) ->
 2*Z.of_N G<p4 q ->
 Z.of_nat (weight P x g G)<=8*p4 q.
Proof.
 intros q [R _] U H D.
 pose proof (proj1 (exact_fees P x g)) as E. unfold yield3 in E.
 pose proof (next_scale P) as S0a. fold q in S0a.
 pose proof (compare_p4 (pc3 P+2) q ltac:(unfold q,Pnx,pc3;lia)) as W.
 rewrite p4_eq in W at 1. fold (FF (pc3 P)) in W.
 pose proof (proj2 (charge_limits P R)) as T.
 pose proof (OGPE_R _ R). pose proof (A_big _ R). pose proof (L_A _ R). pose proof (n_A _ R).
 unfold hitValue in H. unfold weight.
 rewrite p4_eq in S0a; set (a:=4^Z.of_nat P) in *;
   assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia);
   assert (B:128*a*x<=32*(a*a)) by
     (replace (128*a*x) with (32*a*(4*x)) by ring;rewrite (Z.mul_assoc 32 a a);apply Z.mul_le_mono_nonneg_l;lia);
   replace ((128*a+1)*x) with (128*a*x+x) in E by ring;unfold pc3 in *.
 lia.
Qed.
End lin3e297_weight.

Module lin3e582_cap.
Import lin3e20_zone lin3e213_train lin3e230_cost lin3e366_train lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e257_gate lin3e525_tick lin3e560_gap
 lin3e564_receipt lin3e571_last lin3e529_rows lin3e233_mark lin3e281_clear lin3e280_gap lin3e526_child lin3e526_stop lin3e536_limit lin3e297_weight
 lin3e529_amount lin3e626_leaf lin3e422_light lin3e38_lvl lin3e276_stop lin3e552_max lin3e529_join lin3e279_rows lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma path_weight d r rs G g gf :
 let P:=dP d in let x:=outR d r (length rs) in
 RegA P -> readyRow d r rs G g gf -> short_input P x g gf ->
 Z.of_nat (stopMass P x g gf)<=8*p4 (S (Pnx P)).
Proof.
 intros P x R ((B & _ & E) & _ & (A & _) & T) [_ H].
 pose proof (last_bounded _ _ _ B) as U. change (lastPaid (dP d) r rs<=dM d) in U. rewrite E in U.
 pose proof (max_width _ (proj1 B)) as D.
 assert (Y:4*x<=4^Z.of_nat P) by (unfold P,x;clear - U D;lia).
 set (L:=Z.to_N (thirdGap P gf)).
 assert (W:2*Z.of_N L<p4 (S (Pnx P))) by (unfold L,P;rewrite Z2N.id by exact T;exact H).
 exact (weight_limit P x g L R Y A W).
Qed.
Lemma mass_short k i d ds row ss r :
 (3<=k)%nat -> dP d=PL k i -> shortPath d ds row ss r ->
 light_rows (d::ds) (row::ss) r.
Proof.
 revert i d row ss r. induction ds as [|e ds IH];intros i d [[[rs G] [g|]] [gf|]] ss r K E H;try contradiction.
 - destruct H as [C H]. destruct ss;[|contradiction].
   exact (path_weight d r rs G g gf (eq_ind_r RegA (regA_PL k i K) E) C (proj2 H)).
 - destruct H as [_ T]. destruct ss as [|z ss];[contradiction|]. destruct T as [D H].
   exact (IH (S i) e z ss _ K (eq_trans D (f_equal Pnx E)) H).
Qed.

Theorem path_price k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let v:=Z.to_nat (fst (quote (d::ds) (row::ss) r e)) in
 (3<=k)%nat -> dP d=PL k i -> shortPath d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 fundedResult (d::ds) (row::ss) r e ->
 p4 (S z)<=Z.of_nat v<=80*p4 z.
Proof.
 intros z v K E T L [B [_ M]]. pose proof (mass_short _ _ _ _ _ _ _ K E T) as W.
 pose proof (token_ceiling _ _ (leafReading (d::ds) (row::ss) r) (leafMass (d::ds) (row::ss) r) L W M) as H.
 fold z in B,H. pose proof (four_pos (S z)). unfold v. rewrite Z2Nat.id by lia. auto.
Qed.
Local Open Scope nat_scope.
Lemma path_last p d ds row ss r v :
 shortPath d ds row ss r -> strongPrice p (Z.to_nat v) ->
 lastPrice p (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N v)) []).
Proof.
 revert d row ss r. induction ds as [|f ds IH];intros d row ss r T B;
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction;
 destruct ss as [|s ss];try solve [exact (False_rect _ (proj2 T))].
 - exists (@nil lev),(lvOf (dP d) (empty_row d r (rs,G,Some g,Some gf) (Z.to_N v))).
   split;[reflexivity|apply read_cleared;exact B].
 - destruct (IH f s ss _ (proj2 (proj2 T)) B) as (t & w & E & Y).
   cbn [zoneT cleared]. exists (lvOf (dP d)
     (empty_row d r (rs,G,Some g,Some gf) (coin d r (rs,G,Some g,Some gf)))::t),w.
   split;[cbn [app];f_equal;exact E|exact Y].
Qed.
End lin3e582_cap.

Module lin3e573_guard.
Import lin3e35_kap lin3e20_zone lin3e521_scale lin3e514_deficit lin3e564_request lin3e565_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition nextHeight k := dvHeight (thirdSize k) (riseHeight k).
Lemma third_spare k : riseHeight k+6<=PEof (thirdSize k).
Proof.
 pose proof (proj1 (proj2 (spacing_step _ _ (start_spacing k)))) as E.
 rewrite exponent_distance in E. unfold thirdSize,riseHeight. unfold P0K in E. lia.
Qed.
End lin3e573_guard.

Module lin3e563_land.
Import lin3e562_history lin3e562_fields lin3e555_age.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque ageValue.
Lemma asking_ages k u : (u mod 4=1)%nat ->
 let j:=(S u/2)%nat in let a:=(S u-j)%nat in
 (j<=2+2*a)%nat /\ lastAt k (S u)=ageValue k a j /\
 lastAt k (S (S u))=ageValue k (S a) j.
Proof.
 intros U j a. destruct (slot_offsets u U) as [A [B _]].
 pose proof (Nat.Div0.mul_div_le (S u) 2). unfold lastAt,a,j. split;[lia|].
 rewrite <-B,A. rewrite !age_at by lia.
 replace (S (S u)-S u/2)%nat with (S (S u-S u/2)) by lia. auto.
Qed.
End lin3e563_land.

Module lin3e270_complete.
Import lin3e267_class lin3e39_ncfz lin3e270_range lin3e270_land lin3e270_merge.
Local Open Scope nat_scope.
Local Opaque windows.
Theorem higher_windows ka i :
 3<=ka -> 3<=i -> windows ka i ucb3 (span ka i).
Proof.
 intros K I0. exact (conj (higher_landing ka i K I0) (higher_merge ka i K I0)).
Qed.
End lin3e270_complete.

Module lin3h17_prefix.
(* A run of rises leaves the suffix behind the rows untouched.
   It needs no bound on the gap. *)
Import lin3e223_place lin3e525_tick lin3e582_flow lin3e583_pass lin3h05_origin lin3h15_e525_depth.
Local Open Scope nat_scope.
Lemma bills_ascent ka k : forall Q z w,
 @bills true ka Q k z w ->
 routeActions (upperP ka) (atDateO true ka) Q k true 0 z true 0 w.
Proof.
 induction k as [|k IH];intros Q z w B.
 - cbn in B. subst w. repeat split.
 - destruct B as (t & R & B). exists true,0,t. split.
   + apply ascendAt. exact (rise_sound _ _ _ _ R).
   + exact (IH _ _ _ B).
Qed.

Lemma bills_join ka i Q j z u w :
 @bills true ka Q i z u -> @bills true ka (Q+i) j u w -> @bills true ka Q (i+j) z w.
Proof.
 revert Q z. induction i as [|i IH];intros Q z T U.
 - cbn in T. subst z. rewrite Nat.add_0_r in U. exact U.
 - destruct T as (t & First & Rest). exists t. split;[exact First|].
   apply (IH (S Q) t Rest). replace (S Q+i) with (Q+S i) by lia. exact U.
Qed.
End lin3h17_prefix.

Module lin3e647_price.
Import lin3e41_tow lin3e570_row.
Local Open Scope nat_scope.
Definition priceStop d r m u :=
 u<=m /\ (u=m \/ (dM d<rowPrice d r u)%Z) /\
 forall i,i<u -> (rowPrice d r i<=dM d)%Z.
End lin3e647_price.

Module lin3e653_find.
Import lin3e41_tow lin3e570_row lin3e647_price.
Local Open Scope nat_scope.
Local Opaque rowPrice.
Fixpoint boundary_at (ok:nat->bool) (m:nat) :=
 match m with 0=>0 | S j=>let i:=boundary_at ok j in if ok i then S i else i end.
Lemma boundary_spec ok m :
 let u:=boundary_at ok m in u<=m /\ (u=m \/ ok u=false) /\
 forall i,i<u -> ok i=true.
Proof.
 induction m as [|m IH];[cbn;split;[lia|split;[left;reflexivity|intros;lia]]|].
 cbn [boundary_at]. destruct IH as (L & E & H).
 destruct (ok (boundary_at ok m)) eqn:G.
 - split;[lia|]. split;[destruct E;[left;lia|discriminate]|].
   intros i I. destruct (Nat.eq_dec i (boundary_at ok m)) as [->|N];[exact G|apply H;lia].
 - split;[lia|]. exact (conj (or_intror G) H).
Qed.
Definition limitAt d r := boundary_at (fun i=>(rowPrice d r i<=?dM d)%Z).
Lemma limit_spec d r m : priceStop d r m (limitAt d r m).
Proof.
 unfold limitAt. destruct (boundary_spec (fun i=>(rowPrice d r i<=?dM d)%Z) m) as (L & E & H).
 split;[exact L|]. split.
 - destruct E as [E|E];[left;exact E|right;apply Z.leb_gt;exact E].
 - intros i I. apply Z.leb_le,H,I.
Qed.
Lemma limit_eq d r m u : priceStop d r m u -> limitAt d r m=u.
Proof.
 intros (L & E & B).
 destruct (limit_spec d r m) as (M & H & C).
 destruct (Nat.lt_trichotomy u (limitAt d r m)) as [T|[T|T]];[pose proof (C _ T)| |pose proof (B _ T)];lia.
Qed.
End lin3e653_find.

Module lin3e668_law.
(* Calls are spaced four steps apart. The first price failure on
   row two is still at or before the root's last complete call. *)
Import lin3e548_cut lin3e549_bounds lin3e550_first.
Local Open Scope nat_scope.
Definition finalCall C := (C-12)/4.
Lemma final_bounds k x C :
 let m:=finalCall C in
 6<=k -> firstPrice k x -> firstOver k C ->
 x<=m /\ callDate m<C<=callDate (S m).
Proof.
 intros m K X F.
 pose proof (proj1 (at_cut k C _ ltac:(lia) F)
   (proj2 (proj2 (second_before_root k x K X)))) as B.
 unfold m,finalCall,callDate,beyond in *.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
End lin3e668_law.

Module lin3e671_law.
Import Individual62 lin3e35_kap lin3e653_find lin3e548_cut lin3e547_unit lin3e547_product lin3e547_bounds lin3e83_law.
Local Open Scope nat_scope.
Definition rootDate k :=
 boundary_at (fun u=>(increase u * startMass k<=?limitMass k)%Z) (S (P0K k)).
Lemma root_date k :
 4<=k -> lin3e548_cut.firstOver k (rootDate k).
Proof.
 intro K.
 destruct (boundary_spec (fun u=>(increase u * startMass k<=?limitMass k)%Z) (S (P0K k)))
   as (_ & J & H). fold (rootDate k) in J,H. split.
 - intros i I. exact (proj2 (full_limit k i) (proj1 (Z.leb_le _ _) (H i I))).
 - destruct J as [J|J].
   + rewrite J. apply late_date;[lia|lia|unfold slow,pK;lia].
   + apply Z.leb_gt in J. intro L. apply full_limit in L. lia.
Qed.
Local Opaque rootDate.
End lin3e671_law.

Module lin3e699_guard.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e223_cycle lin3e308_gate lin3e308_test lin3e502_date lin3e525_relay lin3e653_find.
Local Open Scope Z_scope.
Local Opaque Yq pK P0K.
Definition charge k q := 160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (q+2)).
Definition turnsOK k q := charge k q <? 2^pK k.
Definition lastTurn k := boundary_at (turnsOK k) (P0K k).
Local Transparent Yq.
Lemma meter_formula k q :
 lin3e308_gate.amount k (20+8*q) (3+2*q)=Yq k 20 5*lam2^Z.of_nat q.
Proof.
 unfold lin3e308_gate.amount,Yq. rewrite !p2_pow.
 replace (Z.of_nat (2+(3+2*q)-2)) with (3+2*Z.of_nat q) by lia.
 replace (4*Z.of_nat (20+8*q)-6-8*(3+2*Z.of_nat q)) with (50+16*Z.of_nat q) by lia.
 change (4*Z.of_nat 20-6-8*Z.of_nat (5-2)) with 50.
 change (Z.of_nat (5-2)) with 3. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)), !Z.pow_add_r by lia.
 rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
Lemma gates_exact k q :
 (4<=k)%nat -> (first_date k<=q+2)%nat ->
 (gates k (20+8*(q+2)) (3+2*(q+2)) <-> turnsOK k q=true).
Proof.
 intros K L. rewrite (gates_test k _ _ ltac:(lia) (current_range k _ L)).
 unfold turnsOK,charge. rewrite Z.ltb_lt,meter_formula. reflexivity.
Qed.
End lin3e699_guard.

Module lin3e641_cost.
Import lin3e27_geo lin3e302_pure lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e20_zone lin3e305_poly lin3e305_room lin3e305_transfer lin3e566_weight.
Local Open Scope Z_scope.
Local Opaque factor lamT row_scale childWeight.
Lemma child_coefficient l : 2<=l -> l^7*muL l<=lamNext l^2.
Proof.
 intro L. assert (H:l<=muL l) by (unfold muL;lia).
 unfold lamNext.
 replace (l^7*muL l) with (l^4*muL l*l^3) by ring.
 replace (((l*muL l)^2)^2) with (l^4*muL l*muL l^3) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg|]|apply Z.pow_le_mono_l];lia.
Qed.
Local Transparent childWeight row_scale.
Lemma price_coefficient k i V :
 0<=V ->
 childWeight (PL k (S i)) (lamT i) V * row_scale k i <=
 2^14*lamNext (lamT i)^3*V * row_scale k (S i).
Proof.
 intro B. set (P:=PL k (S i)). set (l:=lamT i).
 change (factor P l*(muL l*(l^3*V))*(l*4^Z.of_nat P)<=
   2^14*lamNext l^3*V*(lamNext l*4^Z.of_nat (Pnx P))).
 pose proof (lamT_ge i) as H. fold l in H. pose proof (lamNext_ge l H).
 assert (M:0<=muL l) by (unfold muL;lia).
 rewrite quartic_size. set (x:=4^Z.of_nat P).
 eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_r.
   + repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia.
   + exact (factor_bound P l H).
 - fold x. transitivity ((2^30*x^4*lamNext l^2*V)*(l^7*muL l)).
   + apply Z.eq_le_incl. ring.
   + transitivity ((2^30*x^4*lamNext l^2*V)*lamNext l^2).
     * apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(clear - B H M l;lia)|].
       exact (child_coefficient l H).
     * apply Z.eq_le_incl. ring.
Qed.
Local Opaque childWeight row_scale.
Lemma price_transfer k i V F j :
 let l:=lamT i in let p:=PL k (S i) in
 0<=V -> 0<=F -> 0<=j ->
 2^(F+14+4*(j+3))*l^(4*j+12)*V<=row_scale k i ->
 2^F*lamT (S i)^j*childWeight p l V<=row_scale k (S i).
Proof.
 intros l p B G J W. pose proof (lamT_ge i) as L. fold l in L.
 pose proof (lamNext_ge l L) as N.
 change (2^F*lamNext l^j*childWeight p l V<=row_scale k (S i)).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos k i))).
 rewrite <-Z.mul_assoc. eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|exact (price_coefficient k i V B)].
 - rewrite !Z.mul_assoc,(Z.mul_comm (row_scale k (S i))).
   apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos k (S i));lia|].
   eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact B|].
   rewrite (Z.pow_add_r 2 (F+14)),(Z.pow_add_r 2 F) by lia.
   fold l. replace (2^F*lamNext l^j*2^14*lamNext l^3) with
     (2^F*2^14*(lamNext l^j*lamNext l^3)) by ring.
   rewrite <-(Z.pow_add_r (lamNext l) j 3) by lia. rewrite <-(Z.mul_assoc (2^F*2^14) (2^(4*(j+3)))).
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|].
   replace (4*j+12) with (4*(j+3)) by ring. rewrite <-Z.pow_mul_l,Z.pow_mul_r by (clear - J;lia).
   apply Z.pow_le_mono_l. split;[lia|].
   unfold lamNext. replace ((2*l)^4) with ((l*(4*l))^2) by ring.
   apply Z.pow_le_mono_l;unfold muL;nia.
Qed.
End lin3e641_cost.

Module lin3e619_guard.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e525_tick lin3e537_cross lin3e582_route lin3e561_cash lin3e93_sweep
 lin3e261_birth lin3e271_full lin3e619_balance.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 savedWord train_cost mergeFee.
Lemma pair_hit d x y z :
 RegA (dP d) -> loneAdmission d x -> budgeted d y [] ->
 hitValue (dP d) z (Z.of_N (train_cost (dP d) x y))=hitY (dP d) x y z.
Proof.
 intros R A B. pose proof (proj1 (proj2 (lone_range _ _ A))) as X.
 assert (Y:0<=y) by exact (credited _ _ _ B).
 rewrite (train_price _ _ _ (proj1 B) X Y). exact (hit_closed _ _ _ _ (proj1 R)).
Qed.
Definition hitReady P h :=
 0<=h /\ 2*h<=5*4^Z.of_nat (2*S P+2) /\ childReady (2*S P+2) h.
Lemma pair_route d x y z :
 RegA (dP d) -> loneAdmission d x -> budgeted d y [] ->
 (route (dP d) z (train_cost (dP d) x y) <-> hitReady (dP d) (hitY (dP d) x y z)).
Proof.
 intros R A B. unfold route. rewrite (pair_hit _ _ _ _ R A B). reflexivity.
Qed.
Definition shortInterval P x u :=
 mergeFee P x<=u /\ 2*u<2*mergeFee P x+p4 (S (Pnx P)).
Lemma interval_exact d x u :
 seedRoom d u -> loneAdmission d x ->
 let h:=thirdGap (dP d) (savedWord (dP d) x u) in
 (0<=h /\ 2*h<p4 (S (Pnx (dP d))) <-> shortInterval (dP d) x u).
Proof.
 intros S0 A. rewrite (merge_balance _ _ _ S0 A). unfold shortInterval. lia.
Qed.
End lin3e619_guard.

Module lin3e619_short.
Import lin3e229_hit lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_scan lin3e537_cross lin3e521_scale lin3e582_flow lin3e552_scan lin3e583_four
 lin3e93_sweep lin3e261_birth lin3e614_seed lin3e271_full lin3e619_balance lin3e619_place lin3e619_guard.
Local Open Scope nat_scope.
Local Opaque p4 savedWord train_cost hitY.
Definition armed d u x y r z :=
 let P:=dP d in
 RegA P /\ seedRoom d u /\ loneAdmission d x /\ budgeted d y [] /\
 scanned d r [y] /\ lastPaid P r [y]=z /\ hitReady P (hitY P x y z).
Lemma place_visit d u x y a p :
 seedRoom d u -> loneAdmission d x -> budgeted d y [] ->
 routeAt (dP d) y a p (merged (dP d) x u) a p (readyPair (dP d) x y u).
Proof.
 intros S0 A B. apply ascendAt. exact (rise_sound _ _ _ _ (proj1 (arm_pair d x y u S0 A B))).
Qed.
Theorem short_pair d u x y r z p :
 let P:=dP d in
 armed d u x y r z -> shortInterval P x u ->
 (4*hitY P x y z<=p4 (2*S P+2))%Z -> spacing P p ->
 exists w,routeAt P r true (dbHeight P p) (readyPair P x y u) false (dvHeight P p) w /\
    observed P r (readyPair P x y u) w /\ w<>[] /\ List.tl w=[].
Proof.
 intros P (R & H & A & B & D & E & F) J L Size.
 refine (route_choice d r [y] z (train_cost P x y) (savedWord P x u) p
    ltac:(pose proof (proj1 (proj1 R));lia) D E (proj2 (arm_pair _ _ _ _ H A B))
    (proj2 (pair_route _ _ _ _ R A B) F) _ (proj2 (interval_exact _ _ _ H A) J) Size).
 unfold P. rewrite (pair_hit _ _ _ _ R A B). exact L.
Qed.
End lin3e619_short.

Module lin3e578_idle.
Import lin3e525_tick lin3e255_tick lin3e257_measured lin3e546_gate lin3e223_place lin3e540_touch lin3e551_read lin3e551_path lin3e544_head lin3e257_forget
 lin3e558_quiet lin3e558_idle lin3e558_action lin3e544_move lin3e551_stamp lin3e583_pass lin3e582_flow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K atR moveR lin3h15_e504_hist.due lin3h15_e505_pay.exitPay lin3e257_div.token
 lastPaid.
Local Transparent lin3e257_exit.exitR.
Lemma idle_head ka Q z :
 4<=ka -> rootShape ka Q z -> rootLimit ka Q -> Q mod 4<>3 -> rootStock ka z ->
 exists w, Rise (upperP ka) (atDate ka Q) z w /\ rootStock ka w /\ tl w=tl z.
Proof.
 intros K R L N H.
 pose proof R as (rs & G & a & f & t & Y & _). subst z.
 pose proof (proj1 (proj2 (read_root _ _ _ _ _ _ _ R))) as P.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as [B F].
 apply (quiet_rise (root ka 0 0 0) (atDate ka Q) rs G a f t).
 - rewrite visible_row,P. exact N.
 - exact H.
 - exact (conj (B 0 0 0) F).
Qed.
Local Transparent atR.
Lemma after_move d q s : atR d q (moveR d s)=atR d (S q) s.
Proof. induction q as [|q IH];[reflexivity|exact (f_equal (moveR d) IH)]. Qed.
Lemma idle_end k Q q z :
 4<=k -> rootShape k Q z -> (forall i,Q<=i<Q+q -> rootLimit k i) -> Q mod 4+q<=3 -> rootStock k z ->
 exists w, List.tl w=List.tl z /\ rootShape k (Q+q) w /\
   sight k (Q+q) w=atR (lowD k 3) q (sight k Q z) /\
   (forall b e,routeActions (upperP k) (atDate k) Q q b e z b e w) /\ rootStock k w.
Proof.
 intros K. revert Q z. induction q as [|q IH];intros Q z A L M H.
 - exists z. rewrite Nat.add_0_r. split;[reflexivity|]. split;[exact A|].
   split;[reflexivity|]. split;[intros;repeat split|exact H].
 - destruct (idle_head _ _ _ K A (L Q ltac:(lia)) ltac:(lia) H)
     as (v & R & F & E).
   assert (J:S Q mod 4=Q mod 4+1).
   { symmetry. apply (Nat.mod_unique _ _ (Q/4));pose proof (Nat.div_mod Q 4 ltac:(lia));lia. }
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) v (root_rise _ _ _ _ _ K eq_refl R A) (fun i B=>L i ltac:(lia)) ltac:(lia) F) as (w & Y & B & P & T & S0).
   exists w. split;[now rewrite Y|]. split;[exact B|]. split.
   + rewrite P,(sight_step _ _ _ _ K (sent_rise _ _ _ _ _ K eq_refl R A)). apply after_move.
   + split;[|exact S0]. intros b e. exists b,e,v. exact (conj (ascendAt _ _ b e _ _ (rise_sound _ _ _ _ R)) (T b e)).
Qed.
End lin3e578_idle.

Module lin3e615_edit.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e281_clear lin3e526_stop.
Local Open Scope nat_scope.
Definition settleGap (v:nat) (w:lev) : lev :=
 let '(gs,_,_) := w in (removelast gs++[N.of_nat v],None,None).
Fixpoint paidRows (v:nat) (z:list lev) : list lev :=
 match z with
 | [] => []
 | [w] => [settleGap v w]
 | w::t => w::paidRows v t
 end.
Lemma paid_cons v w t :
 t<>[] -> paidRows v (w::t)=w::paidRows v t.
Proof. destruct t;[contradiction|reflexivity]. Qed.
Lemma paid_leaf v P rs G a b :
 paidRows v [lvOf P (rs,G,a,b)]=[lvOf P (rs,N.of_nat v,None,None)].
Proof.
 cbn [paidRows settleGap lvOf]. rewrite removelast_last. reflexivity.
Qed.
Theorem change_token d ds row ss r v u :
 shortPath d ds row ss r ->
 let rows a:=zoneT (d::ds) (cleared (d::ds) (row::ss) r a) [] in
 paidRows v (rows u)=rows (N.of_nat (v+2)).
Proof.
 revert d row ss r. induction ds as [|f ds IH];intros d row ss r T;
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction;
 destruct ss as [|s ss];try solve [exact (False_rect _ (proj2 T))].
 - cbn [cleared zoneT]. unfold empty_row. rewrite paid_leaf.
   replace (N.of_nat (v+2)-2)%N with (N.of_nat v) by lia. reflexivity.
 - cbn [cleared zoneT]. rewrite paid_cons by discriminate. f_equal.
   exact (IH f s ss _ (proj2 (proj2 T))).
Qed.
End lin3e615_edit.

Module lin3e602_plan.
Import Individual62 lin3e223_place lin3e540_blocks lin3e540_touch lin3e558_action lin3e583_pass.
Local Open Scope nat_scope.
Lemma prefix_actions k Q q a p z b e w :
 schedule k Q q a p z b e w ->
 routeActions (upperP k) (atDate k) Q q a p z b e w.
Proof. intro A. exact (route_include _ _ _ _ _ _ _ _ _ _ A). Qed.
End lin3e602_plan.

Module lin3e614_save.
Import Individual62 lin3e213_train lin3e214_end lin3e216_room lin3e20_zone lin3e42_fast lin3e229_hit lin3e230_cost lin3e274_return lin3e288_reserve
 lin3e297_saved lin3e297_interval lin3e525_tick lin3e536_flow lin3e613_wide lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Definition wideCredit P v := p4 (4+PEof (Pnx P))<=Z.of_nat v.
Lemma save_room P v a b x g :
 let C:=Pnx P in let G:=save P (N.of_nat v) a b in let u:=further P x g G in
 RegA P -> wideCredit P v -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 0<=thirdGap P G /\ ~narrowSeed C u /\ 2048*p4 (C+C)<=u.
Proof.
 intros C G u R L A B U H V. unfold wideCredit in L.
 pose proof (wide_save P v R (Z.le_trans _ _ _ (compare_p4 (S (PEof (Pnx P))) (4+PEof (Pnx P)) ltac:(lia)) L)
   a b x g A B U H V) as [_ N].
 pose proof (saved_bounds P (N.of_nat v) a b R A B U) as M. rewrite p4plus in M. fold G in M.
 pose proof (lin3e274_return.next_scale P) as E.
 pose proof (bill_interval _ _ _ R H V) as F.
 assert (J:(S C<=C+C)%nat) by (unfold C,Pnx;lia).
 pose proof (compare_p4 _ _ J) as O.
 replace (4+PEof (Pnx P))%nat with (8+(C+C))%nat in L by (unfold C,PEof;lia).
 rewrite p4plus in L. change (p4 8) with 65536 in L.
 pose proof (four_pos (C+C)). fold C in E,F.
 split;[lia|]. split;[exact N|unfold u,further;lia].
Qed.
End lin3e614_save.

Module lin3e615_parent.
Import lin3e570_chain lin3e582_flow lin3e615_edit.
Local Open Scope nat_scope.
Lemma paid_parent d r h z t v :
 overRow d r h z t -> t<>[] -> overRow d r h (paidRows v z) (paidRows v t).
Proof.
 intros (((A & E) & B) & V & T) L.
 destruct A as (rs & G & a & b & s & -> & M).
 change (s=t) in T. subst s. rewrite paid_cons by exact L.
 split;[|exact (conj V eq_refl)].
 split;[|exact B]. split;[|exact E].
 exists rs,G,a,b,(paidRows v t). exact (conj eq_refl M).
Qed.
End lin3e615_parent.

Module lin3e587_edge.
Import lin3e41_tow lin3e570_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition inRange d r u := (dlo d<=r /\ rowPrice d r u<=dM d)%Z.
End lin3e587_edge.

Module lin3e413_seed.
Import lin3e213_train lin3e214_end lin3e216_room lin3e230_cost lin3e42_fast lin3e41_tow lin3e261_birth lin3e297_threshold lin3e288_class lin3e299_loose
 lin3e93_sweep.
Local Open Scope Z_scope.
Lemma seed_upper e u :
 let P:=dP e in
 RegA P -> LvD e -> 2048*p4 (P+P)<=u -> seedRoom e u.
Proof.
 intros P R D U.
 pose proof (cost_merge P (dM e) R (max_width e D)) as A.
 pose proof (proj1 (costs_positive P (proj1 R))).
 rewrite <-p4plus in A.
 pose proof (toll_room P (proj1 R)) as T.
 pose proof (compare_p4 (S P) (P+P) ltac:(pose proof (proj1 (proj1 R));lia)).
 pose proof (four_pos (P+P)). unfold seedRoom. fold P. lia.
Qed.
End lin3e413_seed.

Module lin3e614_gate.
Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e570_lift lin3e570_block lin3e570_chain lin3e572_start
 lin3e572_short lin3e566_core lin3e583_pass lin3e583_lift lin3e583_block lin3e261_birth lin3e413_seed lin3e614_save lin3e614_seed.
Local Open Scope nat_scope.
Theorem wide_row_gate d r h v f :
 let P:=dP d in let u:=sentAt d r (localDate h) (N.of_nat v) in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> LvD f ->
 routePaid d r h -> wideCredit P v ->
 routeGate d r (localDate h) (N.of_nat v) /\ seedRoom f u /\ ~narrowSeed (Pnx P) u.
Proof.
 intros P u R E RF D (F & L) Y. set (t:=localDate h) in *.
 destruct (price_cap d r t (F t ltac:(lia))) as [A _].
 destruct (price_cap d r (S t) (F (S t) ltac:(lia))) as [B U].
 destruct (save_room P v (rowPrice d r t) (rowPrice d r (S t))
    (rowPrice d r (t+3)) (feeAt d r t) R Y A B U (proj1 L) (proj1 (proj2 L)))
    as (G & N & M).
 split;[exact (conj F (conj L G))|]. split;[|exact N].
 apply (seed_upper f u RF D). rewrite E. exact M.
Qed.
Theorem wide_child d r v f z a p :
 let P:=dP d in let u:=sentAt d r 5 (N.of_nat v) in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> LvD f ->
 routePaid d r 0 -> wideCredit P v -> emptySlots d r 5 (N.of_nat v) z [] ->
 seedRoom f u /\ ~narrowSeed (Pnx P) u /\
 exists w,routeActions P (rowIn d r) 5 4 a p z a p w /\
 overRow d r 0 w (singleton (Pnx P) u).
Proof.
 intros P u R E RF D L Y T.
 destruct (wide_row_gate d r 0 v f R E RF D L Y) as (G & M & N).
 pose proof (birth f u a p RF M) as C. rewrite E in C.
 destruct (route_four d r 5 _ z a p [] a p _ R eq_refl G T C) as (w & A & B).
 split;[exact M|]. split;[exact N|]. exists w. split;[exact A|].
 unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact B.
Qed.
End lin3e614_gate.

Module lin3e615_leaf.
Import lin3e20_zone lin3e213_train lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e551_read lin3e552_start lin3e558_quiet lin3e569_track
 lin3e570_row lin3e570_slots lin3e570_lift lin3e552_scan lin3e93_sweep lin3e614_save lin3e615_edit lin3e227_room lin3e214_end lin3e216_room.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma credit_stock d v :
 RegA (dP d) -> LvD d -> wideCredit (dP d) v ->
 (B0of (dP d) (dM d)<=Z.of_N (N.of_nat v))%Z.
Proof.
 intros R D U. apply large_B0;[exact R|exact (max_width d D)|].
 set (P:=dP d) in *. unfold wideCredit in U.
 assert (L:6+(P+P)<=4+PEof (Pnx P)) by (unfold PEof,Pnx;lia).
 pose proof (Z.le_trans _ _ _ (compare_p4 _ _ L) U) as T.
 rewrite !p4plus in T. change (p4 6) with 4096%Z in T.
 pose proof (four_pos (P+P)) as M. rewrite p4plus in M. lia.
Qed.
Theorem paid_slots d r z w v :
 RegA (dP d) -> LvD d -> wideCredit (dP d) v ->
 present d r 4 z -> observed (dP d) (rowIn d r 4) z w -> tl w=[] ->
 emptySlots d r 5 (N.of_nat v) (paidRows v w) [].
Proof.
 intros R D U A O T.
 pose proof (credit_stock d v R D U) as M.
 assert (V:observed (dP d) (rowIn d r 4) z (paidRows v w) /\
    stocked (dP d) (dM d) (paidRows v w) /\
    (exists m,visible (paidRows v w)=(m,N.of_nat v,None,None)) /\ tl (paidRows v w)=[]).
 { pose proof (proj2 (proj1 A)) as H.
   remember (dP d) as P. remember (rowIn d r 4) as x.
   destruct O as [G a|f rs G b t F g c u E B|f rs G g b t F c u E B].
   - unfold exactCount in H. discriminate.
   - unfold exactCount in H. rewrite visible_row in H. cbn [spare] in H. lia.
   - change (u=[]) in T. subst u. rewrite paid_leaf.
     split;[exact (keeping _ _ f _ _ _ _ _ _ _ _ E B)|].
     split;[apply give_stock;exact M|]. rewrite visible_row.
     split;[eexists;reflexivity|reflexivity]. }
 destruct V as (Y & S0a & W & E).
 pose proof (hold_row d r 4 z _ (proj1 (proj2 D)) A Y S0a) as B.
 exact (conj B (conj (row_clock _ _ _ _ _ B W) E)).
Qed.
End lin3e615_leaf.
