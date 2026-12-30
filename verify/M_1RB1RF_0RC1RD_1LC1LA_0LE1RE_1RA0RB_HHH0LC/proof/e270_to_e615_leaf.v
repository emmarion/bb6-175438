(* 45 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e112_to_e216_room e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e27_to_e38_up e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e37_to_e127_toti
 e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow e494_to_h10_route e495_to_e498_short e508_to_e510_size e516_to_e581_gate
 e53_to_e231_rear e540_to_e559_prefix e558_to_e583_call e83_to_e105_model e89_to_e493_accept.
From L3 Require lin3e582_flow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e565_pass.
Import lin3e257_div.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque token.
Definition returnGap P x g := (Z.to_N (token P x g)-2)%N.
End lin3e565_pass.

Module lin3e565_seed.
Import lin3e35_kap lin3e20_zone lin3e514_deficit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition thirdDate h := 9+4*h.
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
Import lin3e530_ledger lin3e437_six lin3e562_fields lin3e566_stream lin3e39_link lin3e549_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition localDate h := (5+4*h)%nat.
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

Module lin3e569_scan.
Import lin3e41_tow lin3e525_tick lin3e503_direct.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fundedScan d r rs :=
 budgeted d r rs /\ merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs).
End lin3e569_scan.

Module lin3e570_row.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate lin3e558_quiet lin3e551_read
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
End lin3e570_row.

Module lin3e557_fields.
Import lin3e41_tow lin3e271_full lin3e288_reserve lin3e525_tick lin3e257_gate lin3e257_budget lin3e257_forget lin3e257_measured lin3e505_pay
 lin3e534_land lin3e223_place lin3e549_second lin3e505_step lin3e551_gap lin3e504_hist lin3e507_seq.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay outR.
Definition rootAge u := 2*S (S u).
Lemma three_slots f a b c d G :
 localNext f c (localNext f b (localNext f a (d,G,None,None))) =
 (S (S d),sixGap (dP f),Some (train_cost (dP f) (outR f b (S d)) (outR f c (S d))),
   Some (save (dP f) G (outR f a d) (outR f b (S d)))).
Proof. reflexivity. Qed.
End lin3e557_fields.

Module lin3e583_pass.
Import lin3e582_flow.
Local Open Scope nat_scope.
Fixpoint rowPlan fees P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, rowStep fees P (f u) a p z h i v /\
      rowPlan fees P f (S u) l h i v b e w
 end.
Lemma plan_join fees P f u q n a p z d g v b e w :
 rowPlan fees P f u q a p z d g v -> rowPlan fees P f (u+q) n d g v b e w ->
 rowPlan fees P f u (q+n) a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z T Y.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r in Y. exact Y.
 - destruct T as (c & i & t & V & R).
   exists c,i,t. split;[exact V|]. apply (IH (S u) c i t R).
   replace (S u+q) with (u+S q) by lia. exact Y.
Qed.
End lin3e583_pass.

Module lin3e540_start.
Import lin3e525_depth lin3e529_join lin3e540_touch lin3e540_visit lin3e540_entry lin3e526_test lin3e525_tick lin3e223_place lin3e583_pass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma bills_plan line fees k Q q z w :
 @lin3h15_e525_depth.bills line k Q q z w -> forall b e,rowPlan fees (upperP k) (@lin3h15_e504_hist.due line k) Q q b e z b e w.
Proof.
 revert Q z. induction q as [|q IH];intros Q z F b e.
 - exact (conj eq_refl (conj eq_refl F)).
 - destruct F as (v & V & T). exists b,e,v.
   exact (conj (ascendAt fees _ _ b e z v V) (IH _ _ T b e)).
Qed.
Definition regular_schedule := bills_plan false regularFees.
End lin3e540_start.

Module lin3e570_quiet.
Import lin3e41_tow lin3e525_tick lin3e257_forget lin3e257_budget lin3e558_action lin3e558_quiet lin3e583_pass
 lin3e551_read lin3e569_track lin3e570_row lin3e569_scan lin3e41_cyc lin3e34_tr lin3e525_raw lin3e257_gate lin3e530_ledger lin3e503_direct.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* A quiet visit keeps the tail and uses only the next ledger and
   the price at its end. The two possible updates are place and merge. *)
Definition posted (next:nat->list Z) (v:fields) :=
 let '(m,G,a,b):=v in (next m,G,a,b).
Lemma quiet_step d r rs next m G a b t :
 let P:=dP d in let v:=(m,G,a,b) in let s:=posted next (localNext d r v) in
 phaseR v<>3 -> budgeted d r rs -> readyGap d (rs,G,a,b) ->
 (match a with Some _=>merge_test P (dD0 d) (outR d r m) | None=>True end) ->
 lastPaid P r rs=outR d r m ->
 newL P r rs=next (S m) -> removelast (newL P r rs)=next m ->
 goesUp P r (lvOf P (rs,G,a,b)::t) (lvOf P s::t) /\ readyGap d s.
Proof.
 intros P v s N B H F Y E D.
 unfold s,v,P in *. destruct a as [g|].
 - destruct b as [gf|];[contradiction|]. cbn [localNext posted] in F |- *.
   destruct H as [G0 H]. change (G=sixGap (dP d)) in G0. subst G.
   rewrite <-Y in F |- *. rewrite <-D.
   exact (rise_merge d r rs g t B (conj eq_refl H) F).
 - cbn [localNext posted]. rewrite <-Y,<-E. exact (rise_place d r rs G b t B H).
Qed.
(* The next ledger length is forced by the first slot. A place
   appends the price. A merge drops it from the rewritten ledger. *)
Lemma posted_ledger d r h G a b t :
 let rs:=rowList d r h in let x:=rowIn d r h in
 let next:=ledger (dlam d) (dkap d) r (S h) in
 let v:=localNext d x (h/2,G,a,b) in
 budgeted d x rs -> 2*(h/2)+spare a=h ->
 onLedger (dP d) (dlam d) (dkap d) r (S h) (lvOf (dP d) (posted next v)::t).
Proof.
 intros rs x next v B H. pose proof (proj1 (proj2 (proj1 B))) as L.
 pose proof (proj2 (lin3e544_head.budget_solid _ _ _ B)) as S0.
 unfold onLedger,v. destruct a as [g|];cbn [spare] in H.
 - replace (S h/2) with (h/2) by (apply (Nat.div_unique _ _ _ 1);lia).
   split.
   + rewrite <-(drop_ledger _ (dkap d) r L h (h/2) (dP d) ltac:(lia)). exact (drop_solid _ _ _ S0).
   + destruct b; (eexists _,_,_,t;split;[reflexivity|cbn [spare];lia]).
 - replace (S h/2) with (S (h/2)) by (apply (Nat.div_unique _ _ _ 0);lia).
   split.
   + rewrite <-(rewrite_ledger _ (dkap d) r L h (h/2) (dP d) ltac:(lia)). exact S0.
   + eexists _,_,_,t. split;[reflexivity|cbn [spare];lia].
Qed.
Lemma row_quiet d r h z :
 rowFund d r h -> present d r h z -> phaseR (visible z)<>3 ->
 exists w,goesUp (dP d) (rowIn d r h) z w /\ present d r (S h) w /\
   tl w=tl z /\ visible w=localNext d (rowIn d r h) (visible z).
Proof.
 intros [B F] A H. pose proof (proj1 (proj2 (proj1 B))) as L.
 destruct (proj1 A) as (_ & G & a & b & t & -> & E).
 pose proof (proj1 (price_position d r h L)) as J.
 pose proof (proj2 A) as Stock. apply read_stock in Stock. rewrite visible_row in H |- *.
 unfold rowList,ledger in H. rewrite map_length,seq_length in H.
 set (next:=ledger (dlam d) (dkap d) r (S h)).
 assert (M:h/2<=h) by (pose proof (Nat.Div0.mul_div_le h 2);lia).
 destruct (quiet_step d (rowIn d r h) (rowList d r h) next (h/2) G a b t H B Stock
   ltac:(destruct a;[rewrite J in F;exact F|exact I]) J
   (rewrite_ledger _ _ _ L h _ _ M) (drop_ledger _ _ _ L h _ _ M)) as [V W].
 eexists. split;[exact V|].
 split;[exact (conj (posted_ledger _ _ _ G a b t B E) (give_stock _ _ _ _ W))|].
 unfold rowList,ledger. rewrite map_length,seq_length.
 destruct (localNext _ _ _) as [[[j F0] u] v]. split;[reflexivity|].
 unfold posted,next. rewrite visible_row. unfold ledger. rewrite map_length,seq_length. reflexivity.
Qed.
Lemma phase_inc d r v :
 phaseR v<3 -> phaseR (localNext d r v)=S (phaseR v).
Proof. destruct v as [[[i G] [a|]] [b|]];cbn [phaseR];intros;try lia;reflexivity. Qed.
Fixpoint changes d (f:nat->Z) h n v :=
 match n with
 | 0=>v
 | S a=>changes d f (S h) a (localNext d (f h) v)
 end.
Definition advanceFields d r := changes d (rowIn d r).
Lemma quiet_exact fees d r h n z a p :
 (forall i,h<=i<h+n -> rowFund d r i) ->
 present d r h z -> phaseR (visible z)+n<=3 ->
 exists w,rowPlan fees (dP d) (rowIn d r) h n a p z a p w /\
 present d r (h+n) w /\ List.tl w=List.tl z /\ visible w=advanceFields d r h n (visible z).
Proof.
 revert h z. induction n as [|n IH];intros h z F P L.
 - exists z. rewrite !Nat.add_0_r. split;[repeat split|exact (conj P (conj eq_refl eq_refl))].
 - destruct (row_quiet d r h z (F h ltac:(lia)) P ltac:(lia))
     as (s & V & T & E & U).
   pose proof (phase_inc d (rowIn d r h) (visible z) ltac:(lia)) as Y. rewrite <-U in Y.
   destruct (IH (S h) s (fun i I=>F i ltac:(lia)) T ltac:(lia)) as (w & Path & End & G & Z0).
   exists w. split.
   + exists a,p,s. exact (conj (ascendAt fees _ _ _ _ _ _ V) Path).
   + replace (h+S n) with (S h+n) by lia. split;[exact End|]. split;[exact (eq_trans G E)|]. rewrite Z0,U. reflexivity.
Qed.
Definition slot3 d r h G := advanceFields d r h 3 (h/2,G,None,None).
Theorem row_three fees d r h G z a p :
 (forall u,h<=u<h+3 -> rowFund d r u) ->
 present d r h z -> visible z=(h/2,G,None,None) ->
 exists w,rowPlan fees (dP d) (rowIn d r) h 3 a p z a p w /\ present d r (h+3) w /\
   tl w=tl z /\ visible w=slot3 d r h G.
Proof.
 intros F A E. destruct (quiet_exact fees d r h 3 z a p F A ltac:(rewrite E;reflexivity)) as (w & W & J & T & V).
 rewrite E in V. exists w. exact (conj W (conj J (conj T V))).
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
 cbn [slot3 advanceFields changes]. rewrite three_slots. replace (h+3) with (S (S (S h))) by lia.
 unfold feeAt,savedAt,rowPrice. rewrite <-A,<-B,<-C. reflexivity.
Qed.
Lemma row_view d r h z G a b :
 present d r h z -> visible z=(h/2,G,a,b) ->
 z=lvOf (dP d) (rowList d r h,G,a,b)::tl z.
Proof.
 intros A E. destruct (proj1 A) as (_ & g & i & j & t & -> & H).
 rewrite visible_row in E. injection E as _ -> -> ->. reflexivity.
Qed.
Lemma row_slots_paid d r h : rowFund d r h ->
 scanned d (rowIn d r h) (rowList d r h).
Proof.
 intros [B M]. split;[exact B|]. split;[exact M|].
 destruct (price_position d r h (proj1 (proj2 (proj1 B)))) as [F J]. exact (eq_trans F (eq_sym J)).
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
Import lin3e34_tr lin3e41_tow lin3e525_tick lin3e544_head lin3e558_quiet lin3e569_track lin3e530_ledger.
(* At an even date the last write is consumed. The carry, the
   short exit and a later payment all reset this same pair of slots. *)
Lemma reset_slots d r h rs G t :
 let P:=dP d in let x:=rowIn d r h in
 h mod 2=0 -> rs=rowList d r h -> budgeted d x rs ->
 (B0of P (dM d)<=Z.of_N G)%Z ->
 emptySlots d r (S h) G (lvOf P (removelast (newL P x rs),G,None,None)::t) t.
Proof.
 intros P x E -> B H. pose proof (Nat.div_mod h 2 ltac:(lia)).
 pose proof (drop_solid _ _ _ (proj2 (budget_solid _ _ _ B))) as S0.
 assert (Half:S h/2=h/2) by (symmetry;apply (Nat.div_unique _ _ _ 1);lia).
 assert (J:removelast (newL P x (rowList d r h))=rowList d r (S h)).
 { unfold rowList. rewrite Half.
   exact (drop_ledger _ (dkap d) r (proj1 (proj2 (proj1 B))) h (h/2) P ltac:(lia)). }
 fold P in S0. rewrite J in S0 |- *. split.
 - split;[|apply give_stock;exact H]. split;[exact S0|].
   exists G,(@None N),(@None N),t. split;[reflexivity|]. cbn [spare]. lia.
 - split;[|reflexivity]. rewrite visible_row. unfold rowList,ledger. rewrite map_length,seq_length. reflexivity.
Qed.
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
End lin3e566_weight.

Module lin3e570_ready.
Import lin3e549_error lin3e566_stream.
(* The child starts with the amount actually sent at the first
   request. Every later amount advances by its own row update. *)
Definition childClock d r h := Nat.iter h (sendNext d) (rowSend d r 0).
Theorem stream_law d r h :
 (forall i,i<=h -> rowReady d r i) -> rowSend d r h=childClock d r h.
Proof.
 induction h as [|h IH];intro H;[reflexivity|].
 rewrite row_step by (apply H;lia). rewrite IH by (intros;apply H;lia). reflexivity.
Qed.
End lin3e570_ready.

Module lin3e560_gap.
Import lin3e229_hit lin3e230_cost lin3e288_reserve lin3e42_fast lin3e525_tick lin3e213_train lin3e299_loose lin3e20_zone lin3e274_return
 lin3e521_scale lin3e508_dist lin3e536_flow lin3e227_upper lin3e297_threshold lin3e297_interval lin3e297_saved lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque thirdGap.
Definition strongPrice z y := p4 (S z)<=Z.of_nat y<=80*p4 z.
(* Saving G loses at most 4^(C+1). The bill costs at most eight
   times that and covers the extra 4*a in the upper estimate for
   the saved gap. *)
Lemma saved_interval P x g a b G :
 let C:=Pnx P in let gf:=save P G a b in let u:=further P x g gf in
 RegA P -> (0<=a /\ 4*a<=4^Z.of_nat P) -> (0<=b /\ 4*b<=4^Z.of_nat P) ->
 lin3e526_child.route P x g ->
 Z.of_N G-9*p4 (S C)<=u<Z.of_N G /\ u<=thirdGap P gf.
Proof.
 intros C gf u R [A U] [B W] (H & V & _).
 pose proof (saved_bounds P G a b R A B W) as M. fold gf in M. rewrite p4plus in M.
 pose proof (lin3e274_return.next_scale P) as E.
 pose proof (bill_interval _ _ _ R H V) as F.
 pose proof (lin3e274_fee.bill_lower _ _ _ R V) as L.
 pose proof (quad_le P C ltac:(unfold C,Pnx;lia)) as Q.
 fold C in E,F,L. rewrite <-p4_eq in U. unfold u,further. lia.
Qed.
Definition seedBand C G :=
 64*p4 (S C)-2<=Z.of_N G /\ 8*Z.of_N G<=p4 (PEof C).
Lemma strong_band C z y :
 spacing C z -> (S C+2<=z)%nat -> strongPrice z y -> seedBand C (N.of_nat (y-2)).
Proof.
 intros [_ [S0 _]] L [Y B].
 pose proof (quad_le (S C+3) (S z) ltac:(lia)) as W.
 pose proof (quad_le _ _ S0) as O. rewrite p4plus in W,O.
 change (p4 3) with 64 in W. change (p4 5) with 1024 in O.
 pose proof (four_pos z). unfold seedBand. lia.
Qed.
Lemma narrow_return P x g a b G :
 let C:=Pnx P in let gf:=save P G a b in let u:=further P x g gf in
 RegA P -> (0<=a /\ 4*a<=4^Z.of_nat P) -> (0<=b /\ 4*b<=4^Z.of_nat P) ->
 lin3e526_child.route P x g -> seedBand C G ->
 0<=thirdGap P gf /\ narrowSeed C u /\ p4 C<=u-tollL C.
Proof.
 intros C gf u R A B L [Low High].
 pose proof (saved_interval P x g a b G R A B L) as M. fold gf u C in M.
 pose proof (toll_room C (proj2 (proj2 R))).
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))).
 pose proof (quad_le C (S C) ltac:(lia)). pose proof (four_pos (S C)).
 unfold narrowSeed. lia.
Qed.
End lin3e560_gap.

Module lin3e560_bank.
Import lin3e41_tow lin3e42_fast lin3e525_tick lin3e213_train lin3e288_class lin3e299_loose lin3e520_gaps lin3e34_tr lin3e558_quiet lin3e521_scale
 lin3e539_limit lin3e227_room lin3e558_action lin3e536_flow lin3e214_end lin3e537_cross lin3e560_gap lin3e216_room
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
Lemma seed_short C v : narrowSeed C v -> lin3e306_gap.short_gap C v.
Proof. intros [A B]. split;[exact A|]. lia. Qed.
Definition contactReady fees C p x v :=
 contactScale fees C p /\ strongPrice (dbHeight C p) (Z.to_nat (contactFee fees C p x v)).
Lemma regular_contact d r p v :
 let P:=dP d in
 RegA P -> spacing P p -> loneAdmission d r -> narrowSeed P v ->
 contactReady regularFees P p r v.
Proof.
 intros P R S0 A N. split;[exact S0|].
 destruct (contact_price d p r v R S0 A (seed_short _ _ N)) as [Low Hi].
 unfold strongPrice. cbn [contactFee regularFees]. unfold P. pose proof (four_pos (dbHeight (dP d) p)).
 pose proof (four_pos (S (dbHeight (dP d) p))). rewrite Z2Nat.id by lia. lia.
Qed.
End lin3e560_bank.

Module lin3e572_start.
Import lin3e540_visit lin3e20_zone lin3e536_flow lin3e539_limit lin3e41_tow lin3e42_fast lin3e537_cross lin3e520_gaps lin3e299_loose lin3e521_scale lin3e558_quiet
 lin3e583_pass lin3e560_gap lin3e560_bank lin3e570_row.
Local Open Scope nat_scope.
Definition singleton P v := [loose P v].
Lemma fresh_present d r y :
 stocked (dP d) (dM d) (fresh y) -> present d r 1 (fresh y).
Proof.
 intro H. split;[|exact H]. split;[constructor|].
 exists (N.of_nat (y-2)),(@None N),(@None N),(@nil lev). split;reflexivity.
Qed.
Theorem row_contact fees d r p v :
 let P:=dP d in let u:=contactHeight fees p in let y:=Z.to_nat (contactFee fees P p r v) in
 RegA P -> spacing P p -> loneAdmission d r -> narrowSeed P v -> contactReady fees P p r v ->
 rowPlan fees P (rowIn d r) 0 1 false u (singleton P v) true (dbHeight P u) (fresh y) /\
 present d r 1 (fresh y).
Proof.
 intros P u y R S0 A N [Scale Y]. split.
 - exists true,(dbHeight P u),(fresh y). split;[|repeat split].
   exact (contactAt fees P r [] [] P r v p (lin3e537_drive.final_drive d r v R A (seed_short _ _ N)) Scale).
 - apply fresh_present. exact (fresh_stock P (dM d) y _ R (lin3e288_class.max_width d (proj1 (proj1 A)))
     (proj1 (proj1 (db_scale _ _ S0))) (proj1 Y)).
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
End lin3e614_seed.

Module lin3e619_place.
Import lin3e41_tow lin3e525_tick lin3e537_cross lin3e261_birth lin3e614_seed lin3e34_tr lin3e41_cyc lin3e227_upper lin3e525_raw lin3e271_full
 lin3e619_balance.
Local Open Scope nat_scope.
Local Opaque tollL.
Definition pairRow P x y u : lst :=
 ([y],sixGap P,Some (train_cost P x y),Some (savedWord P x u)).
Definition readyPair P x y u := [lvOf P (pairRow P x y u)].
Theorem arm_pair d x y u :
 seedRoom d u -> loneAdmission d x -> budgeted d y [] ->
 goesUp (dP d) x (lin3e572_start.singleton (dP d) u) (merged (dP d) x u) /\
 goesUp (dP d) y (merged (dP d) x u) (readyPair (dP d) x y u) /\
 (4100<=train_cost (dP d) x y)%N.
Proof.
 intros Seed (A & M) B.
 destruct (rise_merge d x [] (Z.to_N (u-tollL (dP d))) [] A (paid_child d u Seed) M) as [First H].
 destruct (rise_place d y [] (ownS (dP d) x []) (Some (savedWord (dP d) x u)) [] B H) as (Step & _ & Big).
 exact (conj First (conj Step Big)).
Qed.
End lin3e619_place.

Module lin3e548_cut.
Import lin3e546_gate lin3e546_cut lin3e83_law lin3e547_product lin3e547_unit lin3e547_bounds lin3e35_kap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition firstOver k C := (forall q, q<C -> rootLimit k q) /\ ~rootLimit k C.
Theorem at_cut k C q : 4<=k -> firstOver k C -> (rootLimit k q <-> q<C).
Proof.
 intros K [A F]. split;[|exact (A q)].
 intro T. destruct (lt_dec q C);[assumption|].
 exfalso. exact (F (prior_limit k C q K ltac:(lia) T)).
Qed.
End lin3e548_cut.

Module lin3xw3_top.
Import lin3e641_seed lin3e565_seed.
Local Open Scope nat_scope.
(* With d rows above it, a row receives this many visits by the
   tenth visit at the top. The last paid index is one less. *)
Definition start d := 13*4^d-3.
Lemma start_age d : start d=S (bound_age d).
Proof.
 unfold start. pose proof (bound_exact d) as E.
 change 4%Z with (Z.of_nat 4) in E. rewrite <-Nat2Z.inj_pow in E. lia.
Qed.
Lemma start_S d : start (S d)=thirdDate (start d).
Proof. rewrite !start_age. unfold thirdDate. cbn [bound_age]. lia. Qed.
End lin3xw3_top.

Module lin3e550_first.
Import lin3e641_seed.
Local Open Scope nat_scope.
Lemma age_six k : 6<=k -> 204+16*(k-6)<=bound_age (k-4).
Proof.
 intro K. replace (k-4) with (S (S (k-6))) by lia.
 cbn [bound_age]. pose proof (age_floor (k-6)). lia.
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

Module lin3e583_lift.
Import lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e551_read lin3e583_pass lin3e561_cash lin3e274_return lin3e558_action
 lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e558_quiet lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e582_route lin3e582_flow
 lin3e583_pass.
Local Open Scope nat_scope.
Definition fourFund d r h :=
 (forall u,h<=u<h+4 -> rowFund d r u) /\
 route (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Definition lastPrices d r :=
 fourFund d r 3 /\ forall i,7<=i<10 -> rowFund d r i.
Definition routeGate d r h G :=
 fourFund d r h /\ (0<=thirdGap (dP d) (savedAt d r h G))%Z.
(* Three quiet visits prepare a single return for any child action. *)
Theorem four_rows fees d r h G z a p t :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 exists s B,rowPlan fees (dP d) (rowIn d r) h 3 a p z a p s /\
   carries (dP d) (rowIn d r (h+3)) s (sentAt d r h G) t B /\
   forall v,emptySlots d r (h+4) (keptAt d r h) (B v) v.
Proof.
 intros R H [[F L] B] (A & E & T).
 destruct (row_three fees d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (odd_slots d r h G H) in D. pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0. rewrite Z0 in W,J.
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q. pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (proj1 (price_position d r (h+3) M)) as P.
 pose proof (proj2 J) as O. apply read_stock in O. rewrite <-P in L.
 eexists _,_. split;[exact W|]. split.
 - unfold sentAt. rewrite <-P. exact (carry_row d _ _ _ _ t Q (proj2 O) L B).
 - intro v. replace (h+4) with (S (h+3)) by lia.
   unfold afterCarry,keptAt,lin3e565_pass.returnGap. rewrite <-P.
   assert (E2:(h+3) mod 2=0).
   { pose proof (Nat.div_mod h 2 ltac:(lia)). symmetry. apply (Nat.mod_unique _ _ (h/2+2));lia. }
   apply (reset_slots d r (h+3) _ _ _ E2 eq_refl (proj1 Q)).
   pose proof (return_reserve _ (dM d) _ _ R (max_width d (proj1 (proj1 Q)))
     (credited _ _ _ (proj1 Q)) (proj1 (proj2 L))) as [A0 B0]. lia.
Qed.
Theorem route_four fees d r h G z a p t b e v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 rowStep fees (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w,rowPlan fees (dP d) (rowIn d r) h 4 a p z b e w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V.
 destruct (four_rows fees d r h G z a p t R H F E) as (s & B & W & Frame & L).
 eexists. split;[|exact (L v)].
 apply (plan_join fees _ _ h 3 1 _ _ _ a p _ _ _ _ W).
 do 3 eexists. split;[exact (transfer_route Frame V)|].
 repeat split;reflexivity.
Qed.
End lin3e583_lift.

Module lin3e583_block.
Import lin3e565_seed lin3e41_tow lin3e42_fast lin3e288_class lin3e288_reserve lin3e566_weight lin3e566_stream lin3e570_row lin3e570_slots
 lin3e570_ready lin3e570_block lin3e566_core lin3e582_route lin3e583_lift lin3e549_fee.
Local Open Scope nat_scope.
Definition routePaid d r h := fourFund d r (localDate h).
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
 intros R A B. split;[exact B|]. destruct B as [F _].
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

Module lin3h50_lift.
Import lin3e537_drive lin3e20_zone lin3e41_tow lin3e42_fast lin3e34_tr lin3e525_tick lin3e526_scan lin3e521_scale lin3e558_action lin3e583_pass lin3e565_seed
 lin3e570_row lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_chain lin3e257_budget lin3e258_forecast lin3e281_clear lin3e280_gap lin3e540_visit
 lin3e526_child lin3e582_flow lin3e583_lift lin3e583_block lin3e583_pass.
Local Open Scope nat_scope.
Local Notation shortPath := lin3e526_stop.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Definition exitTok (P:nat) (r:Z) (j:nat) (z:list lev) (wf:N->list lev) : Prop :=
 exists d ds row ss, dP d=P /\ shortPath d ds row ss r /\ child_size (d::ds)=j /\
  z=zoneT (d::ds) (row::ss) [] /\ forall a, wf a=zoneT (d::ds) (cleared (d::ds) (row::ss) r a) [].

Lemma tok_top d r row :
 let P:=dP d in shortPath d [] row [] r ->
 exitTok P r (S (Pnx P)) [lvOf P row] (fun a=>[lvOf P (empty_row d r row a)]).
Proof.
 intros P T. exists d,(@nil ldat),row,(@nil lst).
 split;[reflexivity|]. split;[exact T|]. split;[reflexivity|]. split;[reflexivity|]. intro a. reflexivity.
Qed.

Lemma carry_exit {P r s x t B j wf} :
 carries P r s x t B -> exitTok (Pnx P) x j t wf -> exitTok P r j s (fun u=>B (wf u)).
Proof.
 intro Frame. destruct Frame as [d r rs G g gf z P s C].
 intros (f & ds & row & ss & D & S0 & Ej & Ez & Ew).
 exists d,(f::ds),s,(row::ss). split;[reflexivity|]. split;[exact (conj C (conj D S0))|].
 split;[exact Ej|]. split;[rewrite Ez;reflexivity|].
 intro a. rewrite (Ew a). reflexivity.
Qed.

Lemma frame_parent fees d r h z a p t :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) -> overRow d r h z t ->
 exists s B,rowPlan fees (dP d) (rowIn d r) (thirdDate h) 3 a p z a p s /\
   carries (dP d) (rowIn d r (thirdDate h+3)) s (childClock d r h) t B /\
   forall v,overRow d r (S h) (B v) v.
Proof.
 intros R F E. destruct (row_up d r h R F) as (Odd & Gate & Sent & Keep & Tick).
 destruct (four_rows fees d r _ _ z a p t R Odd Gate E) as (s & B & W & Pass & I0).
 rewrite Sent in Pass. exists s,B. split;[exact W|]. split;[exact Pass|].
 intro v. unfold overRow. rewrite Tick,<-Keep. exact (I0 v).
Qed.
End lin3h50_lift.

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
 lin3e558_quiet lin3e583_pass lin3e560_gap lin3e564_small lin3e570_row lin3e570_quiet lin3e570_slots lin3e572_short lin3e281_clear lin3e529_join
 lin3e582_route lin3e582_flow lin3e526_stop lin3e93_sweep lin3e551_read lin3e570_lift lin3e560_bank lin3e288_class.
Local Open Scope nat_scope.
Definition initialBill d r :=
 lin3e583_lift.fourFund d r 1 /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
(* The three turns before the short exit are independent of both
   the suffix and the amount returned by the contact. *)
Lemma short_row d r rs x g gf :
 let P:=dP d in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z ->
 shortPath d [] (rs,sixGap P,Some g,Some gf) [] r.
Proof.
 intros P U B <- F J R [A D].
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))).
Qed.
Lemma short_budget d row x :
 shortPath d [] row [] x -> budgeted d x (lin3e38_up.rsOf row).
Proof.
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
 intros (((B & _) & _) & _). exact B.
Qed.
Lemma short_slots d r h row a t :
 let P:=dP d in let w:=[lvOf P (empty_row d (rowIn d r h) row a)] in
 RegA P -> h mod 2=0 -> lin3e38_up.rsOf row=rowList d r h -> shortPath d [] row [] (rowIn d r h) ->
 2*P+8<=t -> (p4 t<=Z.of_N a)%Z -> emptySlots d r (S h) (a-2) w [].
Proof.
 intros P w R E L T H B. pose proof (short_budget _ _ _ T) as F.
 apply (reset_slots d r h _ _ [] E L F).
 pose proof (fresh_stock P (dM d) (N.to_nat a) (t-1) R (max_width d (proj1 F)) ltac:(lia)
   ltac:(replace (S (t-1)) with t by lia;lia)) as Fresh.
 change (B0of P (dM d)<=Z.of_N (N.of_nat (N.to_nat a-2)))%Z in Fresh. fold P. lia.
Qed.
Definition fourthRow d r y : lst :=
 (rowList d r 4,sixGap (dP d),Some (feeAt d r 1),Some (savedAt d r 1 (N.of_nat (y-2)))).
Lemma first_exit fees d r p y t :
 let P:=dP d in
 RegA P -> spacing P p -> initialBill d r ->
 strongPrice (dbHeight P p) y -> present d r 1 (fresh y) ->
 let row:=fourthRow d r y in
 rowPlan fees P (rowIn d r) 1 3 true t (fresh y) true t [lvOf P row] /\
   shortPath d [] row [] (rowIn d r 4).
Proof.
 intros P R S0 [[F L] B] Y A.
 assert (U:5<=P) by (pose proof (proj1 (proj1 R));lia).
 destruct (row_three fees d r 1 (N.of_nat (y-2)) (fresh y) true t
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
 rewrite Z0 in W. split;[exact W|].
 exact (short_row d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat (y-2))) U Q (proj1 (price_position d r 4 M)) C L B X).
Qed.
(* The actual payment, with the two cells consumed by the contact. *)
Definition paidToken v := N.of_nat (v+2).
End lin3e583_four.

Module lin3e572_nine.
Import lin3e20_zone lin3e297_threshold lin3e536_flow lin3e42_fast lin3e525_tick lin3e558_action lin3e572_start.
Local Open Scope nat_scope.
Lemma new_rise P v : RegA P -> (4100<=v-lin3e227_upper.tollL (Pnx P))%Z ->
 goesUp (Pnx P) v [] (singleton (Pnx P) v).
Proof.
 intros R B. pose proof (proj2 (costs_positive _ (proj2 (proj2 R)))).
 apply rise_top;[unfold Pnx;lia|lia|lia].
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
 lin3e529_rows lin3e233_mark lin3e526_child lin3e526_stop lin3e297_weight lin3e529_amount lin3e626_leaf lin3e422_light lin3e38_lvl lin3e276_stop
 lin3e552_max lin3e279_rows lin3e93_sweep lin3e237_value lin3e232_high lin3e233_middle lin3e233_train lin3e216_room lin3e366_drop.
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

(* A short row fixes both coordinates of the register. Its own bounds
   suffice to price the return before any surrounding rows are executed. *)
Lemma short_register d row r :
 let q:=S (Pnx (dP d)) in
 RegA (dP d) -> shortPath d [] row [] r ->
 middle q (leafReading [d] [row] r) /\ Z.of_nat (leafMass [d] [row] r)<=8*p4 q.
Proof.
 intros q R. destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
 intros [A [J H]]. split;[|exact (path_weight d r rs G g gf R A H)].
 set (P:=dP d) in *. set (x:=outR d r (length rs)) in *.
 change (middle q (stopValue P x g gf)).
 destruct H as [D W]. destruct A as (_ & _ & (C & _) & U).
 pose proof (high_region P _ J D) as T.
 pose proof (high_ceiling P _ C) as V.
 assert (Q:(5<=q)%nat) by (unfold q,Pnx;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as X. rewrite <-p4_eq in X.
 unfold stopValue,lin3e292_price.reading,middle,price3,pc3.
 fold P x q in T,V,W,U |- *.
 rewrite Z2N.id by exact U. rewrite fourS. clear - T V W Q X U. lia.
Qed.
Lemma return_price q p I B :
 scales3 q p -> middle q I -> Z.of_nat B<=8*p4 q ->
 strongPrice (sizeD q p) (Z.to_nat (returnD q p I B)).
Proof.
 intros L M H.
 destruct (train3_range q p I L M) as (_ & Lo & Hi).
 set (z:=sizeD q p).
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z,sizeD,z3;destruct L;lia)) as K. rewrite <-p4_eq in K.
 pose proof (mass_formula (S (S p))) as F.
 assert (A:(S (S p)<=z)%nat) by (unfold z,sizeD,z3;lia).
 pose proof (compare_p4 (S (S p)) z A).
 pose proof (compare_p4 q z ltac:(unfold z,sizeD,z3;lia)).
 assert (E:p4 z=64*p4 (z3 q p)).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p)). rewrite !fourS. lia. }
 unfold strongPrice,returnD,valueD. fold z. rewrite fourS,!Nat2Z.inj_add,Z2Nat.id;lia.
Qed.
End lin3e582_cap.

Module lin3e653_find.
Local Open Scope nat_scope.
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

(* The two origins share all earlier successes. If the next test
   must fail, only the result at the first origin's cutoff matters. *)
Definition nextCut d (paid:bool) := if paid then S d else d.
Lemma next_span d paid : d<=nextCut d paid<=S d.
Proof. destruct paid;cbn [nextCut];lia. Qed.
Lemma next_stop (P:nat->Prop) d paid :
 (forall i,i<d -> P i) -> ~P (S d) -> (paid=true <-> P d) ->
 (forall i,i<nextCut d paid -> P i) /\ ~P (nextCut d paid).
Proof.
 intros Before After At. destruct paid;cbn [nextCut].
 - split;[|exact After]. intros i I. destruct (Nat.eq_dec i d) as [->|N].
   + apply At. reflexivity.
   + apply Before. lia.
 - split;[exact Before|intro H;apply At in H;discriminate].
Qed.
End lin3e653_find.

Module lin3e668_law.
(* Calls are spaced four steps apart. The root budget suffices
   up to the required age, even at level four. *)
Import lin3e548_cut lin3e549_bounds lin3e550_scale lin3e641_seed.
Local Open Scope nat_scope.
Definition finalCall C := (C-12)/4.
Lemma final_bounds k C :
 let m:=finalCall C in 4<=k -> firstOver k C ->
 bound_age (k-4)<=m /\ callDate m<C<=callDate (S m).
Proof.
 intros m K F.
 pose proof (proj1 (at_cut k C _ K F)
   (safe_calls k (callDate (bound_age (k-4))) K ltac:(unfold callDate;lia))) as B.
 unfold m,finalCall,callDate in *.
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
   + rewrite J. intro L. pose proof (proj1 (root_bits k _ K) L). unfold pK in *. lia.
   + apply Z.leb_gt in J. intro L. apply (proj1 (full_limit k _)) in L. lia.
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
Import lin3h05_origin.
Lemma meter_formulaO o k q :
 lin3e308_gate.amount k (indexO o q) (countO o q)=
 lin3e308_gate.amount k (indexO o 0) (countO o 0)*lam2^Z.of_nat q.
Proof.
 unfold lin3e308_gate.amount,Yq,indexO,countO. rewrite !p2_pow.
 set (i:=(20-3*lin3e368_origin.origin o)%nat). set (t:=(3-lin3e368_origin.origin o)%nat).
 assert (P:0<=4*Z.of_nat i-6-8*Z.of_nat t) by (unfold i,t;destruct o;cbn;lia).
 rewrite !Nat.mul_0_r,!Nat.add_0_r.
 replace (Z.of_nat (2+(t+2*q)-2)) with (Z.of_nat t+2*Z.of_nat q) by lia.
 replace (Z.of_nat (2+t-2)) with (Z.of_nat t) by lia.
 replace (4*Z.of_nat (i+8*q)-6-8*(Z.of_nat t+2*Z.of_nat q))
   with (4*Z.of_nat i-6-8*Z.of_nat t+16*Z.of_nat q) by lia.
 change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)), !Z.pow_add_r by lia.
 rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
Lemma meter_formula k q :
 lin3e308_gate.amount k (20+8*q) (3+2*q)=Yq k 20 5*lam2^Z.of_nat q.
Proof. exact (meter_formulaO false k q). Qed.
Lemma gates_exactO o k q :
 (4<=k)%nat -> (first_dateO o k<=q+2)%nat ->
 (gates k (indexO o (q+2)) (countO o (q+2)) <->
   (160*1021*256*1021*(lin3e308_gate.amount k (indexO o 0) (countO o 0)*lam2^Z.of_nat (q+2)) <? 2^pK k)=true).
Proof.
 intros K L. rewrite (gates_test k _ _ ltac:(lia) (current_rangeO o k _ L)).
 rewrite meter_formulaO,Z.ltb_lt. reflexivity.
Qed.
Lemma gates_exact k q :
 (4<=k)%nat -> (first_date k<=q+2)%nat ->
 (gates k (20+8*(q+2)) (3+2*(q+2)) <-> turnsOK k q=true).
Proof. exact (gates_exactO false k q). Qed.
End lin3e699_guard.

Module lin3e641_cost.
Import lin3e27_geo lin3e302_pure lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e20_zone lin3e302_positive lin3e305_room lin3e305_transfer lin3e566_weight.
Local Open Scope Z_scope.
Local Opaque factor lamT.
(* The price of starting a child fits into twelve parent visits.
   Allowing a marked factor on every visit gives a factor of 4l. *)
Lemma child_start k i V :
 0<=V -> let l:=lamT i in
 childWeight (PL k (S i)) l V * row_scale k i <=
 (4*l)^12*V * row_scale k (S i).
Proof.
 intros B l. set (P:=PL k (S i)).
 change (factor P l*(muL l*(l^3*V))*(l*4^Z.of_nat P)<=
   (4*l)^12*V*(lamNext l*4^Z.of_nat (Pnx P))).
 pose proof (lamT_ge i) as L. fold l in L.
 rewrite quartic_size. set (x:=4^Z.of_nat P).
 assert (X:0<=x) by (unfold x;apply Z.pow_nonneg;lia).
 assert (T:8*lamNext l^3<=(4*l)^12).
 { replace (8*lamNext l^3) with ((2*lamNext l)^3) by ring.
   replace ((4*l)^12) with (((4*l)^4)^3) by ring.
   apply Z.pow_le_mono_l. unfold lamNext,muL. clear - L. nia. }
 rewrite <-Z.mul_assoc.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[|exact (proj2 (opening_band P l L))]|].
 - repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;unfold muL;lia.
 - fold x. replace (8*(2^16*x^3*muL l^3*lamNext l^2)*(muL l*(l^3*V)*(l*x))) with
   (8*lamNext l^3*V*(lamNext l*(2^16*x^4))) by (unfold lamNext;ring).
   apply Z.mul_le_mono_nonneg_r;[|apply Z.mul_le_mono_nonneg_r;assumption].
   apply Z.mul_nonneg_nonneg;[pose proof (lamNext_ge l L);lia|]. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
Qed.

Lemma price_transfer k i V t : 0<=V -> 0<=t ->
 let l:=lamT i in
 16*(4*l)^(4*t+12)*V<=row_scale k i ->
 16*(4*lamT (S i))^t*childWeight (PL k (S i)) l V<=row_scale k (S i).
Proof.
 intros B T l H. pose proof (lamT_ge i) as L. fold l in L.
 assert (Rate:0<=4*lamT (S i)<=(4*l)^4).
 { change (0<=4*lamNext l<=(4*l)^4). unfold lamNext,muL. nia. }
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos k i))).
 rewrite <-Z.mul_assoc. eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact (child_start k i V B)].
 - rewrite !Z.mul_assoc,(Z.mul_comm (row_scale k (S i))).
   apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos k (S i));lia|].
   eapply Z.le_trans;[|exact H]. apply Z.mul_le_mono_nonneg_r;[exact B|].
   rewrite Z.pow_add_r,Z.pow_mul_r,Z.mul_assoc by lia.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;exact Rate].
Qed.
End lin3e641_cost.

Module lin3e614_save.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e570_lift lin3e570_block
 lin3e572_short lin3e566_core lin3e583_lift lin3e583_block lin3e93_sweep lin3e213_train lin3e214_end
 lin3e216_room lin3e230_cost lin3e227_upper lin3e288_reserve lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque p4.
(* A payment of this size opens a new row at date nine. Both the
   ordinary exit and all three irregular suffixes satisfy the band. *)
Definition largeToken P a :=
 let C:=Pnx P in (p4 (C+C+7)<=Z.of_N a<=p4 (Pnx C)+2)%Z.
Definition largeEntry P u := (3072*p4 (P+P)<=u<=2*p4 (Pnx P))%Z.

(* The same estimate applies to the saved root payment and to
   a row inside the call stack. *)
Lemma large_saved P x g a b v :
 let C:=Pnx P in let gf:=save P (v-2) a b in let u:=further P x g gf in
 RegA P -> (0<=a /\ 4*a<=4^Z.of_nat P)%Z -> (0<=b /\ 4*b<=4^Z.of_nat P)%Z ->
 lin3e526_child.route P x g -> largeToken P v ->
 (0<=thirdGap P gf)%Z /\ (4100<=u-tollL C)%Z /\ largeEntry C u.
Proof.
 intros C gf u R A B L [Low High].
 pose proof (lin3e560_gap.saved_interval P x g a b (v-2)%N R A B L) as M.
 fold gf u C in M. fold C in Low,High.
 pose proof (lin3e299_loose.toll_room C (proj2 (proj2 R))).
 pose proof (compare_p4 (S C) (C+C) ltac:(unfold C,Pnx;lia)).
 pose proof (four_pos (C+C)).
 rewrite p4plus in Low. change (p4 7) with 16384%Z in Low.
 unfold largeEntry. lia.
Qed.

Lemma long_gate d r a :
 let P:=dP d in let C:=Pnx P in let G:=(a-2)%N in let u:=sentAt d r 5 G in
 RegA P -> routePaid d r 0 -> largeToken P a ->
 routeGate d r 5 G /\ (4100<=u-tollL C)%Z /\ largeEntry C u.
Proof.
 intros P C G u R [F L] T.
 destruct (large_saved P (rowPrice d r 8) (feeAt d r 5) _ _ a R
   (price_cap d r 5 (F 5 ltac:(unfold localDate;lia)))
   (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) L T) as (Low & Band).
 exact (conj (conj (conj F L) Low) Band).
Qed.
End lin3e614_save.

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
