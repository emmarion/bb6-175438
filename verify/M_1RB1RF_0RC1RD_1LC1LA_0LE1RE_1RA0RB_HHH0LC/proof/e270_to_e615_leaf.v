(* 35 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e112_to_e216_room e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift
 e237_to_xx0_contact e27_to_e38_up e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor
 e39_to_w48_pow e494_to_h10_route e495_to_e498_short e508_to_e510_size e516_to_e581_gate e53_to_e231_rear e540_to_e559_prefix e558_to_e583_call
 e772_bounds_to_bounds e83_to_e105_model.
From L3 Require e137_to_e293_walk lin3e16_child lin3e27_geo lin3e35_kap lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e565_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The date of call h+1: lin3e566_core.localDate (S h). *)
Definition thirdDate h := 5+4*S h.
End lin3e565_seed.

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
Theorem send_mass d r h :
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
 rewrite (send_mass _ _ _ B),step_core by exact L.
 unfold upMass,sendNext. rewrite vL_scG. fold (upMass d (rowSend d r h)).
 rewrite (send_mass _ _ _ H). unfold projected,nextCore. rewrite vL_T4G. ring.
Qed.
End lin3e566_stream.

Module lin3e566_core.
Import lin3e530_ledger lin3e39_link lin3e549_four.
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
 assert (H:(u=2*S j+1)%nat) by (unfold u,localDate,j;lia).
 assert (T:(u/2=S j)%nat) by (symmetry;apply (Nat.div_unique _ _ _ 1);lia).
 assert (D:(S u/2=S (S j))%nat) by (symmetry;apply (Nat.div_unique _ _ _ 0);lia).
 assert (E:(S (S u)/2=S (S j))%nat) by (symmetry;apply (Nat.div_unique _ _ _ 1);lia).
 assert (F:(S (S (S u))/2=S (S (S j)))%nat) by (symmetry;apply (Nat.div_unique _ _ _ 0);lia).
 unfold lastTerm. replace (u+3)%nat with (S (S (S u))) by lia. rewrite T,D,E,F.
 exact (conj A (conj B (conj C X))).
Qed.
End lin3e566_core.

Module lin3e561_cash.
Import lin3e41_tow lin3e525_tick.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid.
Lemma credited d r rs : budgeted d r rs -> 0<=lastPaid (dP d) r rs.
Proof.
 intros ((_ & _ & L & _) & T). exact (Z.le_trans _ _ _ L (proj1 (lin3e525_pass.tested_last T))).
Qed.
End lin3e561_cash.

Module lin3e570_row.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e558_quiet lin3e569_track.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid.
Definition rowIn d := inputAt (dlam d) (dkap d).
Definition rowList d r h := ledger (dlam d) (dkap d) r h (h/2).
Definition rowPrice d r h := passAt (dlam d) (dkap d) r h (h/2).
Definition rowFund d r h := budgeted d (rowIn d r h) (rowList d r h).
Definition present d r h z :=
 onLedger (dP d) (dlam d) (dkap d) r h z /\ stocked (dP d) (dM d) z.
Local Transparent lastPaid.
Lemma price_position d r h : (2<=dlam d)%Z ->
 lastPaid (dP d) (rowIn d r h) (rowList d r h)=rowPrice d r h.
Proof. intro L. apply last_ledger;[exact L|pose proof (Nat.Div0.mul_div_le h 2);lia]. Qed.
End lin3e570_row.

Module lin3e583_pass.
Import lin3e525_tick.
Local Open Scope nat_scope.
(* The rows climb q times without going beyond themselves. *)
Fixpoint climbs P (f:nat->Z) u q z w : Prop :=
 match q with
 | 0=>z=w
 | S l=>exists v,goesUp P (f u) z v /\ climbs P f (S u) l v w
 end.
Lemma climbs_join P f u q n z v w :
 climbs P f u q z v -> climbs P f (u+q) n v w -> climbs P f u (q+n) z w.
Proof.
 revert u z. induction q as [|q IH];intros u z T Y.
 - destruct T. rewrite Nat.add_0_r in Y. exact Y.
 - destruct T as (t & V & R). exists t. split;[exact V|]. apply (IH (S u) t R).
   replace (S u+q) with (u+S q) by lia. exact Y.
Qed.
End lin3e583_pass.

Module lin3e570_quiet.
Import lin3e41_tow lin3e525_tick lin3e257_budget lin3e558_quiet lin3e583_pass lin3e551_read lin3e569_track lin3e570_row lin3e34_tr lin3e530_ledger.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* A visit moves the ledger one date on and changes the parity of the slot. *)
Lemma next_ledger d r h G a c b t :
 let rs:=rowList d r h in let x:=rowIn d r h in
 LvD d -> shortScan (dP d) (dlo d) x rs -> 2*(h/2)+spare a=h -> spare a+spare c=1 ->
 onLedger (dP d) (dlam d) (dkap d) r (S h) (lvOf (dP d) (nextList (dP d) x rs a,G,c,b)::t).
Proof.
 intros rs x D B H C. pose proof (proj1 (proj2 D)) as L.
 pose proof (lin3e544_head.short_solid _ _ _ _ B) as S0.
 unfold onLedger. destruct a as [g|];cbn [spare nextList] in *.
 - replace (S h/2) with (h/2) by (apply (Nat.div_unique _ _ _ 1);lia).
   rewrite <-(drop_ledger _ (dkap d) r L h (h/2) (dP d) ltac:(lia)).
   split;[exact (drop_solid _ _ _ S0)|]. exists G,c,b,t. split;[reflexivity|lia].
 - replace (S h/2) with (S (h/2)) by (apply (Nat.div_unique _ _ _ 0);lia).
   rewrite <-(rewrite_ledger _ (dkap d) r L h (h/2) (dP d) ltac:(lia)).
   split;[exact S0|]. exists G,c,b,t. split;[reflexivity|lia].
Qed.
(* A quiet visit keeps the tail and takes the slot one step on. *)
Lemma row_quiet d r h z :
 rowFund d r h -> present d r h z -> phaseR (visible z)<>3 ->
 exists w,goesUp (dP d) (rowIn d r h) z w /\ present d r (S h) w /\
   tl w=tl z /\ visible w=nextSlot (dP d) (rowPrice d r h) (visible z).
Proof.
 intros B A H. pose proof (proj2 A) as Stock.
 destruct (proj1 A) as (_ & G & a & b & t & -> & E).
 apply read_stock in Stock. rewrite visible_row in H |- *.
 destruct (paid_room d _ _ G a b B Stock ltac:(destruct a,b;cbn in H;congruence)) as [Room Next].
 eexists. split;[exact (row_step _ _ _ _ G a b t (paid_short _ _ _ B) Room)|].
 split;[split;[|exact (give_stock _ _ _ _ Next)]|].
 - destruct a,b;(apply next_ledger;[exact (proj1 B)|exact (paid_short _ _ _ B)|exact E|reflexivity]).
 - split;[reflexivity|]. rewrite visible_visit,price_position by exact (proj1 (proj2 (proj1 B))). reflexivity.
Qed.
(* The slot n visits after the date h, from the prices of the row. *)
Fixpoint advanceFields d r h n v :=
 match n with
 | 0=>v
 | S a=>nextSlot (dP d) (rowPrice d r (a+h)) (advanceFields d r h a v)
 end.
Lemma phase_inc d r h n v :
 phaseR v+n<=3 -> phaseR (advanceFields d r h n v)=phaseR v+n.
Proof.
 induction n as [|n IH];cbn [advanceFields];intro H;[lia|]. specialize (IH ltac:(lia)).
 destruct (advanceFields d r h n v) as [[G [a|]] [b|]];cbn [phaseR nextSlot] in *;lia.
Qed.
Lemma quiet_exact d r h n z :
 (forall i,h<=i<h+n -> rowFund d r i) ->
 present d r h z -> phaseR (visible z)+n<=3 ->
 exists w,climbs (dP d) (rowIn d r) h n z w /\
 present d r (h+n) w /\ List.tl w=List.tl z /\ visible w=advanceFields d r h n (visible z).
Proof.
 induction n as [|n IH];intros F P L.
 - exists z. rewrite Nat.add_0_r. split;[reflexivity|exact (conj P (conj eq_refl eq_refl))].
 - destruct (IH (fun i I=>F i ltac:(lia)) P ltac:(lia)) as (s & Path & Q & T & V).
   destruct (row_quiet d r (h+n) s (F (h+n) ltac:(lia)) Q ltac:(rewrite V,phase_inc by lia;lia)) as (w & Up & End & G & E).
   exists w. replace (h+S n) with (S (h+n)) by lia. split.
   + replace (S n) with (n+1) by lia. apply (climbs_join _ _ h n 1 _ s _ Path).
     exists w. split;[exact Up|reflexivity].
   + split;[exact End|]. split;[exact (eq_trans G T)|]. rewrite E,V,(Nat.add_comm h n). reflexivity.
Qed.
End lin3e570_quiet.

Module lin3e570_slots.
Import lin3e41_tow lin3e271_full lin3e288_reserve lin3e525_tick lin3e34_tr lin3e551_read lin3e583_pass
 lin3e570_row lin3e570_quiet.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque train_cost save.
Definition feeAt d r h := train_cost (dP d) (rowPrice d r (S h)) (rowPrice d r (S (S h))).
Definition savedAt d r h G := save (dP d) G (rowPrice d r h) (rowPrice d r (S h)).
Definition sentAt d r h G :=
 further (dP d) (rowPrice d r (h+3)) (feeAt d r h) (savedAt d r h G).
Definition keptAt d r h := returnGap (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Theorem row_three d r h G z :
 (forall u,h<=u<h+3 -> rowFund d r u) ->
 present d r h z -> visible z=(G,None,None) ->
 exists w,climbs (dP d) (rowIn d r) h 3 z w /\ present d r (h+3) w /\
   tl w=tl z /\ visible w=(sixGap (dP d),Some (feeAt d r h),Some (savedAt d r h G)).
Proof.
 intros F A E. destruct (quiet_exact d r h 3 z F A ltac:(rewrite E;reflexivity)) as (w & W & J & T & V).
 rewrite E in V. exists w. exact (conj W (conj J (conj T V))).
Qed.
Lemma row_view d r h z G a b :
 present d r h z -> visible z=(G,a,b) ->
 z=lvOf (dP d) (rowList d r h,G,a,b)::tl z.
Proof.
 intros A E. destruct (proj1 A) as (_ & g & i & j & t & -> & H).
 rewrite visible_row in E. injection E as -> -> ->. reflexivity.
Qed.
End lin3e570_slots.

Module lin3e570_block.
Import lin3e41_tow lin3e549_fee lin3e39_link lin3e552_max lin3e566_core lin3e566_stream lin3e570_row lin3e570_slots lin3e561_cash.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma price_bounds d r h : rowFund d r h -> (0<=rowPrice d r h<=dM d)%Z.
Proof.
 intro B. rewrite <-(price_position d r h (proj1 (proj2 (proj1 B)))).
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
Import lin3e551_read lin3e570_row lin3e570_quiet.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition emptySlots d r h G z t :=
 present d r h z /\ visible z=(G,None,None) /\ tl z=t.
Import lin3e34_tr lin3e41_tow lin3e525_tick lin3e558_quiet lin3e569_track.
(* At an even date the last write is consumed. The carry, the
   short exit and a later payment all reset this same pair of slots. *)
Lemma reset_slots d r h rs G t :
 let P:=dP d in let x:=rowIn d r h in
 h mod 2=0 -> rs=rowList d r h -> LvD d -> shortScan P (dlo d) x rs ->
 (B0of P (dM d)<=Z.of_N G)%Z ->
 emptySlots d r (S h) G (lvOf P (removelast (newL P x rs),G,None,None)::t) t.
Proof.
 intros P x E -> D B H. split;[split|exact (conj (visible_row _ _ _ _ _ _) eq_refl)].
 - apply (next_ledger d r h G (Some 0%N) None None t D B);[pose proof (Nat.div_mod h 2 ltac:(lia));cbn [spare];lia|reflexivity].
 - apply give_stock. exact H.
Qed.
End lin3e570_lift.

Module lin3e570_chain.
Import lin3e565_seed lin3e566_stream lin3e570_lift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition overRow d r h z t :=
 emptySlots d r (thirdDate h) (rowGap d r h) z t.
End lin3e570_chain.

Module lin3e566_weight.
Import lin3e523_paid lin3e524_update lin3e530_ledger lin3e41_tow lin3e27_geo lin3e302_pure lin3e549_weight lin3e549_error lin3e549_field
 lin3e566_stream.
Local Open Scope Z_scope.
Definition childWeight P l V := factor P l*(muL l*(l^3*V)).
Lemma start_mass d r : rowReady d r 0 ->
 upMass d (rowSend d r 0)=childWeight (dP d) (dlam d) (vL (dlam d) (dkap d) r).
Proof.
 intro H. rewrite (send_mass _ _ _ H).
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
Import lin3e230_cost lin3e288_reserve lin3e42_fast lin3e525_tick lin3e20_zone lin3e508_dist lin3e297_interval lin3e297_saved lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque thirdGap.
(* Saving G loses at most 4^(C+1). The bill costs at most eight
   times that and covers the extra 4*a in the upper estimate for
   the saved gap. *)
Lemma saved_interval P x g a b G :
 let C:=Pnx P in let gf:=save P G a b in let u:=further P x g gf in
 RegA P -> (0<=a /\ 4*a<=4^Z.of_nat P) -> (0<=b /\ 4*b<=4^Z.of_nat P) ->
 lin3e526_child.route P x g ->
 Z.of_N G-9*p4 (S C)<=u<Z.of_N G /\ u<=thirdGap P gf.
Proof.
 intros C gf u R [A U] [B W] (H & V).
 pose proof (saved_bounds P G a b R A B W) as M. fold gf in M. rewrite p4plus in M.
 pose proof (lin3e274_return.next_scale P) as E.
 pose proof (bill_interval _ _ _ R (Z.le_trans 0 3 _ ltac:(lia) H) V) as F.
 pose proof (lin3e274_fee.bill_lower _ _ _ R V) as L.
 pose proof (quad_le P C ltac:(unfold C,Pnx;lia)) as Q.
 fold C in E,F,L. rewrite <-p4_eq in U. unfold u,further. lia.
Qed.
End lin3e560_gap.

Module lin3e560_bank.
Import lin3e42_fast lin3e525_tick lin3e34_tr lin3e558_quiet lin3e227_room lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fresh_stock P M y e :
 RegA P -> (4*M<=4^Z.of_nat P)%Z -> 2*P+7<=e ->
 (p4 e<=Z.of_nat y)%Z ->
 stocked P M (lin3e520_gaps.fresh y).
Proof.
 intros R A E Y.
 change (B0of P M<=Z.of_N (N.of_nat (y-2)))%Z.
 apply large_B0;[exact R|exact A|].
 pose proof (compare_p4 (P+P+7) e ltac:(lia)) as D.
 rewrite !p4plus in D. change (p4 7) with 16384%Z in D.
 pose proof (four_pos P). nia.
Qed.
End lin3e560_bank.

Module lin3e572_start.
Import lin3e20_zone lin3e41_tow lin3e525_tick lin3e520_gaps lin3e299_loose lin3e558_quiet lin3e570_row.
Local Open Scope nat_scope.
Definition singleton P v := [loose P v].
Lemma fresh_present d r y :
 stocked (dP d) (dM d) (fresh y) -> present d r 1 (fresh y).
Proof.
 intro H. split;[|exact H]. split;[constructor|].
 exists (N.of_nat (y-2)),(@None N),(@None N),(@nil lev). split;reflexivity.
Qed.
End lin3e572_start.

Module lin3e614_seed.
Import lin3e227_upper lin3e525_tick lin3e261_birth lin3e34_tr.
Local Open Scope nat_scope.
Definition merged P x u :=
 [lvOf P (visitSlot P x [] (sixGap P) (Some (Z.to_N (u-tollL P))) None)].
Lemma paid_child d u :
 seedRoom d u -> readyGap d (seedRow d u).
Proof.
 intros [_ H]. split;[reflexivity|].
 lia.
Qed.
End lin3e614_seed.

Module lin3e619_place.
Import lin3e41_tow lin3e288_reserve lin3e525_tick lin3e261_birth lin3e614_seed lin3e34_tr lin3e227_upper lin3e271_full.
Local Open Scope nat_scope.
Local Opaque tollL.
Definition savedWord P x u := word P (Z.to_N (u-tollL P)) x.
Definition pairRow P x y u : lst :=
 ([y],sixGap P,Some (train_cost P x y),Some (savedWord P x u)).
Definition readyPair P x y u := [lvOf P (pairRow P x y u)].
Theorem arm_pair d x y u :
 seedRoom d u -> budgeted d x [] -> budgeted d y [] ->
 goesUp (dP d) x (lin3e572_start.singleton (dP d) u) (merged (dP d) x u) /\
 goesUp (dP d) y (merged (dP d) x u) (readyPair (dP d) x y u) /\
 (4^Z.of_nat (dP d)<=Z.of_N (train_cost (dP d) x y))%Z.
Proof.
 intros Seed A B.
 destruct (paid_room d x [] _ (Some (Z.to_N (u-tollL (dP d)))) None A (paid_child d u Seed) (fun _=>eq_refl)) as [Room H].
 destruct (paid_room d y [] (middleFee (dP d) x) None (Some (savedWord (dP d) x u)) B H (fun E=>False_ind _ (E eq_refl))) as (Wide & _ & Big).
 exact (conj (row_step _ _ x [] _ _ None [] (paid_short _ _ _ A) Room)
   (conj (row_step _ _ y [] _ None _ [] (paid_short _ _ _ B) Wide) Big)).
Qed.
End lin3e619_place.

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
Import lin3e288_class lin3e525_tick lin3e583_pass lin3e558_action lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e558_quiet lin3e570_row
 lin3e570_slots lin3e570_lift lin3e526_child lin3e583_pass.
Local Open Scope nat_scope.
Definition fourFund d r h :=
 (forall u,h<=u<h+4 -> rowFund d r u) /\
 route (dP d) (rowPrice d r (h+3)) (feeAt d r h).
(* The visit h+3 makes the call. Its price may be above the ceiling: up to
   15 A=352 X the child is sent whole, and the gap that comes back pays for
   the next three visits. *)
Definition fourCalls d r h := let P:=dP d in let x:=rowPrice d r (h+3) in
 (forall u,h<=u<h+3 -> rowFund d r u) /\ shortScan P (dlo d) (rowIn d r (h+3)) (rowList d r (h+3)) /\
 (15*lin3e772_index.chargeAt P x<=352*4^Z.of_nat P)%Z /\ slotReady P x (feeAt d r h) /\ lin3e288_reserve.rich P (keptAt d r h).
Lemma four_calls d r h : RegA (dP d) -> fourFund d r h -> fourCalls d r h.
Proof.
 intros R [F [L U]]. pose proof (F (h+3) ltac:(lia)) as Q.
 destruct (lin3e570_block.price_bounds _ _ _ Q) as (Q0 & Q1). pose proof (proj2 (proj2 (proj2 (proj2 (proj1 Q))))) as Cap. pose proof (Z.pow_nonneg 4 (Z.of_nat (dP d))).
 split;[intros u I;apply F;lia|]. split;[exact (paid_short _ _ _ Q)|]. split;[unfold lin3e772_index.chargeAt;lia|].
 split;[unfold slotReady;pose proof (Z.pow_nonneg 4 (Z.of_nat (2*S (dP d)+2)));lia|exact (lin3e288_reserve.rich_return _ _ _ R Q0 U)].
Qed.
Definition lastPrices d r :=
 fourFund d r 3 /\ forall i,7<=i<10 -> rowFund d r i.
Definition routeGate d r h G :=
 fourCalls d r h /\ childRoom (dP d) (savedAt d r h G).
(* Three quiet visits prepare a single return for any child action. *)
Theorem four_rows d r h G z t :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 exists s B,climbs (dP d) (rowIn d r) h 3 z s /\
   carries (dP d) (rowIn d r (h+3)) s (sentAt d r h G) t B /\
   forall v,emptySlots d r (h+4) (keptAt d r h) (B v) v.
Proof.
 intros R H [(F & Scan & Ch & L & Back) B] (A & E & T).
 destruct (row_three d r h G z F A E) as (s & W & J & Y & D).
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0. rewrite Z0 in W,J.
 pose proof (proj1 (F h ltac:(lia))) as Q. pose proof (price_position d r (h+3) (proj1 (proj2 Q))) as P.
 pose proof (proj2 J) as O. apply read_stock in O. rewrite <-P in L,Ch.
 eexists _,_. split;[exact W|]. split.
 - unfold sentAt. rewrite <-P. exact (prepared d _ _ _ _ t (conj Scan (conj Ch (conj (proj2 O) (conj L B))))).
 - intro v. replace (h+4) with (S (h+3)) by lia.
   assert (E2:(h+3) mod 2=0).
   { pose proof (Nat.div_mod h 2 ltac:(lia)). symmetry. apply (Nat.mod_unique _ _ (h/2+2));lia. }
   unfold keptAt in Back|-*. rewrite <-P in Back|-*. apply (reset_slots d r (h+3) _ _ _ E2 eq_refl Q Scan).
   apply (lin3e227_room.large_B0 _ _ _ R (max_width d Q)). unfold lin3e288_reserve.rich in Back. pose proof (lin3e93_sweep.four_pos (dP d)). nia.
Qed.
Theorem route_four d r h G z t v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 goesUp (Pnx (dP d)) (sentAt d r h G) t v ->
 exists w,climbs (dP d) (rowIn d r) h 4 z w /\ emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V.
 destruct (four_rows d r h G z t R H F E) as (s & B & W & Frame & L).
 eexists. split;[|exact (L v)].
 apply (climbs_join _ _ h 3 1 _ _ _ W).
 eexists. split;[exact (lin3e673_carry.parent_up Frame V)|reflexivity].
Qed.
End lin3e583_lift.

Module lin3e583_block.
Import lin3e565_seed lin3e41_tow lin3e42_fast lin3e288_class lin3e288_reserve lin3e566_stream lin3e570_slots lin3e570_ready lin3e570_block
 lin3e566_core lin3e583_lift lin3e549_fee.
Local Open Scope nat_scope.
Definition routePaid d r h := fourCalls d r (localDate h).
Lemma route_lv d r h : routePaid d r h -> LvD d.
Proof.
 intros [F _]. exact (proj1 (F (localDate h) ltac:(lia))).
Qed.
Lemma route_prices d r h :
 routePaid d r h -> payable4 d (rowCore d r h).
Proof.
 intro A. destruct (row_diagonal d r h (proj1 (proj2 (route_lv _ _ _ A)))) as (B & C & D & E).
 destruct A as (F & Scan & _). pose proof (lin3e525_tick.short_floor _ _ _ _ Scan) as Last. rewrite lin3e570_row.price_position in Last by exact (proj1 (proj2 (proj1 (F (localDate h) ltac:(lia))))).
 unfold payable4. cbv zeta. rewrite <-B,<-C,<-D,<-E.
 exact (conj (proj1 (price_bounds d r (localDate h) (F (localDate h) ltac:(lia))))
   (conj (price_bounds d r (S (localDate h)) (F (S (localDate h)) ltac:(lia)))
   (conj (proj1 (price_bounds d r (S (S (localDate h))) (F (S (S (localDate h))) ltac:(lia))))
         Last))).
Qed.
Lemma route_rich d r h :
 routePaid d r h -> rich (dP d) (rowGap d r h).
Proof.
 intro A. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ A))). exact (proj2 (proj2 (proj2 (proj2 A)))).
Qed.
Lemma route_ready d r h :
 RegA (dP d) -> routePaid d r h -> routePaid d r (S h) -> rowReady d r h.
Proof.
 intros R A B. pose proof (route_lv _ _ _ A) as D.
 split;[exact D|]. split;[exact R|]. split;[exact (route_prices _ _ _ A)|].
 rewrite <-step_core by exact (proj1 (proj2 D)).
 exact (conj (route_prices _ _ _ B) (route_rich _ _ _ A)).
Qed.
Lemma route_gate d r h :
 RegA (dP d) -> routePaid d r h -> routePaid d r (S h) ->
 routeGate d r (thirdDate h) (rowGap d r h).
Proof.
 intros R A B. split;[exact B|]. destruct B as [F _]. change (localDate (S h)) with (thirdDate h) in F.
 apply rich_gap;[exact R|exact (route_rich _ _ _ A)| |].
 - exact (proj1 (price_bounds d r (thirdDate h) (F (thirdDate h) ltac:(lia)))).
 - pose proof (proj2 (price_bounds d r (S (thirdDate h)) (F (S (thirdDate h)) ltac:(lia)))).
   pose proof (max_width _ (route_lv _ _ _ A)). lia.
Qed.
Local Strategy -100 [rowSend].
Lemma route_sent d r h :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 sentAt d r (thirdDate h) (rowGap d r h)=childClock d r h.
Proof.
 intros R A. rewrite (sent_gap d r (S h)) by exact (proj1 (proj2 (route_lv _ _ _ (A h ltac:(lia))))).
 apply stream_law. intros i I. exact (route_ready _ _ _ R (A i ltac:(lia)) (A (S i) ltac:(lia))).
Qed.
(** from row h to row h+1: the date is odd, the gate is open, the child's clock is what is sent, the gap kept is that of the next row *)
Lemma row_up d r h : RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 thirdDate h mod 2=1 /\ routeGate d r (thirdDate h) (rowGap d r h) /\ sentAt d r (thirdDate h) (rowGap d r h)=childClock d r h /\
 keptAt d r (thirdDate h)=rowGap d r (S h) /\ thirdDate (S h)=thirdDate h+4.
Proof.
 intros R F.
 split;[unfold thirdDate;symmetry;apply (Nat.mod_unique _ _ (4+2*h));lia|]. split;[exact (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia)))|].
 split;[exact (route_sent d r h R F)|]. split;[exact (kept_gap d r (S h) (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))))|unfold thirdDate;lia].
Qed.
End lin3e583_block.

Module lin3h50_lift.
Import lin3e41_tow lin3e42_fast lin3e525_tick lin3e558_action lin3e583_pass lin3e565_seed lin3e570_row lin3e570_ready lin3e570_chain lin3e583_lift
 lin3e583_block lin3e583_pass.
Local Open Scope nat_scope.
Lemma frame_parent d r h z t :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) -> overRow d r h z t ->
 exists s B,climbs (dP d) (rowIn d r) (thirdDate h) 3 z s /\
   carries (dP d) (rowIn d r (thirdDate h+3)) s (childClock d r h) t B /\
   forall v,overRow d r (S h) (B v) v.
Proof.
 intros R F E. destruct (row_up d r h R F) as (Odd & Gate & Sent & Keep & Tick).
 destruct (four_rows d r _ _ z t R Odd Gate E) as (s & B & W & Pass & I0).
 rewrite Sent in Pass. exists s,B. split;[exact W|]. split;[exact Pass|].
 intro v. unfold overRow. rewrite Tick,<-Keep. exact (I0 v).
Qed.
End lin3h50_lift.

Module lin3e564_small.
Import lin3e230_cost lin3e288_reserve lin3e42_fast lin3e20_zone lin3e508_dist lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque thirdGap.
(* A register that holds between 4^e and 80 * 4^e fills the first gap of a row of width P,
   for every height e from 2P+7 to 4P+5. The root and the rows above it start alike. *)
Lemma start_gap P e y a b :
 let A:=thirdGap P (save P (N.of_nat (y-2)) a b) in
 RegA P -> 2*P+7<=e -> e+3<=Pnx P -> (p4 e<=Z.of_nat y<=80*p4 e)%Z ->
 (0<=a<=4^Z.of_nat P)%Z -> (0<=b /\ 4*b<=4^Z.of_nat P)%Z ->
 (4*Z.of_nat (S (Pnx P))<=A /\ 2*A<p4 (S (Pnx P)))%Z.
Proof.
 intros A R H T [Y U] [L D] [B E].
 pose proof (lin3e297_saved.saved_bounds P (N.of_nat (y-2)) a b R L B E) as M.
 pose proof (quad_le (P+P+7) e ltac:(lia)) as X. rewrite p4plus in X. change (p4 7) with 16384%Z in X.
 pose proof (quad_le P e ltac:(lia)) as W. rewrite <-p4_eq in D.
 pose proof (quad_le (e+4) (S (Pnx P)) ltac:(lia)) as Q. rewrite p4plus in Q. change (p4 4) with 256%Z in Q.
 pose proof (four_pos (P+P)). pose proof (four_pos e). fold A in M.
 pose proof (e137_to_e293_walk.lin3e137_cnt.pow4_lin (P+P)) as N. rewrite <-p4_eq in N. assert (N1:Pnx P=4*P+8) by (clear;unfold Pnx;lia). clear - M X W Q Y U L D H0 H1 N N1. lia.
Qed.
End lin3e564_small.

Module lin3e572_short.
Import lin3e41_tow lin3e288_class lin3e570_row lin3e570_block.
Local Open Scope nat_scope.
Lemma price_cap d r h : rowFund d r h ->
 (0<=rowPrice d r h /\ 4*rowPrice d r h<=4^Z.of_nat (dP d))%Z.
Proof.
 intro A. pose proof (price_bounds d r h A). pose proof (max_width _ (proj1 A)). lia.
Qed.
End lin3e572_short.

Module lin3e583_four.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e525_tick lin3e520_gaps lin3e558_quiet lin3e583_pass
 lin3e564_small lin3e570_row lin3e570_slots lin3e572_short lin3e281_clear lin3e526_child lin3e526_stop lin3e93_sweep lin3e570_lift lin3e560_bank
 lin3e288_class.
Local Open Scope nat_scope.
Definition initialBill d r :=
 lin3e583_lift.fourFund d r 1 /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
(* The three turns before the short exit are independent of both
   the suffix and the amount returned by the contact. *)
Lemma short_row d r rs x g gf :
 let P:=dP d in
 budgeted d r rs -> lastPaid P r rs=x -> (4^Z.of_nat P<=Z.of_N g)%Z -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (4*Z.of_nat (S (Pnx P))<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z ->
 shortPath d (rs,sixGap P,Some g,Some gf) r.
Proof.
 intros P B <- F J R [A D].
 exact (conj eq_refl (conj B (conj (paid_ready d r rs g gf B F J A) (conj R D)))).
Qed.
Lemma short_budget d row x :
 shortPath d row x -> budgeted d x (lin3e38_up.rsOf row).
Proof.
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
 intros (_ & B & _). exact B.
Qed.
Lemma short_slots d r h row a t :
 let P:=dP d in let w:=[lvOf P (empty_row d (rowIn d r h) row a)] in
 RegA P -> h mod 2=0 -> lin3e38_up.rsOf row=rowList d r h -> shortPath d row (rowIn d r h) ->
 2*P+8<=t -> (p4 t<=Z.of_N a)%Z -> emptySlots d r (S h) (a-2) w [].
Proof.
 intros P w R E L T H B. pose proof (short_budget _ _ _ T) as F.
 apply (reset_slots d r h _ _ [] E L (proj1 F) (paid_short _ _ _ F)).
 pose proof (fresh_stock P (dM d) (N.to_nat a) t R (max_width d (proj1 F)) ltac:(lia) ltac:(lia)) as Fresh.
 change (B0of P (dM d)<=Z.of_N (N.of_nat (N.to_nat a-2)))%Z in Fresh. fold P. lia.
Qed.
Definition fourthRow d r y : lst :=
 (rowList d r 4,sixGap (dP d),Some (feeAt d r 1),Some (savedAt d r 1 (N.of_nat (y-2)))).
Lemma first_exit d r e y :
 let P:=dP d in
 RegA P -> initialBill d r -> 2*P+7<=e -> e+3<=Pnx P -> (p4 e<=Z.of_nat y<=80*p4 e)%Z ->
 let row:=fourthRow d r y in
 climbs P (rowIn d r) 1 3 (fresh y) [lvOf P row] /\ shortPath d row (rowIn d r 4).
Proof.
 intros P R [[F L] B] Lo Hi Y.
 pose proof (price_cap d r 1 (F 1 ltac:(lia))) as C1. pose proof (price_cap d r 2 (F 2 ltac:(lia))) as C2.
 pose proof (start_gap P e y (rowPrice d r 1) (rowPrice d r 2) R Lo Hi Y ltac:(fold P in C1;lia) C2) as X.
 pose proof (lin3e572_start.fresh_present d r y (fresh_stock P (dM d) y e R (max_width d (proj1 (F 1 ltac:(lia)))) Lo (proj1 Y))) as A.
 destruct (row_three d r 1 (N.of_nat (y-2)) (fresh y)
    (fun u V=>F u ltac:(lia)) A eq_refl) as (s & W & J & T & D).
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite T in Z0.
 assert (C:(4^Z.of_nat P<=Z.of_N (feeAt d r 1))%Z).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (F 4 ltac:(lia)) as Q. pose proof (proj1 (proj2 (proj1 Q))) as M.
 rewrite Z0 in W. split;[exact W|].
 exact (short_row d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat (y-2))) Q (price_position d r 4 M) C L B X).
Qed.
End lin3e583_four.

Module lin3e572_nine.
Import lin3e20_zone lin3e525_tick lin3e572_start.
Local Open Scope nat_scope.
Lemma new_rise P v : (0<=v-lin3e227_upper.tollL (Pnx P))%Z ->
 goesUp (Pnx P) v [] (singleton (Pnx P) v).
Proof.
 intros B. apply rise_top;[unfold Pnx;lia|lia].
Qed.
End lin3e572_nine.

Module lin3e297_weight.
Import lin3e216_room lin3e229_hit lin3e239_charge lin3e38_sz lin3e39_sz lin3e42_fast lin3e20_zone lin3e16_child lin3e237_value lin3e257_div lin3e274_return
 lin3e292_price lin3e93_sweep.
Local Open Scope Z_scope.
Lemma weight_limit P x g G :
 let q:=S (Pnx P) in
 RegA P -> 4*x<=4^Z.of_nat P -> 0<=hitValue P x (Z.of_N g) ->
 2*G<p4 q ->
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
Import lin3e34_tr lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e288_class lin3e525_tick lin3e526_child lin3e526_stop lin3e297_weight
 lin3e529_amount lin3e276_stop lin3e552_max lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma path_weight d r rs g gf :
 let P:=dP d in let x:=lastPaid P r rs in
 RegA P -> budgeted d r rs -> readyRow d r rs g gf -> short_input P x g gf ->
 Z.of_nat (stopMass P x g gf)<=8*p4 (S (Pnx P)).
Proof.
 intros P x R B (_ & _ & _ & (A & _) & _) [_ H].
 pose proof (last_bounded _ _ _ B) as U. change (x<=dM d) in U.
 pose proof (max_width _ (proj1 B)) as D.
 assert (Y:4*x<=4^Z.of_nat P) by (unfold P,x;clear - U D;lia).
 exact (weight_limit P x g (thirdGap P gf) R Y (Z.le_trans 0 3 _ ltac:(lia) A) H).
Qed.
(* A row that sends its register over its end makes a request there. *)
Theorem short_exit d row r : let P:=dP d in
 RegA P -> shortPath d row r ->
 lin3e529_install.exits P r [lvOf P row] (lin3e529_install.turnStop (S (Pnx P)))
  (fun v=>[lvOf P (lin3e281_clear.empty_row d r row (N.of_nat (v+2)))]).
Proof.
 intros P R Short. destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
 intros Rt s n Y l S0 E. pose proof (path_weight d r rs g gf R (proj1 (proj2 Short)) (proj1 (proj2 (proj2 Short))) (proj2 (proj2 (proj2 Short)))) as W.
 destruct (short_leads d r rs G g gf Rt Short s n Y l S0 E) as (dst & Bs & Run & Ge & [M H] & Back).
 exists dst,Bs. split;[exact Run|]. split;[exact Ge|]. split;[|exact Back].
 do 2 eexists. exact (conj M (conj W H)).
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

(* A paid date costs at least l and an unpaid one at most h a date. If the
   range is long enough, the search ends at the first unpaid date, and
   both estimates hold there. *)
Lemma first_unpaid (ok:nat->bool) m (l h a b x y:Z) :
 (forall u,ok u=true -> l*Z.of_nat u+a<=x)%Z -> (forall u,ok u=false -> y<=h*Z.of_nat u+b)%Z ->
 (a<=x+l /\ x<l*Z.of_nat m+a)%Z -> let u:=boundary_at ok m in
 ok u=false /\ (forall i,i<u -> ok i=true) /\ (l*(Z.of_nat u-1)+a<=x)%Z /\ (y<=h*Z.of_nat u+b)%Z.
Proof.
 intros Paid Over [Low Far] u. destruct (boundary_spec ok m) as (_ & E & B). fold u in E,B.
 assert (Stop:ok u=false).
 { destruct E as [E|E];[|exact E]. destruct (ok u) eqn:T;[|reflexivity]. apply Paid in T. rewrite E in T. lia. }
 split;[exact Stop|]. split;[exact B|]. split;[|exact (Over u Stop)].
 destruct u as [|v];[lia|]. specialize (Paid v (B v (Nat.lt_succ_diag_r v))). lia.
Qed.
End lin3e653_find.

Module lin3e671_law.
Import lin3e35_kap lin3e653_find lin3h17_e546_gate.
Local Open Scope nat_scope.
(* The root of either origin can pay up to its root date. *)
Definition rootPaid o k u := (increase u*lin3h17_e546_gate.startMass o k<=?limitMass k)%Z.
Definition rootDateO o k := boundary_at (rootPaid o k) (S (P0K k)).
End lin3e671_law.

Module lin3e699_guard.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e223_cycle lin3e308_test lin3e653_find.
Local Open Scope Z_scope.
Local Opaque Yq pK P0K.
Local Transparent Yq.
Import lin3h05_origin.
Lemma meter_formulaO o k q :
 lin3e308_gate.amount k (indexO o q) (countO o q)=
 lin3e308_gate.amount k (indexO o 0) (countO o 0)*lam2^Z.of_nat q.
Proof.
 unfold lin3e308_gate.amount,Yq,indexO,countO. rewrite !p2_pow.
 set (i:=(12-3*lin3e368_origin.origin o)%nat). set (t:=(1-lin3e368_origin.origin o)%nat).
 assert (P:0<=4*Z.of_nat i-6-8*Z.of_nat t) by (unfold i,t;destruct o;cbn;lia).
 rewrite !Nat.mul_0_r,!Nat.add_0_r.
 replace (Z.of_nat (2+(t+2*q)-2)) with (Z.of_nat t+2*Z.of_nat q) by lia.
 replace (Z.of_nat (2+t-2)) with (Z.of_nat t) by lia.
 replace (4*Z.of_nat (i+8*q)-6-8*(Z.of_nat t+2*Z.of_nat q))
   with (4*Z.of_nat i-6-8*Z.of_nat t+16*Z.of_nat q) by lia.
 rewrite (Z.pow_mul_l (1021^2) (2^16)), !Z.pow_add_r by lia.
 rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
(* The first amount asked at date q, and the test that the turn is paid.
   The last turn is the first one that is not. *)
Definition firstAmount o k q :=
 lin3e308_gate.amount k (indexO o 0) (countO o 0)*lam2^Z.of_nat (q+2).
Definition turnPaid o k q := 160*1021*256*1021*firstAmount o k q <? 2^pK k.
Definition lastTurnO o k := boundary_at (turnPaid o k) (P0K k).
(* The line starts with 1/16336 of the regular amount. *)
Definition seedFactor (o:bool) : Z := if o then 16336 else 1.
Lemma factor_range o : 1<=seedFactor o<=16336.
Proof. destruct o;unfold seedFactor;lia. Qed.
Lemma first_scale o k q : firstAmount false k q=seedFactor o*firstAmount o k q.
Proof.
 destruct o;[|symmetry;apply Z.mul_1_l].
 change (Yq k 12 3*lam2^Z.of_nat (q+2)=16336*(Yq k 9 2*lam2^Z.of_nat (q+2))).
 unfold Yq. rewrite !p2_pow.
 change (4*Z.of_nat 12-6-8*Z.of_nat (3-2)) with 34. change (4*Z.of_nat 9-6-8*Z.of_nat (2-2)) with 30.
 change (Z.of_nat (3-2)) with 1. change (Z.of_nat (2-2)) with 0.
 change (2^34) with (16*2^30). change (1021^1) with (1021*1021^0). ring.
Qed.
Lemma gates_exactO o k q :
 (4<=k)%nat -> (first_dateO o k<=q+2)%nat ->
 (gates k (indexO o (q+2)) (countO o (q+2)) <-> turnPaid o k q=true).
Proof.
 intros K L. rewrite (gates_test k _ _ ltac:(lia) (current_rangeO o k _ L)).
 unfold turnPaid,firstAmount. rewrite meter_formulaO,Z.ltb_lt. reflexivity.
Qed.
End lin3e699_guard.

Module lin3e641_cost.
Import lin3e27_geo lin3e302_pure lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e20_zone lin3e302_positive lin3e305_room lin3e305_transfer lin3e566_weight.
Local Open Scope Z_scope.
Local Opaque factor lamT.
(* The price of starting a child fits into twelve parent visits.
   Allowing a marked factor on every second visit gives a factor of 3l. *)
Lemma child_start k i V :
 0<=V -> let l:=lamT i in
 childWeight (PL k (S i)) l V * row_scale k i <=
 (3*l)^12*V * row_scale k (S i).
Proof.
 intros B l. set (P:=PL k (S i)).
 change (factor P l*(muL l*(l^3*V))*(l*4^Z.of_nat P)<=
   (3*l)^12*V*(lamNext l*4^Z.of_nat (Pnx P))).
 pose proof (lamT_ge i) as L. fold l in L.
 rewrite quartic_size. set (x:=4^Z.of_nat P).
 assert (T:8*lamNext l^3<=(3*l)^12).
 { replace (8*lamNext l^3) with ((2*lamNext l)^3) by ring.
   replace ((3*l)^12) with (((3*l)^4)^3) by ring.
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
 16*(3*l)^(4*t+12)*V<=row_scale k i ->
 16*(3*lamT (S i))^t*childWeight (PL k (S i)) l V<=row_scale k (S i).
Proof.
 intros B T l H. pose proof (lamT_ge i) as L. fold l in L.
 assert (Rate:0<=3*lamT (S i)<=(3*l)^4).
 { change (0<=3*lamNext l<=(3*l)^4). unfold lamNext,muL. nia. }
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
Import lin3e20_zone lin3e93_sweep lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque p4.
(* The seed of the contact row. *)
Definition largeEntry P u := (3072*p4 (P+P)<=u<=2*p4 (Pnx P))%Z.

End lin3e614_save.

Module lin3e587_edge.
Import lin3e41_tow lin3e570_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition inRange d r u := (dlo d<=r /\ rowPrice d r u<=dM d)%Z.
End lin3e587_edge.

Module lin3e413_seed.
Import lin3e537_cross lin3e34_tr lin3e525_tick lin3e619_place lin3e216_room lin3e230_cost lin3e42_fast lin3e41_tow lin3e261_birth lin3e297_threshold
 lin3e288_class lin3e299_loose lin3e93_sweep.
Local Open Scope Z_scope.
(* The first register x merges into a seed u. From 3072*4^(2P) on, u pays
   for the toll, the merge and the child, and the gap that is left is less
   than u. *)
Lemma first_merge d x u : let P:=dP d in
 RegA P -> budgeted d x [] -> 3072*p4 (P+P)<=u ->
 seedRoom d u /\ 4*Z.of_nat (S (lin3e20_zone.Pnx P))<=thirdGap P (savedWord P x u)<u.
Proof.
 intros P R A U. destruct (lone_range _ _ A) as [X L].
 pose proof (cost_merge P _ R (max_width d (proj1 A))) as M.
 pose proof (cost_merge P x R L) as G. pose proof (merge_floor P x R X) as F.
 pose proof (cost_child P R) as D. pose proof (lin3e27_law.U16'_nonneg P) as N.
 destruct (costs_positive P (proj1 R)) as [K T].
 rewrite <-p4plus in M,G,D. pose proof (toll_room P (proj1 R)) as V.
 pose proof (compare_p4 (S P) (P+P) ltac:(pose proof (proj1 (proj1 R));lia)) as Y.
 pose proof (four_pos (P+P)) as Z. split;[unfold seedRoom;fold P;clear - M K Y V U Z;lia|].
 unfold savedWord,lin3e288_reserve.word. unfold MRof in G,F.
 unfold thirdGap. pose proof (proj1 R) as Rg. pose proof (lin3e38_sz.KR_R _ Rg) as Kr. pose proof (lin3e38_sz.L_A _ Rg) as LA. pose proof (lin3e38_lvk.p4_lin P ltac:(pose proof (proj1 Rg);lia)) as W. pose proof (lin3e38_sz.A_big _ Rg) as Big. unfold lin3e20_zone.Pnx.
 rewrite !Z2N.id;clear - G F D N K T Y V U Z W Kr LA Big;lia.
Qed.
End lin3e413_seed.
