(* 29 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e136_to_e608_balance e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e225_to_e226_exit e237_to_xx0_contact e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e37_to_e127_toti e39_to_e311_floor e39_to_w48_pow
 e495_to_e498_short e516_to_e581_gate e53_to_e231_rear.
From L3 Require lin3e540_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e552_scan.
Import lin3e41_tow lin3e525_tick lin3e34_tr lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Inductive observed (P:nat) (r:Z) : list lev -> list lev -> Prop :=
| growing G a :
   observed P r [] [([G],Some a,None)]
| adding f rs G b t F g c u :
   dP f=P -> budgeted f r rs ->
   observed P r (lvOf P (rs,G,None,b)::t)
     (lvOf P (newL P r rs,F,Some g,c)::u)
| keeping f rs G g b t F c u :
   dP f=P -> budgeted f r rs ->
   observed P r (lvOf P (rs,G,Some g,b)::t)
     (lvOf P (removelast (newL P r rs),F,None,c)::u).
Lemma see_rise P r z w : Rise P r z w -> observed P r z w.
Proof.
 intro A. destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|
    f r rs g gf t u H F T L A].
 - constructor.
 - eapply adding;[reflexivity|exact H].
 - eapply keeping;[reflexivity|exact H].
 - eapply keeping;[reflexivity|exact H].
Qed.
End lin3e552_scan.

Module lin3e541_phase.
Import lin3e20_zone lin3e41_tow lin3e281_clear lin3e525_tick lin3e299_loose lin3e539_unwind lin3e540_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition digitR (v:lev) :=
 match v with
 | (_,None,None)=>0 | (_,Some _,None)=>1
 | (_,None,Some _)=>2 | (_,Some _,Some _)=>3
 end.
Fixpoint phaseSum (z:list lev) :=
 match z with []=>0 | v::t=>digitR v+4*phaseSum t end.
Lemma ordinary_sum P r z w :
 Rise P r z w -> phaseSum w=S (phaseSum z).
Proof.
 intro A. induction A.
 - reflexivity.
 - destruct b;reflexivity.
 - reflexivity.
 - change (0+4*phaseSum z'=S (3+4*phaseSum z)). lia.
Qed.
Lemma cleared_sum ds ss r y :
 phaseSum (zoneT ds (cleared ds ss r y) [])=0.
Proof.
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r;try reflexivity.
 cbn [cleared zoneT phaseSum]. rewrite IH. reflexivity.
Qed.
Lemma refill_sum ds ss r y : phaseSum (refill ds ss r y)=0.
Proof.
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r;try reflexivity.
 cbn [refill phaseSum]. rewrite IH. reflexivity.
Qed.
Definition rate P:=3*P+8.
Lemma rate_next P : rate (Pnx P)=rate P*4.
Proof. unfold rate,Pnx. lia. Qed.
Theorem fall_sum P ds ss r C x v :
 descend P ds ss r C x v ->
 rate P*S (phaseSum (zoneT ds ss [loose C v]))=2*rate C.
Proof.
 intro A. induction A.
 - change (rate (dP w)*2=2*rate (dP w)). lia.
 - rewrite rate_next in IHA.
   change (rate (dP w)*S (3+4*phaseSum (zoneT ds ss [loose C v]))=2*rate C).
   rewrite <-IHA. ring.
Qed.
End lin3e541_phase.

Module lin3e545_layout.
Import lin3e20_zone lin3e34_tr lin3e8_arith lin3e11_inv lin3e541_phase.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition positions (v:lev) := length (fst (fst v)).
Definition fitsRow A v :=
 4<=A /\ digitR v=A mod 4 /\ positions v+1=(A+1)/2.
Fixpoint built d A (z:list lev) : Prop :=
 match d,z with
 | 0,_=> True
 | S h,v::t=> fitsRow A v /\ built h (A/4) t
 | _,_=>False
 end.
Lemma fit_place A v w :
 fitsRow A v -> digitR v=0 \/ digitR v=2 ->
 digitR w=S (digitR v) -> positions w=S (positions v) ->
 fitsRow (S A) w /\ S A/4=A/4.
Proof.
 unfold fitsRow. intros (L & D & X) H E M.
 pose proof (Nat.div_mod A 4 ltac:(lia)).
 pose proof (Nat.div_mod (S A) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A) 4 ltac:(lia)).
 pose proof (Nat.div_mod (A+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A+1) 2 ltac:(lia)). lia.
Qed.
Lemma fit_drop A v w :
 fitsRow A v -> digitR v=1 \/ digitR v=3 ->
 digitR w=S (digitR v) mod 4 -> positions w=positions v ->
 fitsRow (S A) w /\
 (digitR v=1 -> S A/4=A/4) /\ (digitR v=3 -> S A/4=S (A/4)).
Proof.
 unfold fitsRow. intros (L & D & X) H E M.
 pose proof (Nat.div_mod A 4 ltac:(lia)).
 pose proof (Nat.div_mod (S A) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A) 4 ltac:(lia)).
 pose proof (Nat.div_mod (A+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A+1) 2 ltac:(lia)).
 destruct H as [F|F];rewrite F in E;[change (digitR w=2) in E|change (digitR w=0) in E];lia.
Qed.
Lemma marker_length P rs G a b :
 positions (lvOf P (rs,G,a,b))=S (length rs).
Proof.
 change (length (gapsOf P rs++[G])=S (length rs)).
 unfold gapsOf. rewrite app_length,map_length. cbn [length]. lia.
Qed.
Lemma more P r rs : length (newL P r rs)=S (length rs).
Proof. unfold newL. rewrite trR_length,map_length. reflexivity. Qed.
Lemma same P r rs : length (removelast (newL P r rs))=length rs.
Proof. rewrite removelast_length,more. reflexivity. Qed.
End lin3e545_layout.

Module lin3e552_max.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate lin3e34_tr lin3e39_inst lin3e545_layout.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque outR.
Lemma last_bounded f rs r :
 budgeted f r rs -> last (newL (dP f) r rs) 0<=dM f.
Proof.
 intros (_ & _ & _ & B). rewrite Forall_forall in B.
 assert (F:newL (dP f) r rs<>[]).
 { intro H. pose proof (more (dP f) r rs). rewrite H in H0. discriminate. }
 apply (fun X=>proj2 (proj1 (B (last (newL (dP f) r rs) 0) X))).
 pose proof (app_removelast_last 0 F) as Y.
 rewrite Y at 2. apply in_or_app. right. left. reflexivity.
Qed.
Local Transparent outR.
Lemma out_eq ka d r u m :
 dlam d=lam3 -> dkap d=kap3K ka ->
 outR d (inputAt lam3 (kap3K ka) r u) m=passAt lam3 (kap3K ka) r u m.
Proof. intros L K. unfold outR. rewrite L,K. reflexivity. Qed.
Local Opaque outR lam3 kap3K.
End lin3e552_max.

Module lin3e552_start.
Import lin3e530_ledger lin3e34_tr lin3e544_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition spare (a:option N) := match a with None=>1 | Some _=>0 end.
Definition recorded P l k r u z :=
 exists rs G a b t,
 z=lvOf P (rs,G,a,b)::t /\ solid P rs /\
 rs=ledger l k r u (length rs) /\ length rs<=u /\ u<=2*length rs+spare a.
End lin3e552_start.

Module lin3e552_keep.
Import lin3e530_ledger lin3e11_inv lin3e34_tr lin3e545_layout lin3e544_head lin3e552_scan lin3e552_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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

Module lin3e569_track.
Import lin3e530_ledger lin3e545_layout lin3e34_tr lin3e552_scan lin3e552_start lin3e551_read.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition exactCount h z :=
 let '(m,G,a,b):=visible z in 2*m+spare a=h.
Lemma keep_count P r h z w :
 z<>[] -> exactCount h z -> observed P r z w -> exactCount (S h) w.
Proof.
 intros N H V. destruct V as [G a|f rs G b t F g c v D B|f rs G g b t F c v D B].
 - contradiction.
 - unfold exactCount in *. rewrite visible_row in H. rewrite visible_row,more. cbn [spare] in *. lia.
 - unfold exactCount in *. rewrite visible_row in H. rewrite visible_row,same. cbn [spare] in *. lia.
Qed.
Definition onLedger P l c r h z :=
 recorded P l c r h z /\ exactCount h z.
Theorem ledger_shape P l c r h z :
 onLedger P l c r h z ->
 exists G a b t,z=lvOf P (ledger l c r h (h/2),G,a,b)::t /\ 2*(h/2)+spare a=h.
Proof.
 intros [(rs & G & a & b & t & -> & D & Y & J) B].
 unfold exactCount in B. rewrite visible_row in B.
 assert (M:length rs=h/2).
 { pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
   destruct a;cbn [spare] in B;lia. }
 exists G,a,b,t. rewrite M in Y,B. rewrite Y. split;[reflexivity|exact B].
Qed.
End lin3e569_track.

Module lin3e540_blocks.
Import lin3e540_touch lin3e540_visit lin3e223_place.
Local Open Scope nat_scope.
Fixpoint rowActions P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, actionAt P (f u) a p z h i v /\
      rowActions P f (S u) l h i v b e w
 end.
Definition schedule ka := rowActions (upperP ka) (atDate ka).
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
End lin3e540_blocks.

Module lin3e540_entry.
Import lin3e203_ret lin3e213_train lin3e371_end lin3e532_budget lin3e366_join lin3e371_drain lin3e35_kap lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4.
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
End lin3e540_entry.

Module lin3e541_short.
Import lin3e20_zone lin3e41_tow lin3e279_rows lin3e526_stop lin3e541_phase.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem stop_sum d ds s ss r :
 stops d ds s ss r ->
 let z:=zoneT (d::ds) (s::ss) [] in let j:=child_size (d::ds) in
 3<=phaseSum z /\ rate (dP d)*S (phaseSum z)=3*j+5.
Proof.
 revert d s ss r. induction ds as [|a ds IH];
   intros d [[[rs G] [g|]] [gf|]] [|t ss] r H;try contradiction;try solve [destruct H as [_ F];contradiction].
 - change (3<=3 /\ rate (dP d)*4=3*S (Pnx (dP d))+5). unfold rate,Pnx. lia.
 - destruct H as (_ & E & D).
   destruct (IH a t ss _ D) as [_ J]. rewrite E,rate_next in J.
   set (u:=phaseSum (zoneT (a::ds) (t::ss) [])) in *.
   change (3<=3+4*u /\ rate (dP d)*S (3+4*u)=3*child_size (a::ds)+5).
   split;[lia|]. rewrite <-J. ring.
Qed.
End lin3e541_short.

Module lin3e542_height.
Import lin3e20_zone lin3e41_tow lin3e279_rows lin3e526_stop lin3e299_loose lin3e540_cross lin3e541_phase lin3e541_short.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition atDepth P d := Nat.iter d Pnx P.
Lemma at_succ P d : atDepth P (S d)=Pnx (atDepth P d).
Proof. reflexivity. Qed.
Lemma push_depth P d : atDepth (Pnx P) d=atDepth P (S d).
Proof. induction d as [|d H];[reflexivity|rewrite !at_succ,H;reflexivity]. Qed.
Lemma rate_at P d : rate (atDepth P d)=rate P*4^d.
Proof.
 induction d as [|d H];[change (rate P=rate P*1);lia|].
 rewrite at_succ,rate_next,H,Nat.pow_succ_r by lia. ring.
Qed.
Lemma depth_lt P d e : d<e -> Pnx (atDepth P d)<=atDepth P e.
Proof.
 intro H. induction H;[apply le_n|rewrite at_succ;unfold Pnx in *;lia].
Qed.
Theorem contact_size P ds ss r C x v :
 descend P ds ss r C x v ->
 C=atDepth P (length ds) /\
 S (phaseSum (zoneT ds ss [loose C v]))=2*4^length ds.
Proof.
 intro A. pose proof (fall_sum _ _ _ _ _ _ _ A) as U.
 assert (E:C=atDepth P (length ds)).
 { clear U. induction A;[reflexivity|]. rewrite IHA,push_depth. reflexivity. }
 split;[exact E|]. rewrite E in U |- *. rewrite rate_at in U.
 apply Nat.mul_cancel_l with (p:=rate P);[unfold rate;lia|]. rewrite U. ring.
Qed.
Theorem stop_size d ds s ss r :
 stops d ds s ss r ->
 child_size (d::ds)=S (atDepth (dP d) (S (length ds))) /\
 S (phaseSum (zoneT (d::ds) (s::ss) []))=4^S (length ds).
Proof.
 intro A. pose proof (proj2 (stop_sum _ _ _ _ _ A)) as U.
 assert (E:child_size (d::ds)=S (atDepth (dP d) (S (length ds)))).
 { clear U. revert d s ss r A. induction ds as [|a ds IH];
   intros d [[[rs G] [g|]] [gf|]] [|t ss] r H;try contradiction;
     try solve [destruct H as [_ F];contradiction].
   - reflexivity.
   - destruct H as (_ & E & D). change (child_size (a::ds)=S (atDepth (dP d) (S (length (a::ds))))).
     rewrite (IH _ _ _ _ D),E,push_depth. reflexivity. }
 split;[exact E|].
 apply Nat.mul_cancel_l with (p:=rate (dP d));[unfold rate;lia|].
 rewrite U,E,<-rate_at. unfold rate. lia.
Qed.
End lin3e542_height.

Module lin3e542_clock.
Import lin3e20_zone lin3e223_place lin3e366_train lin3e233_mark lin3e233_train lin3e371_end lin3e521_scale lin3e227_start lin3e540_entry lin3e373_cost
 lin3e541_phase lin3e542_height.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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

Module lin3e541_weight.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition touchCount (a b:bool) :=
 match a,b with false,true=>1 | _,_=>0 end.
End lin3e541_weight.

Module lin3e542_step.
Import lin3e20_zone lin3e223_place lin3e529_join lin3e521_scale lin3e540_visit lin3e541_phase lin3e541_weight lin3e542_height lin3e542_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem phase_step ka Q a p z b e w d :
 visit ka Q a p z b e w -> phaseAt ka Q a p z d ->
 phaseAt ka (S Q) b e w (d+touchCount a b) /\
 (a<>b -> Q+5=2*origin a d).
Proof.
 intros V. destruct V as [db p z w A|f ds row ss p a b j e D Stop Scale|
    ds ss C x v p Scan Space].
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

Module lin3e544_move.
Import lin3e34_tr lin3e41_tow lin3e223_place lin3e281_clear lin3e525_tick lin3e526_child lin3e41_cyc lin3e540_touch lin3e544_head lin3e544_write.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem root_rise ka Q P z w :
 4<=ka -> P=upperP ka -> Rise P (atDate ka Q) z w ->
 rootShape ka Q z -> rootShape ka (S Q) w.
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|f r rs g gf t u H F T L A];subst r.
 - intros (rs & G & a & b & t & X & _). discriminate.
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. exact (write_place ka Q rs G b t _ _ t K I B).
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. unfold mgS. eapply (write_drop ka Q rs _ g None t);[exact K|exact I|exact B].
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. exact (write_drop ka Q rs _ g (Some gf) t _ 0%N u K I B).
Qed.
Lemma charge_write ka Q f rs G g gf t u y :
 4<=ka -> dP f=upperP ka ->
 charged f (atDate ka Q) rs G g gf ->
 rootShape ka Q (lvOf (dP f) (rs,G,Some g,Some gf)::t) ->
 rootShape ka (S Q) (lvOf (dP f) (empty_row f (atDate ka Q) (rs,G,Some g,Some gf) y)::u).
Proof.
 intros K E ((H & _) & _) I. pose proof (proj2 (budget_solid _ _ _ H)) as B.
 unfold empty_row. rewrite E in B,I |- *.
 exact (write_drop ka Q rs G g (Some gf) t _ 0%N u K I B).
Qed.
End lin3e544_move.

Module lin3e544_restore.
Import lin3e41_tow lin3e223_place lin3e281_clear lin3e529_join lin3e525_tick lin3e526_child lin3e227_upper lin3e299_loose lin3e539_unwind
 lin3e540_cross lin3e540_touch lin3e540_visit lin3e544_head lin3e544_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma root_lone ka Q v :
 ~rootShape ka Q [loose (upperP ka) v].
Proof.
 intro A.
 set (P:=upperP ka). set (g:=Z.to_N (v-tollL P)).
 destruct (read_root ka Q [] (sixGap P) (Some g) None [] A) as [_ [L M]].
 change (1=Q mod 4) in L. change (0=(Q+1)/2) in M.
 pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod Q 4 ltac:(lia)). lia.
Qed.
Lemma root_contact ka Q P ds ss C x v y :
 4<=ka -> P=upperP ka -> descend P ds ss (atDate ka Q) C x v ->
 rootShape ka Q (zoneT ds ss [loose C v]) ->
 rootShape ka (S Q) (refill ds ss (atDate ka Q) y).
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [w x v G B T|w ds ss r rs G g gf C x v s H A];subst.
 - cbn [zoneT]. rewrite E. intro J. exact (False_rect _ (root_lone _ _ _ J)).
 - intro I. exact (charge_write ka Q w rs G g gf _ _ _ K E H I).
Qed.
Theorem visit_root ka Q a p z b e w :
 4<=ka -> visit ka Q a p z b e w ->
 rootShape ka Q z -> rootShape ka (S Q) w.
Proof.
 intros K V. destruct V as [db p z w A|f ds row ss p a b j e D Stop Scale|
   ds ss C x v p Scan Space].
 - exact (root_rise _ _ _ _ _ K eq_refl A).
 - destruct row as [[[rs G] [g|]] [gf|]];try solve [destruct ds;contradiction].
   assert (H:charged f (atDate ka Q) rs G g gf) by (destruct ds;exact (proj1 Stop)). intro I. unfold newRows,a,b. cbn [cleared zoneT].
   eapply (charge_write ka Q f rs G g gf);[exact K|exact D|exact H|exact I].
 - exact (root_contact ka Q _ ds ss C x v _ K eq_refl Scan).
Qed.
End lin3e544_restore.

Module lin3e551_stamp.
Import lin3e41_tow lin3e229_hit lin3e288_reserve lin3e42_fast lin3e525_tick lin3e34_tr lin3e38_up lin3e257_budget lin3e261_pay lin3e505_pay
 lin3e223_place lin3e545_layout lin3e544_head lin3e540_touch lin3e526_child lin3e281_clear lin3e280_gap lin3e41_cyc lin3e551_read.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay.
Lemma sent_full ka Q rs G g gf t u :
 let P:=upperP ka in let x:=lastPaid P (atDate ka Q) rs in
 4<=ka -> rootShape ka Q (lvOf P (rs,G,Some g,Some gf)::t) ->
 (2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2))%Z ->
 sent ka Q (lvOf P (rs,G,Some g,Some gf)::t)
   (lvOf P (afterCarry P (atDate ka Q) rs g)::u).
Proof.
 intros P x K H W.
 destruct (root_exit _ _ _ _ _ _ _ K H) as [E B].
 change (x=exitPay ka Q (length rs)) in E.
 unfold sent,afterCarry. rewrite !visible_row,same. fold x. split.
 - rewrite E. reflexivity.
 - intro. exact (rich_return P x g (regA_PL ka 1 ltac:(lia)) (eq_ind_r (fun y=>(0<=y)%Z) B E) W).
Qed.
Lemma sent_rise ka Q P z w :
 4<=ka -> P=upperP ka -> Rise P (atDate ka Q) z w ->
 rootShape ka Q z -> sent ka Q z w.
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|f r rs g gf t u H F T L A];subst r.
 - intros (rs & G & a & b & t & X & _). discriminate.
 - rewrite E. intro I. pose proof (proj1 (root_exit _ _ _ _ _ _ _ K I)) as Y.
   unfold sent,plS. rewrite !visible_row,more. split;[|destruct b;discriminate].
   unfold lastPaid in Y. rewrite Y. reflexivity.
 - rewrite E. intro I. pose proof (proj1 (root_exit _ _ _ _ _ _ _ K I)) as Y.
   unfold sent,mgS. rewrite !visible_row,same. split;[|discriminate].
   unfold lastPaid in Y. rewrite Y. reflexivity.
 - destruct L as ((_ & W & _) & _). rewrite E in W |- *.
   intro I. exact (sent_full _ _ _ _ _ _ _ _ K I W).
Qed.
Lemma sent_charged ka Q d rs G g gf t u :
 let row:lst:=(rs,G,Some g,Some gf) in let r:=atDate ka Q in
 4<=ka -> dP d=upperP ka -> charged d r rs G g gf ->
 rootShape ka Q (lvOf (dP d) row::t) ->
 sent ka Q (lvOf (dP d) row::t) (lvOf (dP d) (empty_row d r row (coin d r row))::u).
Proof.
 intros row r K E ((_ & _ & X) & _ & (_ & W & _) & _) I.
 unfold coin,row. cbn [brief payment]. rewrite <-X.
 unfold empty_row. cbn [rsOf]. rewrite <-X,E in W. rewrite E in I |- *.
 exact (sent_full _ _ _ _ _ _ _ _ K I W).
Qed.
End lin3e551_stamp.

Module lin3e551_move.
Import lin3e41_tow lin3e223_place lin3e544_head lin3e544_restore lin3e540_visit lin3e540_touch lin3e540_cross lin3e542_clock lin3e541_phase
 lin3e526_stop lin3e529_join lin3e539_unwind lin3e281_clear lin3e551_read lin3e299_loose lin3e551_stamp lin3e542_height.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
 4<=ka -> P=upperP ka -> descend P ds ss (atDate ka Q) C x v ->
 rootShape ka Q (zoneT ds ss [loose C v]) ->
 sent ka Q (zoneT ds ss [loose C v]) (refill ds ss (atDate ka Q) y).
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [w x v G B T|w ds ss r rs G g gf C x v s H A];subst.
 - cbn [zoneT]. rewrite E. intro J. exact (False_rect _ (root_lone _ _ _ J)).
 - intro I. exact (sent_charged ka Q w rs G g gf _ _ K E H I).
Qed.
Theorem sent_visit ka Q a p z b e w d :
 4<=ka -> 4<=Q -> visit ka Q a p z b e w ->
 rootShape ka Q z -> phaseAt ka Q a p z d -> sent ka Q z w.
Proof.
 intros K B V. destruct V as [db p z w A|f ds row ss p a b j e D Stop Scale|
   ds ss C x v p Scan Space].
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
Definition sight ka Q z : input := (due ka Q,visible z).
Definition fundedHead ka w := rich (upperP ka) (snd (fst (fst (visible w)))).
Lemma sight_step ka Q z w : 4<=ka -> sent ka Q z w ->
 sight ka (S Q) w=moveR (lowD ka 3) (sight ka Q z).
Proof.
 intros K [Y _]. unfold sight,moveR. cbn [fst snd]. f_equal.
 - change (due ka (S Q)=(lam2*due ka Q+kap2K ka)%Z). exact (due_step ka Q K).
 - exact Y.
Qed.
Local Opaque lin3h15_e504_hist.due moveR.
Lemma sight_path ka Q q a p z b e w d :
 4<=ka -> 4<=Q -> schedule ka Q q a p z b e w ->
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
 4<=ka -> 4<=Q -> Q mod 4=0 -> schedule ka Q 4 a p z b e w ->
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
Import lin3e41_tow lin3e288_reserve lin3e27_geo lin3e38_k2 lin3e257_budget lin3e257_forget lin3e549_field lin3e257_measured lin3e259_index lin3e504_hist
 lin3e534_land lin3e223_place lin3e549_bounds lin3e549_second lin3e544_head lin3e540_blocks lin3e542_clock lin3e551_read lin3e551_path.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
Local Opaque core0 lin3h15_e504_hist.due.
Lemma start_sight ka u G z :
 4<=ka -> visible z=(2*S u,G,None,None) ->
 sight ka (4*S u) z=cycleInput (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G.
Proof.
 intros K Y. unfold sight,cycleInput. rewrite Y.
 replace (2*S u) with (S (2*u+1)) by lia.
 replace (4*S u) with (S (4*u+3)) by lia.
 rewrite <-(starting_at ka (S (4*u+3)) K). reflexivity.
Qed.
Lemma gap_cycle ka u G z w :
 4<=ka -> visible z=(2*S u,G,None,None) -> fundedHead ka w ->
 sight ka (4*S u+4) w=atR (lowD ka 3) 4 (sight ka (4*S u) z) ->
 restoredHead ka u w.
Proof.
 intros K V B E. rewrite (start_sight _ _ _ _ K V) in E.
 pose proof (fields_cycle (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G
   ltac:(change (2<=lam2)%Z;unfold lam2;lia) ltac:(lia)) as A.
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
Lemma gap_restored ka u a p z b e w d :
 4<=ka -> schedule ka (4*S u) 4 a p z b e w ->
 rootShape ka (4*S u) z -> phaseAt ka (4*S u) a p z d ->
 restoredHead ka u w.
Proof.
 intros K T R D.
 pose proof (sight_path ka (4*S u) 4 _ _ _ _ _ _ _ K ltac:(lia) T R D) as E.
 pose proof (funded_four ka (4*S u) _ _ _ _ _ _ _ K ltac:(lia)
    ltac:(rewrite Nat.mul_comm;apply Nat.mod_mul;lia) T R D) as B.
 destruct (base_fields _ _ _ R) as [G V].
 exact (gap_cycle ka u G z w K V B E).
Qed.
End lin3e551_gap.

Module lin3e556_head.
Import lin3e525_tick lin3e257_gate lin3e257_forget lin3e255_tick lin3e257_measured lin3e259_index lin3e505_pay lin3e223_place lin3e549_bounds
 lin3e549_second lin3e551_gap lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay.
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

Module lin3e544_align.
Import lin3e20_zone lin3e540_blocks lin3e227_start lin3e544_head lin3e544_restore.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem preserve_root ka Q q a p z b e w :
 4<=ka -> rootShape ka Q z -> schedule ka Q q a p z b e w ->
 rootShape ka (Q+q) w.
Proof.
 intro K. revert Q a p z. induction q as [|q IH];intros Q a p z X T.
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. exact X.
 - destruct T as (f & h & u & V & T). rewrite Nat.add_succ_r.
   exact (IH _ _ _ _ (visit_root _ _ _ _ _ _ _ _ K V X) T).
Qed.
Lemma root_seed ka j : rootShape ka 0 (zStart ka j).
Proof.
 exists (@nil Z),(N.of_nat (j-2)),(@None N),(@None N),(@nil lev).
 split;[reflexivity|]. split;[constructor|]. split;[reflexivity|split;reflexivity].
Qed.
End lin3e544_align.

Module lin3e545_build.
Import lin3e34_tr lin3e38_up lin3e41_tow lin3e281_clear lin3e525_tick lin3e41_cyc lin3e545_layout.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem regular_rows P r z w : Rise P r z w ->
 forall d A, built d A z -> built d (S A) w.
Proof.
 intro V. induction V as [P r K L H|f r rs G b z U F|f r rs g z U F M|
   f r rs g gf z w U F M J A IH];intros [|d] Q T;try exact I;try contradiction.
 - destruct T as [B C].
   destruct (fit_place Q _ (lvOf (dP f) (plS (dP f) r rs G b)) B)
     as [X E].
   + destruct b;[right|left];reflexivity.
   + destruct b;reflexivity.
   + unfold plS. rewrite !marker_length,more. reflexivity.
   + split;[exact X|rewrite E;exact C].
 - destruct T as [B C].
   destruct (fit_drop Q _ (lvOf (dP f) (mgS (dP f) r rs g)) B)
     as (X & E & _).
   + left. reflexivity.
   + reflexivity.
   + unfold mgS. rewrite !marker_length,same. reflexivity.
   + split;[exact X|rewrite (E eq_refl);exact C].
 - destruct T as [B C].
   destruct (fit_drop Q _ (lvOf (dP f) (afterCarry (dP f) r rs g)) B)
     as (X & _ & E).
   + right. reflexivity.
   + reflexivity.
   + unfold afterCarry. rewrite !marker_length,same. reflexivity.
   + split;[exact X|rewrite (E eq_refl);exact (IH _ _ C)].
Qed.
Lemma clear_fit Q f r rs G g gf x :
 let s:lst:=(rs,G,Some g,Some gf) in
 fitsRow Q (lvOf (dP f) s) ->
 fitsRow (S Q) (lvOf (dP f) (empty_row f r s x)) /\ S Q/4=S (Q/4).
Proof.
 intros s F. destruct (fit_drop Q _ (lvOf (dP f) (empty_row f r s x)) F)
    as (X & _ & E).
 - right. reflexivity.
 - reflexivity.
 - unfold s,empty_row. cbn [rsOf fst]. rewrite !marker_length,same. reflexivity.
 - exact (conj X (E eq_refl)).
Qed.
End lin3e545_build.

Module lin3e545_return.
Import lin3e41_tow lin3e280_gap lin3e281_clear lin3e526_stop lin3e299_loose lin3e539_unwind lin3e540_cross lin3e545_layout lin3e545_build.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque coin.
Lemma stopped_rows f ds s ss r :
 stops f ds s ss r ->
 forall Q x,
 built (S (length ds)) Q (zoneT (f::ds) (s::ss) []) ->
 built (S (length ds)) (S Q) (zoneT (f::ds) (cleared (f::ds) (s::ss) r x) []).
Proof.
 revert f s ss r. induction ds as [|a ds IH];intros f [[[rs G] [g|]] [gf|]] ss r H;
    try contradiction;intros Q x [F B].
 - split;[|exact I]. exact (proj1 (clear_fit _ f r _ _ _ _ _ F)).
 - destruct ss as [|t ss];[destruct H as [_ U];contradiction|].
   destruct H as (_ & E & U).
   pose proof (clear_fit Q f r rs G g gf
     (coin f r (rs,G,Some g,Some gf)) F) as [X Y].
   split;[exact X|]. rewrite Y.
   exact (IH a t ss _ U (Q/4) x B).
Qed.
Lemma contact_rows P ds ss r C x v :
 descend P ds ss r C x v ->
 forall Q y, S Q=4*4^length ds ->
 built (length ds) Q (zoneT ds ss [loose C v]) ->
 built (S (length ds)) (S Q) (refill ds ss r y).
Proof.
 intro V. induction V as [f x v K B H|f ds ss r rs G g gf C x v s U J IH];intros Q y E T.
 - change (S Q=4) in E. rewrite E.
   split;[split;[lia|split;reflexivity]|exact I].
 - destruct T as [F A]. destruct (clear_fit Q f r rs G g gf (coin f r s) F) as [X Y].
   split;[exact X|]. rewrite Y. apply IH;[|exact A].
   cbn [length] in E. rewrite Nat.pow_succ_r in E by lia.
   pose proof (Nat.div_mod (S Q) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S Q) 4 ltac:(lia)). lia.
Qed.
End lin3e545_return.

Module lin3e545_date.
Import lin3e20_zone lin3e223_place lin3e521_scale lin3e540_visit lin3e540_blocks lin3e227_start lin3e540_entry lin3e541_weight lin3e542_height
 lin3e542_clock lin3e542_step lin3e545_layout lin3e545_build lin3e545_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem date_rows ka Q a p z b e w d :
 visit ka Q a p z b e w -> phaseAt ka Q a p z d ->
 built d (Q+4) z -> built (d+touchCount a b) (S Q+4) w.
Proof.
 intros V A T.
 pose proof (phase_step _ _ _ _ _ _ _ _ _ V A) as [_ E].
 destruct A as (D & F & B).
 destruct V as [db p z w A|f ds row ss p a b j e K H Scale|ds ss C x v p Scan Space].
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

Module lin3e551_call.
Import lin3e258_forecast lin3e257_measured lin3e549_bounds lin3e545_date lin3e544_align lin3e540_blocks lin3e540_entry lin3e227_start lin3e551_path
 lin3e551_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma scheduled_gap ka u j b e w :
 4<=ka -> schedule ka 0 (launch u) true (firstHeight ka) (zStart ka j) b e w ->
 restoredHead ka u w.
Proof.
 intros K T. replace (launch u) with (4*S u+4) in T by (unfold launch;lia).
 destruct (split_schedule ka 0 (4*S u) 4 _ _ _ _ _ _ T) as (a & p & z & S0 & R).
 destruct (layout_at _ _ _ _ _ _ S0) as (d & D & _).
 exact (gap_restored ka u a p z b e w d K R
    (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed ka j) S0) D).
Qed.
Definition onCall ka u w := lin3e258_forecast.emit (lowD ka 3) (sight ka (callDate u) w).
End lin3e551_call.

Module lin3e578_head.
Import lin3e41_tow lin3e288_reserve lin3e27_geo lin3e39_inst lin3e257_budget lin3e549_weight lin3e255_tick lin3e257_measured lin3e223_place
 lin3e549_bounds lin3e549_second lin3e545_date lin3e544_align lin3e540_entry lin3e551_read lin3e227_start lin3e551_path lin3e551_gap lin3e551_call
 lin3e544_head lin3e540_blocks lin3e556_head lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lam3 kap3K atR.
Definition rootCall k u z :=
 rootShape k (callDate u) z /\
 exists v,restoredHead k u v /\
   sight k (callDate u) z=atR (lowD k 3) 3 (sight k (launch u) v).
Lemma from_schedule k u j b e w :
 4<=k -> schedule k 0 (callDate u) true (firstHeight k) (zStart k j) b e w ->
 rootCall k u w.
Proof.
 intros K T. split;[exact (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) T)|].
 destruct (split_schedule k 0 (launch u) 3 _ _ _ _ _ _ T) as (a & p & z & S0 & R).
 destruct (layout_at _ _ _ _ _ _ S0) as (d & D & _).
 exists z. split;[exact (scheduled_gap _ _ _ _ _ _ K S0)|].
 exact (sight_path k (launch u) 3 a p z b e w d K ltac:(unfold launch;lia) R
    (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) S0) D).
Qed.
Lemma call_fields k u z :
 rootCall k u z -> visible z=expected k u /\
 rich (upperP k) (Z.to_N (normalGap k u)).
Proof.
 intros (_ & v & (G & E & F & H) & A).
 unfold sight in A. rewrite E in A. unfold expected. rewrite <-H,N2Z.id.
 exact (conj (f_equal (@snd Z fields) A) F).
Qed.
Local Transparent kap3K.
Lemma as_upper k r :
 upMass (lowD k 3) r=vL lam3 (kap3K k) r.
Proof.
 rewrite lam3_eq,kap3K_eq. unfold upMass.
 refine (f_equal2 (fun l c=>vL l c r) _ _).
 - apply f_equal. reflexivity.
 - cbv beta iota zeta delta [lowD root dlam dkap dP]. reflexivity.
Qed.
End lin3e578_head.

Module lin3e559_bill.
Import lin3e540_entry lin3e540_touch lin3e529_rows lin3e526_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition firstValue k j := fst (quote [descriptor k] [requestRow k j] (atDate k 3) (firstHeight k)).
Definition firstToken k j := Z.to_nat (firstValue k j).
End lin3e559_bill.

Module lin3e559_prefix.
Import lin3e540_blocks lin3e540_visit lin3e525_depth lin3e514_place lin3e559_bill.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma regular_schedule k Q q z w :
 bills k Q q z w -> forall b e,schedule k Q q b e z b e w.
Proof.
 revert Q z. induction q as [|q IH];intros Q z F b e.
 - subst. cbn [bills] in F. exact (conj eq_refl (conj eq_refl F)).
 - destruct F as (v & V & T). exists b,e,v.
   exact (conj (onward _ _ b e z v V) (IH _ _ T b e)).
Qed.
Definition firstAbove k j := [placed k 2 (firstToken k j)].
End lin3e559_prefix.
