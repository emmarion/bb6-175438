(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e112_to_e216_room e137_to_e293_walk e197_to_e356_size e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e306_to_e534_residue
 e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen
 e488_to_e607_rise e494_to_h10_route e495_to_e498_short e540_to_e559_prefix e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e602_to_zl4_start e619_band_to_band
 e687_to_i18_cap e724_to_xv5_poly e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept.
From L3 Require lin3i04_start lin3e540_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zh0_arrive.
(* The parent and its contact are consecutive rows at every depth. *)
Import lin3e570_row lin3e521_scale lin3e602_seed
 lin3r_round lin3e605_split lin3e223_place lin3e540_touch lin3e401_scale lin3e525_relay lin3e582_flow lin3e602_drive
 lin3e615_cross lin3e525_depth lin3e540_entry lin3e606_visit lin3e227_start lin3e525_bridge lin3e20_zone lin3e476_step
 lin3e213_train lin3e214_end lin3e216_room lin3e614_save lin3e618_range lin3e93_sweep lin3r_rules lin3e221_loop lin3e584_plan lin3e612_all
 lin3e583_four lin3e91_chain lin3b2_rle lin3e687_range lin3e621_exit lin3e614_seed lin3e41_tow
 lin3e584_row lin3e588_cost lin3e626_kind lin3e636_base lin3e686_room lin3h53_stack lin3zh2_arm lin3xw3_top.
Local Opaque lin3e35_kap.P0K freeAt exitRear p4.
Section All. Context {ic:Far}.
Definition parentP k i := lin3e38_lvl.PL k (3+i).
Definition lower k i := dbHeight (parentP k i) (rH k (S i)).
Definition fits k i bare q gd := lower k i+3<=reserve_at bare q /\ q<=sizeLimit bare (altitude k i) /\ (Z.of_nat gd<=p4 (altitude k i-3))%Z.

(* At every depth the width of the parent determines both prices. *)
Lemma parent_height k i : altitude k i=lower k i+4*parentP k i+12.
Proof.
 change (dvHeight (parentP k i) (rH k (S i))=lower k i+4*parentP k i+12).
 rewrite lin3e684_depth.successive_height. unfold lower,dbHeight,lin3e371_end.endHeight,PEof. lia.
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

Lemma exit_credit P q e v :
 let C:=Pnx P in C+C+7<=q+e -> q+e+5<=Pnx C -> exitBand q e v ->
 largeToken P (paidToken v).
Proof.
 intros C L H [Lo Hi]. pose proof (compare_p4 _ _ L) as A. pose proof (compare_p4 _ _ H) as B.
 rewrite p4plus in B. change (p4 5) with 1024%Z in B. pose proof (four_pos (q+e)).
 unfold largeToken,paidToken. fold C. lia.
Qed.
Lemma paid_band k i bare q gd v :
 let P:=parentP k i in let e:=altitude k i in
 6+i<=k -> fits k i bare q gd -> exitBand q e v ->
 largeToken P (paidToken v).
Proof.
 intros P e K (A & B & _) Paid.
 pose proof (parent_height k i) as H. fold P e in H. fold e in B.
 pose proof (lower_price k i). pose proof (lower_floor k i).
 pose proof (proj1 (contact_price k i)) as D. fold (parentP k i) in D. fold P in D. unfold Pnx in D.
 assert (L:k<=lin3e35_kap.P0K k).
 { pose proof (lin3e92_crossz.lK_lin k ltac:(lia)).
   change (k<=N.to_nat (23*lin3e35_kap.lK k+4)). lia. }
 unfold reserve_at in A. unfold sizeLimit in B.
 apply (exit_credit P q e v);[unfold Pnx;destruct bare;lia|unfold Pnx;destruct bare;lia|exact Paid].
Qed.
Definition entrance n bare q gd rho i src :=
 let k:=level n in 6+i<=k /\
 lin3e358_entry.room_after n gd (3*p4 (reserve_at bare q))%Z /\
 src=lin3e96_ind.DthAt (S n) false gd (right_at bare q) /\ rho=gd mod 4 /\ fits k i bare q gd.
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
 pose proof (lin3e607_parent.initial_parent (S n) gd (right_at bare q) _
   (Z.of_nat gd,(Z.of_nat gd mod 4)%Z) src A Room (conj (Z.le_refl _) eq_refl) Start) as P.
 destruct (lin3e607_seed.window_seed n src bare q _ (lin3r_rules.le_4_6 _ K) B T P) as (f & j & c & L & R).
 exists f,j,c. destruct L as [U1 V1]. split;[exact (proj2 (Nat2Z.inj_le _ _) U1)|].
 split;[|exact R]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. exact V1.
Qed.
Theorem route i n bare j f Q z w child c :
 let k:=level n in let p:=lower k i in let e:=altitude k i in
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat f<=p4 (e-3))%Z -> p+3<=reserve_at bare j ->
 measured n bare j f Q true p z c ->
 lin3h50_lift.exitTok (upperP k) (atDate k Q) child z w ->
 lin3e233_mark.scales3 child (p-2) -> e=lin3e366_train.sizeD child (p-2) ->
 exists R v last,snd (exitRear bare j e (f mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n R (S Q) (w (paidToken v)) last.
Proof.
 intros k p e Room Min Size Top P (Money & R & Eq & Free)
   (d & ds & row & ss & D & Short & <- & Z0 & W) Scale E.
 rewrite Z0 in Free. rewrite E in Size,Top. rewrite drop_height in Top.
 rewrite E. setoid_rewrite W.
 exact (lin3e626_cross.cross_closed n bare j Q p f c d ds row ss R Room Min Size
          (conj (lin3e599_cross.cross_budget _ _ _ P Money) Top) D Short Scale Eq Free).
Qed.
Lemma limits k i bare q gd : fits k i bare q gd -> 64<=q-2 /\ far_scale (altitude k i) (farSize bare q).
Proof.
 intros (A & B & _).
 pose proof (parent_height k i). pose proof (lower_floor k i). pose proof (lower_price k i).
 pose proof (proj1 (contact_price k i)) as D. unfold Pnx in D. unfold parentP in H.
 unfold reserve_at in A. unfold sizeLimit in B. unfold far_scale,farSize. destruct bare;repeat split;lia.
Qed.

(* The measured train keeps its gap class until the first payment. *)
Definition marked n b q gd rho : account :=
 fun a h Q z c=>exists f,f<=gd /\ f mod 4=rho /\ measured n b q f Q a h z c.
Theorem open_row n b q gd r i src :
 let k:=level n in let s:=nextKind (Swept b) r in let p:=nextSize (Swept b) q (altitude k i) r in
 let d:=dP (profile k i) in
 k=i+6 -> entrance n b q gd r i src ->
 exists rho R dst w,suffix (nextKind s rho) (nextSize s p (S (Pnx d)) rho)=den R 0inf /\
  src -[tm]->+ dst /\ layersAt (rD k) (rR k) 0 (2+i) (callState false n) R 10 w dst /\ lin3i13_top.holdAt d w.
Proof.
 intros k s p d E A. pose proof A as (Li & _ & _ & _ & Bounds). fold k in Bounds,Li.
 destruct (limits k i b q gd Bounds) as [Min Size]. pose proof Bounds as (Cap & Upper & Max).
 assert (K:6<=k) by lia.
 destruct (opening _ _ _ _ _ _ _ A) as (f & j & c & U & M & Run & Seed).
 destruct (lin3h56_five.root_seed false n j (firstHeight k) ltac:(lia)
   (lin3e550_scale.safe_early k 11 ltac:(lia) ltac:(lia)) (lin3e373_cost.scales_jump k)
   (lin3e521_scale.start_spacing k) (lin3e595_return.regular_inputs n j ltac:(lia) (proj1 Seed)))
   as (seed & N & Start).
 pose proof (lin3e762_size.shifted_budget k i b q r ltac:(lia) Upper) as Stable.
 unshelve refine (let Done := lin3e623_top.from_root false n (rH k)
   (S i) ltac:(lia) _ s p
   (conj (proj1 (proj2 Stable)) (proj1 (proj2 (proj2 Stable))))
   (marked n b q gd r) true (firstHeight k) (zStart k j) c seed
   (stable_guard _ _ _ Stable) _ N Start
   (ex_intro _ f (conj U (conj M (proj2 Seed)))) in _).
 - intros a J. split;[reflexivity|].
   destruct (reserve_space k a ltac:(lia) ltac:(lia)) as [Space H].
   exists (rH k a). exact (conj eq_refl (conj Space (fun _=>H))).
 - intro Room. split.
   + intros Q a h z u e w y Bound Fit Step (g & L & Digit & Ready).
     change (e<=lower k i) in Fit.
     destruct (marked_visit n b q g Q a h z u e w y
        (earlier_room n Q _ (Nat.lt_le_incl _ _ Bound) Room) ltac:(lia) Step Ready)
       as (g' & dst & Le & Same & Move & Done).
     exists dst. split;[exact (progress_evstep _ _ _ Move)|].
     exists g'. exact (conj (Nat.le_trans _ _ _ Le L) (conj (eq_trans Same Digit) Done)).
   + intros Q z Bound wf y Exit (g & L & Digit & Ready).
     pose proof (lin3e564_small.short_fit _ _ (proj1 (reserve_space k (S i) ltac:(lia) ltac:(lia)))) as Scale.
     assert (Top:(Z.of_nat g<=p4 (altitude k i-3))%Z) by
        exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) L) Max).
     destruct (route i n b q g Q z wf _ y (earlier_room n Q _ (Nat.lt_le_incl _ _ Bound) Room)
       Min Size Top Cap Ready Exit Scale eq_refl) as (T & v & dst & Rear & Band & Move & Done).
     exists (paidToken v),T,dst. split;[exact (paid_band k i b q gd v Li Bounds Band)|].
     rewrite swept_transition,Digit in Rear. exact (conj Rear (conj Move Done)).
 - destruct Done as (T & dst & w & (rho & _ & Tail) & Finish & End).
   exists rho,T,dst,w. exact (conj Tail (conj (progress_trans _ _ _ _ Run Finish) End)).
Qed.
End All.
End lin3zh0_arrive.

Module lin3f47_edge.
Import lin3e41_tow lin3e584_row.
Definition fullAt k i w := lin3i13_top.holdAt (dP (profile k i)) w.
End lin3f47_edge.

Module lin3v05_band.
Import lin3e20_zone lin3e41_tow lin3e35_kap.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation profile := lin3e584_row.profile.
Local Opaque P0K lin3e584_plan.altitude.
Lemma alt_here k z : altitude k z+3*P0K k=2*dP (profile k z)+z+1.
Proof. rewrite lin3e684_depth.price_at. exact (lin3e684_depth.altitude_line k z). Qed.
Lemma p0_pow k : 1<=k -> 3*P0K k+11=23*4^k.
Proof.
 intro K. induction K as [|k K IH].
 - vm_compute. reflexivity.
 - rewrite (lin3e212_short.next_scale k K),Nat.pow_succ_r'. lia.
Qed.
(* Both price recurrences become homogeneous after centering.
   Raising the level scales F by four, so the top price follows
   from a single quadratic in F. *)
Local Notation price := lin3zh0_arrive.parentP.
Lemma centered k d : k=d+5 ->
 let T:=price k d in let F:=4^(3+d) in
 368*F=3*P0K k+11 /\ 3*T+8+8*F=736*(F*F).
Proof.
 intros K T F. pose proof (p0_pow k ltac:(lia)) as P.
 replace k with (2+(3+d)) in P at 2 by lia. rewrite Nat.pow_add_r in P. change (4^2) with 16 in P. fold F in P.
 split;[lia|]. unfold T,price.
 pose proof (lin3e690_price.pl_balance k (3+d)) as A. fold F in A. unfold PK in A. nia.
Qed.
(* With d intervening rows, the level-five line is the case d = 0. *)
Lemma level_prices k d : k=d+5 ->
 let T:=price k d in let F:=4^(3+d) in
 368*F=3*P0K k+11 /\ 64*(2*P0K k+2)<=T /\ d+5<=P0K k /\
 F*PK k<=T /\ T+3<=F*(PK k+3) /\ P0K (S k)=4*P0K k+11 /\
 dP (profile (S k) d)=16*T+40+32*F.
Proof.
 intros K T F.
 destruct (centered k d K) as (E & A). fold T F in E,A.
 destruct (centered (S k) (S d) ltac:(lia)) as (E' & B).
 change (4^(3+S d)) with (4*F) in E',B. change (price (S k) (S d)) with (dP (profile (S k) d)) in B.
 pose proof (lin3v06_grow.pow_lin d) as L. change (1024*(d+1)<=4*(4*F)) in L.
 replace (4*F*(4*F)) with (16*(F*F)) in B by ring.
 pose proof (lin3e690_price.pl_bounds k (3+d)) as U. fold F (price k d) T in U.
 pose proof (Nat.mul_le_mono_r 64 F (PK k) ltac:(lia)).
 clearbody F T. unfold PK in *. repeat split;lia.
Qed.
Lemma top_facts k i : k=i+6 ->
 let T:=dP (profile k i) in let F:=4^(4+i) in
 368*F=3*P0K k+11 /\ 256*(2*P0K k+2)<=T /\ i+6<=P0K k /\ 256*(i+1)<=F /\
 F*PK k<=T /\ T+3<=F*(PK k+3) /\ P0K (S k)=4*P0K k+11 /\
 dP (profile (S k) (S i))=16*T+40+32*F.
Proof.
 intros K T F. pose proof (level_prices k (S i) ltac:(lia)) as A. cbv zeta in A.
 change (4^(3+S i)) with F in A. change (price k (S i)) with T in A.
 pose proof (lin3v06_grow.pow_lin i) as L. change (1024*(i+1)<=4*F) in L.
 pose proof (Nat.mul_le_mono_r 256 F (PK k) ltac:(lia)).
 clearbody F T. unfold PK in *. repeat split;lia.
Qed.
End lin3v05_band.

Module lin3f49_tail.
Import Individual62 lin3r_rules lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_row String lin3f47_edge lin3e626_kind lin3e584_plan lin3e35_kap lin3b2_rle.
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

(* Subtracting the fixed altitude correction leaves a suffix between
   seven and eight prices, up to the indicated depth terms. *)
Definition tailWidth k d N :=
 let T:=lin3zh0_arrive.parentP k d in 7*T+2*d+23<=N+6*P0K k<=8*T+2*d+8.
Definition tailRange k i := tailWidth k (S i).
Definition tailAt (Tail:nat->Prop) R :=
 exists kind N,(forall o,kind<>Swept o) /\ suffix kind N=den R 0inf /\ Tail N.
Definition contactTail k i := tailAt (tailRange k i).

(* Every opening presents the same tape on visit ten. The level-five
   line has d = 0. An ordinary contact at depth i has d = i+1. *)
Definition tenth o n d Tail src :=
 let k:=level n in
 exists c R w,src -[lin3r_rules.tm]->+ c /\
  lin3h53_stack.layersAt (lin3e588_cost.rD k) (lin3e588_cost.rowValue o k) 0 (S d)
    (lin3e636_base.callState o n) R 10 w c /\
  lin3i13_top.holdAt (lin3zh0_arrive.parentP k d) w /\ tailAt Tail R.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem history_v n t u g r i src :
 let k:=level n in k=i+6 -> lin3zh0_arrive.entrance n t u g r i src ->
 tenth false n (S i) (tailRange k i) src.
Proof.
 intros k E A.
 destruct (lin3zh0_arrive.open_row n t u g r i src E A) as
   (rho & R & dst & w & Tail & Run & Stack & Full).
 destruct A as (_ & _ & _ & _ & Lo & Hi & _). fold k in Lo,Hi.
 exists dst,R,w. split;[exact Run|]. split;[exact Stack|]. split;[exact Full|].
 unfold lin3e476_step.reserve_at in Lo. unfold lin3e618_range.sizeLimit in Hi.
 pose proof (lin3zh0_arrive.lower_price k i) as D. pose proof (lin3i18_cap.alt_low k i) as Alt.
 assert (U2:2<=u) by (destruct t;clear - Lo;lia).
 fold k in Tail. set (q:=S (Pnx (dP (profile k i)))) in *.
 destruct (tail_any t u r rho (altitude k i) q U2) as (Pw & Kd).
 set (s:=nextKind (Swept t) r) in *.
 set (p:=nextSize (Swept t) u (altitude k i) r) in *.
 exists (nextKind s rho),(nextSize s p q rho).
 split;[intros o;destruct Kd as [H|[H|H]];rewrite H;discriminate|].
 split;[destruct Kd as [H|[H|H]];rewrite H in Tail|-*;exact Tail|].
 pose proof (lin3v05_band.alt_here k i) as HA.
 unfold tailRange,tailWidth,q,Pnx in *. cbv zeta in Pw|-*.
 change (lin3zh0_arrive.parentP k (S i)) with (dP (profile k i)). destruct t;clear - Alt HA D Lo Hi Pw;lia.
Qed.
End Far.
End lin3f49_tail.

Module lin3v05_end.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e35_kap lin3e93_sweep.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation profile := lin3e584_row.profile.
Lemma limit_lin P a : a<=P -> 16*(a*P)<=lin3e714_train.limit P.
Proof.
 intro A. unfold lin3e714_train.limit. rewrite Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r _ _ P A). nia.
Qed.
(* The line and the two contact exits pay for the next level
   with the same suffix estimate, including the first line. *)
Definition endBounds m d Pc q p :=
 let k:=level m in let a:=altitude k d in
 lin3e740_train.trainRoom Pc q p /\ 66<=q /\ Pc+8<=a /\
 lin3zh0_arrive.lower k d+20<=q+p+2 /\ q+p+5+5<=a.

Lemma end_facts n d p :
 let k:=level n in let T:=lin3zh0_arrive.parentP k d in let C:=Pnx T in
 k=d+5 -> lin3f49_tail.tailWidth k d p ->
 (128<=p /\ p+2<=PEof C /\ 21*T+p+5<=lin3e714_train.limit p) /\
 forall y,9*T+23<=y<=23*T+25 -> endBounds (S n) d (PEof C) y p.
Proof.
 intros k T C K Range. unfold lin3f49_tail.tailWidth in Range. cbv zeta in Range. fold T in Range.
 destruct (lin3v05_band.level_prices k d K) as (F & HT & Hz & _ & _ & P & Next).
 fold T in HT,Next.
 pose proof (lin3v05_band.alt_here (S k) d) as A.
 pose proof (lin3zh0_arrive.lower_price (S k) d) as D.
 pose proof (limit_lin p 4 ltac:(lia)).
 unfold endBounds,lin3e740_train.trainRoom,C,PEof,Pnx. cbv zeta.
 change (level (S n)) with (S k).
 split;[repeat split;lia|intros y Y;repeat split;lia].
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
 split;[|reflexivity]. destruct Eb as (B & U & M).
 refine (lin3xv5_poly.word_slot _ _ _ _ _ R D4 Ea _ M Tk). lia.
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
 split;[|reflexivity]. exact (lin3xv5_poly.pair_slot _ _ _ _ _ _ R D4 Ea Eb Ec Tk).
Qed.
End Slots.
End lin3i49_form.

Module lin3i48_shape.
Import Individual62 lin3e20_zone lin3e41_tow lin3e584_row String lin3e223_place.
Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma lift_contact k i : lin3f27_fold.liftP (2+i) (Pnx (upperP k))=dP (lin3e584_row.profile k i).
Proof.
 change (lin3f27_fold.liftP i (lin3e38_lvl.PL k 4)=lin3e38_lvl.PL k (4+i)).
 generalize 4. induction i as [|i IH];intro j.
 - rewrite Nat.add_0_r. reflexivity.
 - rewrite Nat.add_succ_r. exact (IH (S j)).
Qed.
Lemma lift_price k d : lin3f27_fold.liftP (S d) (Pnx (upperP k))=lin3zh0_arrive.parentP k d.
Proof. destruct d as [|i];[reflexivity|exact (lift_contact k i)]. Qed.
End lin3i48_shape.

Module lin3v05_front.
Import lin3e137_cnt.
Lemma cnt_closed m :
 46*4^(m+2)<=6*cntA m false+3*m+22 /\ 6*cntA m false+3*m+19<=46*4^(m+2).
Proof.
 pose proof (kL_closed m) as H.
 replace (4^Z.of_nat (m+2))%Z with (Z.of_nat (4^(m+2))) in H by (rewrite Nat2Z.inj_pow;reflexivity).
 unfold cntA. destruct (Nat.even m);lia.
Qed.
End lin3v05_front.

Module lin3v05_step.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e671_law lin3e35_kap.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque rootDate.
Theorem limit_top k z : k=z+6 -> 48*dP (profile k z)<=lin3e714_train.limit (Pnx (PK k)).
Proof.
 intro K. destruct (lin3v05_band.top_facts k z K) as (HF & _ & _ & _ & _ & L2 & _). cbv zeta in HF,L2.
 assert (A:4^(4+z)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (lin3v05_end.limit_lin (Pnx (PK k)) (4^(4+z)) A) as L.
 assert (B:3*(PK k+3)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (Nat.mul_le_mono_l _ _ (4^(4+z)) B) as M.
 rewrite Nat.mul_assoc,(Nat.mul_comm (4^(4+z)) 3),<-Nat.mul_assoc in M.
 revert L2 L M. generalize (lin3e714_train.limit (Pnx (PK k))),(4^(4+z)*Pnx (PK k)),(4^(4+z)*(PK k+3)),
  (dP (profile k z)). intros. lia.
Qed.
Lemma odd_two n : (n+4) mod 4=2 -> Nat.odd (S n)=true.
Proof.
 intro H. pose proof (Nat.div_mod_eq (n+4) 4) as E. rewrite H in E.
 apply Nat.odd_spec. exists (2*((n+4)/4)-1). revert E. generalize ((n+4)/4). intros a E. lia.
Qed.
End lin3v05_step.

Module lin3v06_dates.
Import lin3e83_law lin3e547_amount lin3e547_unit lin3e547_bounds lin3e669_origin
 lin3e671_law lin3e699_guard lin3e699_bound.
Local Open Scope Z_scope.
Local Opaque rootDate lastTurn pK.

(* The predecessor passes and the stopping turn fails. Read both
   inequalities directly from the same charge estimate. *)
Theorem turn_hi k :
 (6<=k)%nat -> 35991*(Z.of_nat (lastTurn k)+1)+1000*(2*Z.of_nat k+129)<1000*pK k.
Proof.
 intro K. destruct (turn_spec k K) as (J & _ & B).
 pose proof (turn_bits k (lastTurn k-1)) as T.
 rewrite B in T by lia. lia.
Qed.
(* Apply the early payment and late failure bounds on the two
   sides of the root date. *)
Theorem root_hi k :
 (6<=k)%nat -> 73983*(Z.of_nat (rootDate k)-1)+2000*(2*Z.of_nat k+162)<2000*pK k.
Proof.
 intro K. pose proof (root_date k ltac:(lia)) as F.
 pose proof (bottom_age k _ ltac:(lia) F) as Age.
 pose proof (proj1 (root_bits k (rootDate k-1) ltac:(lia)) (proj1 F (rootDate k-1)%nat ltac:(lia))). lia.
Qed.
Theorem root_lo k :
 (5<=k)%nat -> 2000*pK k<=73984*Z.of_nat (rootDate k)+2000*(2*Z.of_nat k+177).
Proof.
 intro K. pose proof (proj2 (root_bits k _ ltac:(lia)) (proj2 (root_date k ltac:(lia)))). lia.
Qed.
(* At level five the lower bound is tight. Count groups of four
   so the same estimate covers every larger root. *)
Local Open Scope nat_scope.
Import lin3e35_kap lin3e223_place lin3e41_tow lin3e584_row.
Local Transparent pK.
Lemma root_growth k : 5<=k ->
 4*(k-4)<=4^(k-4) /\ 53*4^(k-4)<=rootDate k+4.
Proof.
 intro K. pose proof (root_lo k K) as R. unfold pK in R.
 pose proof (lin3v05_band.p0_pow k ltac:(lia)).
 assert (E:4^k=256*4^(k-4)) by (change 256 with (4^4);rewrite <-Nat.pow_add_r;f_equal;lia).
 assert (F:4^(k-4)=4*4^(k-5)) by (replace (k-4) with (S (k-5)) by lia;apply Nat.pow_succ_r').
 pose proof (Nat.pow_gt_lin_r 4 (k-5) ltac:(lia)). lia.
Qed.
Lemma root_big k : 6<=k -> 2*(8*k+64)<=rootDate k.
Proof. intro K. pose proof (root_growth k ltac:(lia)). lia. Qed.
Lemma initial_credit k i q : k=i+6 -> q<=lastTurn k+2 ->
 q*(upperP k+4)<=15*dP (profile k i).
Proof.
 intros K Q. pose proof (turn_hi k ltac:(lia)) as H. unfold pK in H.
 destruct (lin3v05_band.top_facts k i K) as (D & _ & _ & _ & T & _). cbv zeta in D,T.
 set (F:=4^(4+i)) in *.
 assert (A:2*q<=7*F) by lia.
 assert (B:7*(upperP k+4)<=30*PK k) by (unfold upperP,lin3e20_zone.Pnx,PK;lia).
 pose proof (Nat.mul_le_mono_r _ _ (upperP k+4) A).
 pose proof (Nat.mul_le_mono_l _ _ F B). clear - T H0 H1. nia.
Qed.
End lin3v06_dates.
