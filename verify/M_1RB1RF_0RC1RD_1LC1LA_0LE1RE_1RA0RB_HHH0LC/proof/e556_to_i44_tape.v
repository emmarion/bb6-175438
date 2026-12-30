(* 40 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int
 e122_to_i44_rear e12_to_e12_place e131_to_f79_base e134_to_i06_rear e17_to_e54_endl e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e235_to_x75_room
 e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e33_to_e108_tow e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e407_to_e490_ten e40_to_e273_merge e415_to_e415_join e445_to_i49_final e478_to_e478_gen e488_to_e607_rise
 e494_to_h10_route e495_to_e498_short e516_to_e581_gate e540_to_e559_prefix e558_to_e583_call e74_to_e96_ind e77_to_e98_inst
 e84_to_e734_frozen e9_to_e16_pi f10_to_f10_stage h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e729_caller.
Import lin3r_rules lin3e41_tow lin3e257_forget lin3e551_read lin3e565_seed lin3e565_tail lin3e566_stream lin3e570_row lin3e636_ports
 lin3e570_quiet.
Local Opaque rowIn rowFund present thirdLength.
Definition returnFields d r m :=
 let j:=thirdLength m in let h:=thirdDate j in
 advanceFields d r h (m-h) (h/2,rowGap d r j,None,None).
Definition returnedRow d r m z w :=
 present d r m z /\ visible z=returnFields d r m /\ List.tl z=w.
Lemma last_quiet A d r m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> j<=m<=j+3 ->
 (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst w,c -[tm]->* dst /\ A R m w dst /\ present d r m w /\
 visible w=advanceFields d r j (m-j) (visible z) /\ List.tl w=List.tl z.
Proof.
 intros Flat J F P V H.
 destruct (quiet_exact lin3e540_visit.regularFees d r j (m-j) z false 0 (fun i W=>F i ltac:(lia)) P ltac:(lia))
   as (w & Run & End & G & E).
 destruct (lin3e636_base.run_plan (Flat R) Run H ltac:(lia) (le_n _)) as (mid & Move & Next).
 replace (j+(m-j)) with m in End,Next by lia.
 exists mid,w. exact (conj Move (conj Next (conj End (conj E G)))).
Qed.
End lin3e729_caller.

Module lin3e666_tail.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e221_loop lin3e223_place lin3e570_lift lin3e551_read lin3e558_quiet lin3e569_track
 lin3e514_deficit lin3h05_origin lin3e636_ports lin3e636_base.
Local Opaque upperP.
Definition flexible P (A:visitState) :=
 forall R j z c T w, A R j z c -> runsZ P z R=runsZ P w T -> A T j w c.
Lemma free_flexible o n : flexible (upperP (level n)) (freeAtO o n).
Proof. intros R j z c T w H E. unfold freeAtO,denZ. rewrite <-E. exact H. Qed.
Lemma slots_tail d r u G z t R w T :
 emptySlots d r u G z t ->
 runsZ (Pnx (dP d)) t R=runsZ (Pnx (dP d)) w T ->
 exists y,emptySlots d r u G y w /\ runsZ (dP d) z R=runsZ (dP d) y T.
Proof.
 intros (((S0 & B & a & b & t' & -> & E) & V) & M & H) Eq.
 change (t'=t) in H. subst t'.
 exists (lvOf (dP d) (lin3e570_row.rowList d r u,B,a,b)::w). split.
 - split;[|exact (conj M eq_refl)]. split;[|exact V]. split;[exact S0|].
   exists B,a,b,w. exact (conj eq_refl E).
 - cbn [runsZ lvOf]. rewrite Eq. reflexivity.
Qed.
Theorem clock_flexible o n : flexible (Pnx (upperP (level n))) (callState o n).
Proof.
 intros R j z c T w H E.
 unfold callState,atCall,lin3h52_root.rowD,lin3h15_e505_step.line in H |- *.
 refine (free_flexible o n R _ _ _ T _ H _).
 destruct (lvOf _ _) as [[gs x] y]. cbn [runsZ]. rewrite <-E. reflexivity.
Qed.
End lin3e666_tail.

Module lin3e674_clock.
Import lin3r_rules lin3e636_ports lin3e672_lean.
Definition walkingVisits P (g:nat->Z) m (A:visitState) :=
 forall R j t c v Tail,S j<=m -> A R j t c -> walks P (g j) t R v Tail ->
 exists dst,c -[tm]->+ dst /\ A Tail (S j) v dst.
End lin3e674_clock.

Module lin3e716_turn.
Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e227_upper lin3e318_three lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e659_bound
 lin3e661_place lin3e663_drift lin3e664_solid lin3e664_prefix lin3e664_head lin3e672_lean lin3e672_return lin3e675_drop lin3e675_zero lin3e695_drop
 lin3e695_turn lin3e716_rear lin3e9_inv lin3e103_asc.
Local Opaque wideMarker valueAt tollL.
Definition digitOK d r u :=
 (valueAt d r u (wideMarker d r u) mod mZ (dh d)=dc d)%Z.
(* A turn enters over a single saved row and leaves the next row
   intact over B. Only its output may need a new decomposition. *)
(* A held fee can leave one more marker than the slot started with. *)
Definition slotTurn d r u h j G a b T B :=
 exists w Y,walks (dP d) (rowIn d r u) [(passGaps d r u h++[G],a,b)] T w Y /\
   kept d r (S u) j Y w B.
Definition slotWalk d r u h := slotTurn d r u h h.
Lemma walk_flat P x pre R post T A B :
 A=runsZ P pre R -> runsZ P post T=B ->
 walks P x pre R post T -> walks P x [] A [] B.
Proof.
 intros -> <- H. unfold walks,AscW,AscWR,denZ. cbn [runsZ]. exact H.
Qed.
(* At a saved date there is only one physical tape before and after
   the turn. The two branches choose their own temporary decompositions. *)
Theorem turn_kept d r u m B :
 let P:=dP d in let h:=wideMarker d r u in
 viable d r -> rapid d -> linedUp d -> permit d r u -> intact d r u m ->
 m<=u -> fitsRow d r u m -> forced d r u -> digitOK d r u ->
 walks P (rowIn d r u) [] (trailRuns (passGaps d r u m) B) []
   (trailRuns (passGaps d r (S u) h) (putRear d r u m B)).
Proof.
 intros P h V A L Test I0 M J F Digit.
 assert (Old:kept d r u m (trailRuns (passGaps d r u m) B) [] B) by exact (conj I0 eq_refl).
 unfold fitsRow in J. fold h in J.
 assert (H:h<=m) by (destruct J as [J|[J _]];lia).
 destruct (usable _ _ u V) as (_ & New & Bounds).
 unfold putRear. fold h P. destruct (Z.leb (tollL P) (valueAt d r u h)) eqn:Cost.
 - apply Z.leb_le in Cost.
   pose proof (proj2 (place_again d r u m V Test I0 H Cost)) as Act.
   pose proof (proj2 (take_intact _ _ _ _ _ H I0)) as E0.
   unfold h in E0. rewrite E0 in Act.
   set (Y:=remainderAt d r u m h B).
   refine (walk_flat _ _ _ _ _ _ _ _ (cut_kept _ _ _ _ _ _ _ _ Old H)
     (proj2 (keep_paid d r u h Y New)) _).
   intros X G. exact (ascV_W _ _ _ _ _ _ (Act X) G Y).
 - apply Z.leb_gt in Cost.
   assert (J0:h<m) by (destruct J as [J|[_ J]];[exact J|unfold pays in J;fold P h in J;lia]).
   pose proof (proj1 (take_intact _ _ _ _ _ H I0)) as I.
   pose proof (proj1 V) as D.
   assert (Steps:paidSteps d r u h).
   { intros j E. split;[|exact (Test _ E)].
     exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Bounds j E))). }
   set (Y:=remainderAt d r u m (S h) B).
   set (K:=fall d (valueAt d r u h)).
   refine (walk_flat _ _ _ _ _ _ _ _ (cut_kept _ _ _ _ _ _ _ _ Old J0)
     (proj2 (keep_lean d r u h K Y New)) _).
   rewrite pass_more. exact (drop_walk d r u h K Y V A ltac:(lia) I Steps (conj F Cost)
    (proj2 (aligned_drop d _ L Digit (conj F Cost)))).
Qed.
End lin3e716_turn.

Module lin3e716_iter.
Import lin3r_rules lin3e39_inst lin3e41_tow lin3e318_three lin3e570_row lin3e659_bound lin3e663_drift lin3e664_prefix lin3e666_tail lin3e674_clock
 lin3e675_zero lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e716_turn.
Local Opaque wideMarker.
Definition savedCount d r u m t :=
 match t with 0=>m | S a=>wideMarker d r (u+a) end.
Fixpoint rearAfter d r u m t B :=
 match t with
 | 0=>B
 | S a=>putRear d r (u+a) (savedCount d r u m a) (rearAfter d r u m a B)
 end.
Definition canKeep d r u m :=
 m<=u /\ fitsRow d r u m /\ forced d r u /\ digitOK d r u /\ permit d r u.
(* The marked prefix can be certified at an earlier date p.
   Once the boundary is inside it, drift keeps every later read there. *)
Lemma keep_later d r p u m :
 viable d r -> rapid d -> durable d r p -> markedFrom d r p ->
 p<=u -> wideMarker d r u<=p/2 -> m<=u -> fitsRow d r u m -> forced d r u ->
 forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros V A Long Mark P I M Fit F t.
 pose proof (Nat.Div0.mul_div_le p 2) as Half.
 assert (N:savedCount d r u m t<=u+t /\ fitsRow d r (u+t) (savedCount d r u m t)).
 { destruct t as [|t];cbn [savedCount].
   - rewrite Nat.add_0_r. split;assumption.
   - rewrite Nat.add_succ_r. destruct (drift d r u t V A F) as [G H].
     split;[lia|exact (next_fits d r (u+t) V A G)]. }
 destruct (drift d r u t V A F) as [G H].
 split;[exact (proj1 N)|]. split;[exact (proj2 N)|]. split;[exact G|].
 split;[exact (Mark (u+t) (wideMarker d r (u+t)) ltac:(lia) ltac:(lia))|].
 intros j J. exact (Long (u+t) j ltac:(lia) ltac:(lia) (proj2 (proj2 (usable d r (u+t) V)) _ J)).
Qed.
(* The first state may itself have taken a turn to reach. Track
   strict progress from the starting date u across the whole run. *)
Lemma walk_interval A P g u a b B c :
 walkingVisits P g b A -> a<=b ->
 (forall j,a<=j<b -> lin3e672_lean.walks P (g j) [] (B j) [] (B (S j))) ->
 (exists s,c -[tm]->* s /\ A (B a) a [] s /\ (u<a -> c -[tm]->+ s)) ->
 exists dst,c -[tm]->* dst /\ A (B b) b [] dst /\ (u<b -> c -[tm]->+ dst).
Proof.
 intros Walk L More First.
 enough (Go:forall n,a<=n -> n<=b -> exists dst,c -[tm]->* dst /\ A (B n) n [] dst /\ (u<n -> c -[tm]->+ dst))
   by exact (Go _ L (le_n _)).
 intros n H. induction H as [|n H IH];intro J;[exact First|].
 destruct (IH ltac:(lia)) as (s & Path & State & _).
 destruct (Walk _ _ _ _ _ _ J State (More n ltac:(lia))) as (dst & Act & End).
 pose proof (evstep_progress_trans _ _ _ _ Path Act) as Run.
 exists dst. exact (conj (progress_evstep _ _ _ Run) (conj End (fun _=>Run))).
Qed.
End lin3e716_iter.

Module lin3e729_slots.
Import List lin3e20_zone lin3e257_budget.
Definition slotRuns P (v:fields) T :=
 let '(_,G,a,b):=v in trailRuns [G] (runsA P a (runsB P b T)).
End lin3e729_slots.

Module lin3e729_row.
Import lin3r_rules lin3e39_inst lin3e41_tow lin3e318_three lin3e664_prefix lin3e695_drop lin3e695_turn lin3e665_align.
(* Readiness depends on the rate of growth, without the index of
   the row. A factor of 50 pays the toll after a crossing and gives
   the two saved markers before a bounded final price. *)
Definition readyRow d r u :=
 (50<=dlam d)%Z /\ rapid d /\ linedUp d /\ markedFrom d r u.
Lemma lands d r u : viable d r -> readyRow d r u -> durable d r u.
Proof. intros V (_ & _ & A & M). exact (durable_marked d r u (proj1 V) (proj1 A) M). Qed.
Lemma price_nonneg d r u : viable d r -> (0<=lin3e570_row.rowPrice d r u)%Z.
Proof.
 intro V. pose proof (Nat.Div0.mul_div_le u 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (floor_at d r u (u/2) V ltac:(lia))).
Qed.
End lin3e729_row.

Module lin3e732_parent.
Import List lin3e41_tow lin3e570_row lin3e551_read lin3e569_track lin3e675_close lin3e34_tr lin3e20_zone lin3e729_slots lin3e323_base lin3e716_rear.
Lemma clock_keep d r u z R :
 present d r u z ->
 kept d r u (u/2) R z
   (slotRuns (dP d) (visible z) (runsZ (Pnx (dP d)) (tl z) R)).
Proof.
 intro P. pose proof (proj1 (whole_prefix _ _ _ _ R P)) as I.
 destruct (proj1 P) as (_ & G & a & b & t & Eq & F).
 subst z. rewrite visible_row. split;[exact I|].
 cbn [slotRuns runsZ lvOf tl]. rewrite split_trail. reflexivity.
Qed.
End lin3e732_parent.

Module lin3e766_growth.
Import lin3e41_tow lin3e318_three lin3e573_order lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_head lin3e675_zero lin3e695_turn
 lin3e665_align Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e39_inst lin3e227_upper lin3e716_iter ListNotations.
Local Open Scope nat_scope.
Local Opaque tollL valueAt.
Lemma next_toll d r u j :
 viable d r -> (50<=dlam d)%Z -> rapid d -> j<=u ->
 (dM d<valueAt d r u j)%Z -> (tollL (dP d)<=valueAt d r (S u) j)%Z.
Proof.
 intros V L (_ & K & M & _ & _ & Cost) J Excess.
 rewrite aged_mark by (exact (proj1 V)||assumption). nia.
Qed.
Lemma restart_visits d r u :
 viable d r -> (50<=dlam d)%Z -> rapid d -> durable d r u -> markedFrom d r u ->
 (dM d<valueAt d r u (u/2))%Z ->
 forall t,canKeep d r (S u+t) (savedCount d r (S u) (u/2) t).
Proof.
 intros V L A Long Mark X. pose proof (Nat.Div0.mul_div_le u 2) as Half.
 pose proof (next_toll d r u (u/2) V L A ltac:(lia) X) as T.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as B.
 destruct (reached_bar d r (S u) (u/2) (Nat.Div0.div_le_mono u (S u) 2 ltac:(lia)) ltac:(lia))
   as [F H].
 refine (keep_later d r u (S u) (u/2) V A Long Mark ltac:(lia) H ltac:(lia) _ F).
 destruct (Nat.eq_dec (wideMarker d r (S u)) (u/2)) as [E|N].
 - right. split;[exact H|]. unfold pays. rewrite E. exact T.
 - left. lia.
Qed.
End lin3e766_growth.

Module lin3e766_roll.
Import lin3e594_prefix lin3e20_zone lin3e716_iter.
Definition afterPasses d r u h m B :=
 trailRuns (passGaps d r m (savedCount d r u h (m-u)))
   (rearAfter d r u h (m-u) B).
End lin3e766_roll.

Module lin3f16_older.
Import List lin3e35_kap lin3e714_reserve lin3e714_train lin3e715_saved lin3e659_bound lin3e653_find lin3e699_guard lin3e712_rest lin3e93_sweep.
Local Opaque previousGaps.
Lemma tagged_train r P j h gs :
 (1<=r)%Z -> 128<=P -> j<>KV -> Forall (taggedGap P) gs ->
 forall q s,64<=q -> q+length gs<=limit P ->
 margin r (p4 P) j h q 3 s ->
 exists d,vtrain s gs=Some d /\ margin r (p4 P) j h (q+length gs) 3 d.
Proof.
 intros R L J G. induction G as [|g gs [X T] H IH];intros q s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (scale_marker r P j h q 3 s g R L ltac:(lia) J F X)
     as (u & E & V). rewrite T in V.
   cbn [vtrain]. rewrite E. replace (q+S (length gs)) with (S q+length gs) by lia.
   exact (IH (S q) u ltac:(lia) ltac:(lia) V).
Qed.
Lemma last_small k : lastTurn k<=P0K k.
Proof. unfold lastTurn. exact (proj1 (boundary_spec _ (P0K k))). Qed.
Local Opaque lastTurn.
End lin3f16_older.

Module lin3f17_row.
Import lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e715_saved lin3e93_sweep.
Definition rowK (f:bool) := if f then K1 else KE.
Definition rowH (f:bool) := if f then 1 else 0.
Definition rowAt mg P f q b := margin mg (p4 P) (rowK f) (rowH f) q b.
Lemma rowK_ok f : rowK f<>KV.
Proof. destruct f;discriminate. Qed.
Lemma rejoin_h r P h q s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P ->
 margin r (p4 P) KV h q 3 s -> taggedGap P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) KE h q 3 d.
Proof.
 intros R L (Q & U) F ((A & B) & E). pose proof (big_price P L). pose proof (small_cost P q L U). rewrite <-E.
 apply (turn_any r (p4 P) h q 3 s g R);auto;lia.
Qed.
End lin3f17_row.

Module lin3f27_link.
Import lin3e0_fastphi lin3e9_unit lin3e20_zone lin3e41_tow lin3e111_marg lin3e227_upper lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop
 lin3e714_reserve lin3e716_iter lin3e717_paid lin3e715_saved lin3e51_wakef lin3e714_train lin3f16_older lin3e257_budget lin3e105_skel
 lin3e729_slots lin3f17_row lin3e93_sweep.
Local Opaque valueAt wideMarker p4 BQ.
Inductive front := FE | F1 | FV.
Definition fK fr := match fr with FE=>KE | F1=>K1 | FV=>KV end.
(* The same saved gaps are crossed at either head digit. *)
Definition headDigit fr x := match fr with F1=>1-x | _=>x end.
Definition atHead x mg P fr q s := margin mg (p4 P) (fK fr) (headDigit fr x) q 3 s.
Definition fH fr := match fr with F1=>1 | _=>0 end.
Definition frontAt mg P fr q s := margin mg (p4 P) (fK fr) (fH fr) q 3 s.
Definition afterGaps fr n := match fr with FV=>match n with 0=>FV | S _=>FE end | _=>fr end.
Definition gapAdj fr n := match fr with FV=>match n with 0=>0 | S _=>1 end | _=>0 end.
(* An empty train preserves the residue. The first saved marker resets
   it to three and lets FV rejoin FE without gaining a unit of width. *)
Lemma gaps_from mg P h fr b gs q s :
 (1<=mg)%Z -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 (fr=FV -> b=3) ->
 margin mg (p4 P) (fK fr) (headDigit fr h) q b s ->
 let out:=afterGaps fr (length gs) in
 exists e,vtrain s gs=Some e /\
   margin mg (p4 P) (fK out) (headDigit out h) (q+length gs-gapAdj fr (length gs))
     (match length gs with 0=>b | S _=>3 end) e.
Proof.
 intros R L T Q Lim B H. destruct T as [|g gs G T];cbn [length] in *.
 - exists s. destruct fr;cbn [afterGaps gapAdj];
     rewrite Nat.add_0_r,Nat.sub_0_r;exact (conj eq_refl H).
 - assert (E:exists v,vmk s g=Some v /\
     margin mg (p4 P) (fK (afterGaps fr 1)) (headDigit fr h) (S q-gapAdj fr 1) 3 v).
   { assert (K:fr=FV \/ fK fr<>KV) by (destruct fr;[right;discriminate|right;discriminate|left;reflexivity]).
     destruct K as [J|J].
     - subst fr. rewrite (B eq_refl) in H. cbn [gapAdj Nat.sub]. rewrite Nat.sub_0_r.
       exact (rejoin_h mg P h q s g R L ltac:(lia) H G).
     - destruct G as (X & Gr).
       destruct (scale_marker mg P (fK fr) (headDigit fr h) q b s g R L ltac:(lia) J H X)
         as (v & V & A).
       rewrite Gr in A. exists v. destruct fr;[| |contradiction];
         cbn [gapAdj];rewrite Nat.sub_0_r;exact (conj V A). }
   destruct E as (v & V & A).
   assert (D:gapAdj fr 1<=1) by (destruct fr;cbn [gapAdj];lia).
   destruct (tagged_train mg P (fK (afterGaps fr 1)) (headDigit fr h) gs R L
     ltac:(destruct fr;discriminate) T (S q-gapAdj fr 1) v ltac:(lia) ltac:(lia) A) as (e & X & W).
   exists e. cbn [vtrain]. rewrite V. split;[exact X|].
   replace (S q-gapAdj fr 1+length gs) with (q+S (length gs)-gapAdj fr 1) in W by lia.
   destruct fr;exact W.
Qed.
Lemma gaps_head x mg P fr gs q s :
 (1<=mg)%Z -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 atHead x mg P fr q s ->
 exists e,vtrain s gs=Some e /\
  atHead x mg P (afterGaps fr (length gs)) (q+length gs-gapAdj fr (length gs)) e.
Proof.
 intros R L T Q Lim H.
 pose proof (gaps_from mg P x fr 3 gs q s R L T Q Lim (fun _=>eq_refl) H) as Read.
 destruct (length gs);exact Read.
Qed.
Lemma gaps_front mg P fr gs q s :
 (1<=mg)%Z -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 frontAt mg P fr q s ->
 exists e,vtrain s gs=Some e /\
  frontAt mg P (afterGaps fr (length gs)) (q+length gs-gapAdj fr (length gs)) e.
Proof. exact (gaps_head 0 mg P fr gs q s). Qed.
Definition wordOK P g :=
 let p:=2*P+3 in
 bchk p g=true /\ (forall q,q<=limit (2*P+1) -> (BQ q<=Z.of_N (g-bneed p))%Z) /\
 (Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z /\ rN (g-bneed p)=3.
Lemma p4_nonneg a : (0<=p4 a)%Z.
Proof. rewrite p4_eq. apply Z.pow_nonneg. lia. Qed.
Lemma limit_mono a b : a<=b -> limit a<=limit b.
Proof. intro H. unfold limit. apply Nat.pow_le_mono_l. lia. Qed.
Definition botFront fr (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in
 match a,b with None,None=>afterGaps fr 1 | Some _,None=>match fr with FE=>FV | _=>FE end | _,_=>F1 end.
Lemma gapAdj_le fr n : gapAdj fr n<=1 /\ gapAdj fr n<=n.
Proof. destruct fr,n;cbn;lia. Qed.
(* Marker zero alone controls the fee when the whole row has been
   spent. Until then its price is already below the ceiling. *)
Definition feeBound d r u :=
 (valueAt d r u 0-tollL (dP d)<=64*p4 (dP d))%Z.
Definition paidOK d r u0 := forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> feeBound d r u -> y<=limit P -> (tollL P<=x)%Z -> endBounds P y (Z.to_N (x-tollL P)).
Definition midOK d r u0 := forall u y K,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> y<=limit P -> (x<tollL P)%Z -> dropAt d x K -> (BQ y<=Z.of_N (6*LpF K))%Z.
Definition leanOK d r u0 := forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 let D:=(tollL P-x)%Z in let g:=(Z.of_N (gapAt d r u h)-4*D-12)%Z in
 u0<=u -> y<=limit P -> (AP P<x<tollL P)%Z ->
 (0<=3*D+12<=64*p4 P)%Z /\ endBounds P y (Z.to_N g).
Definition rowGrow d r u m := savedCount d r u (u/2) (m-u)+(m-u)*(dP d+3)+u/2+3*dP d+10.
End lin3f27_link.

Module lin3i36_visit.
Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e570_chain lin3e582_flow lin3e583_block lin3e636_ports
 lin3e666_tail lin3e674_clock lin3h50_lift.
Import lin3e636_base.
Definition visitsV P (g:nat->Z) m (A:visitState) :=
 flexible P A /\ walkingVisits P g m A.
Theorem flexible_over A d r : flexible (dP d) A -> flexible (Pnx (dP d)) (overV A d r).
Proof.
 intros F R j z c T w (v & B & H) E. unfold overRow in B.
 destruct (slots_tail _ _ _ _ _ _ _ _ _ B E) as (y & L & Eq).
 exists y. exact (conj L (F _ _ _ _ _ _ H Eq)).
Qed.
(* Any flat stretch up to an earlier date is a sequence of walks.
   We need to lift only the single-walk property to the next row. *)
Lemma flat_of_walking P g m A b : b<=m -> walkingVisits P g m A -> flatVisits P g b A.
Proof.
 intros B Walk R. apply ascent_steps.
 intros i z s v I Next Up.
 apply (Walk R i z s v R ltac:(lia) Next).
 intros X G. exact (lin3e103_asc.ascV_W _ _ _ _ _ _ (Up X) G R).
Qed.
Theorem over_visits A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 visitsV (dP d) (rowIn d r) m A -> visitsV (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay [F Walk]. split;[exact (flexible_over A d r F)|].
 intros R j t c v Tail Hj (z & O & Start) Run.
 destruct (frame_parent lin3e540_visit.regularFees d r j z false 0 t Rg (fun l H=>Pay l ltac:(lia)) O)
   as (s & B & Path & Frame & NextRow).
 assert (L:thirdDate (S j)<=m) by (unfold thirdDate in *;lia).
 assert (E:thirdDate (S j)=S (thirdDate j+3)) by (unfold thirdDate;lia).
 pose proof (flat_of_walking _ _ _ _ _ L Walk) as Flat.
 destruct (run_plan (Flat R) Path Start ltac:(lia) (le_n _)) as (mid & Move & Next).
 destruct (Walk R (thirdDate j+3) s mid _ Tail ltac:(lia) Next (lin3e673_carry.parent_walk Frame Run)) as (dst & Back & Done).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Move Back)|].
 exists (B v). split;[exact (NextRow v)|]. rewrite E. exact Done.
Qed.
End lin3i36_visit.

Module lin3f27_fold.
Import lin3e20_zone.
Fixpoint liftP n P := match n with 0=>P | S a=>liftP a (Pnx P) end.
End lin3f27_fold.

Module lin3e767_walk.
Import List lin3e9_unit lin3e27_merge lin3e34_tr.
Local Open Scope Z_scope.
Local Opaque KR.
Definition spentSlot P x g :=
 ([Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true)],@None N,
  Some (Z.to_N (Z.of_N g-4-MRof P x))).
End lin3e767_walk.

Module lin3f56_lean.
Import List lin3e9_unit lin3e38_sz lin3e41_tow lin3e111_marg lin3e123_tg lin3e227_upper lin3e573_order lin3e665_align lin3e714_train lin3e0_fastphi
 lin3e669_align lin3e657_gap lin3e659_bound lin3e664_prefix lin3e707_cost lin3e717_paid lin3e318_three lin3e717_lean lin3e725_tag lin3e93_sweep
 lin3e717_cap lin3e108_end lin3f27_link.
Local Open Scope Z_scope.
Local Opaque valueAt wideMarker.
Definition clearOK d r (u0:nat) := forall (u y:nat),
 let P:=dP d in let x:=valueAt d r u (wideMarker d r u) in
 (u0<=u)%nat -> (y<=lin3e714_train.limit P)%nat -> 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Lemma old_value d r u j : plainRow d r -> rapid d -> (j<u)%nat ->
 0<=3*valueAt d r (u-1) j<=valueAt d r u j.
Proof.
 intros A (La & Ka & _) J. pose proof (proj1 A) as V.
 pose proof (floor_value d r (u-1) j V ltac:(lia)) as F.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as Lo.
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. nia.
Qed.
Theorem lean_general d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> leanOK d r u0.
Proof.
 intros A Rp U3 u y h P x D g U Y H.
 pose proof (proj1 A) as V. pose proof (proj1 (usable d r u V)) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (proj2 V)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (old_value d r u h A Rp ltac:(lia))) as (Positive & T & G).
 split;[exact T|].
 fold D in G,Positive. set (z:=valueAt d r (u-1) h) in *.
 assert (E:g=KR P+4-3*z-4*D-12).
 { unfold g,gapAt. change (Z.of_N (Z.to_N (KR P+4-3*z))-4*D-12=KR P+4-3*z-4*D-12).
   rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y). lia.
 - pose proof (plain_digit d r (u-1) h A ltac:(lia)) as Digit. fold z in Digit.
   pose proof (proj1 (proj2 A)) as P4. fold P in P4.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);lia).
   lia.
Qed.
Theorem paid_general d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> clearOK d r u0 ->
 paidOK d r u0 /\ midOK d r u0.
Proof.
 intros A Rp U3 Cl. pose proof (proj1 A) as V.
 pose proof (proj1 (proj2 V)) as L. pose proof (proj1 (proj2 A)) as P4.
 split.
 - intros u y h P x U J Y T.
   destruct (usable d r u V) as (B & _ & Bd). fold h in B,Bd.
   pose proof (Nat.Div0.mul_div_le u 2).
   pose proof (Cl u y U Y) as D. fold P in D. fold h in D. fold x in D. pose proof (BQ_ge y).
   apply end_form.
   + destruct (Nat.eq_dec h 0) as [E|Jp].
     { unfold feeBound in J. fold P in J.
       assert (x=valueAt d r u 0) by (unfold x;rewrite E;reflexivity). lia. }
     specialize (Bd (h-1)%nat ltac:(lia)).
     pose proof (old_value d r u (h-1) A Rp ltac:(lia)) as O.
     pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
     replace (S (h-1)) with h in E by lia. fold x in E.
     change (RegSz P) in L. fold P in Bd.
     rewrite (AP_R _ L) in Bd. pose proof (L_A P L).
     unfold tollL in *. rewrite (UK_R P L) in *. rewrite p4_eq. lia.
   + pose proof (plain_digit d r u h A ltac:(lia)) as E. fold x in E.
     fold P in P4. change (RegSz P) in L.
     pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
     assert (F:tollL P mod 4=0) by (unfold tollL;rewrite (UK_R P L);lia). lia.
 - intros u y K h P x U Y E (J & G & _).
   pose proof (Cl u y U Y) as D. fold P in D. fold h in D. fold x in D. pose proof (BQ_ge y).
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
   change (0<=UKg K-(UKg P-x)) in G.
   rewrite (UKg_gen _ (proj1 J)),UKg_C in G. fold (tollL P) in G. lia.
Qed.
Theorem lean_triple d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> clearOK d r u0 ->
 paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros A Rp U3 Cl. destruct (paid_general d r u0 A Rp U3 Cl) as [Hp Hm].
 exact (conj Hp (conj Hm (lean_general d r u0 A Rp U3))).
Qed.
End lin3f56_lean.

Module lin3e722_cap.
Import List lin3e27_merge lin3e38_sz lin3e42_fast lin3e9_unit lin3e239_charge.
Local Open Scope Z_scope.
Theorem og_full P : RegA P ->
 let A:=4^Z.of_nat P in let O:=OGc (S P) (KR P) true in
 128*(A*A)<=O<=1024*(A*A).
Proof. intro R. exact (proj2 (price_limits _ (proj1 R))). Qed.
End lin3e722_cap.

Module lin3e722_price.
Import lin3e223_place lin3e504_hist lin3e669_origin lin3e715_saved lin3e259_index lin3e546_gate lin3e548_cut lin3e504_update lin3e38_fin lin3e546_band
 lin3e717_cap lin3e505_pay lin3e557_fields lin3e668_law.
Local Opaque lin3h15_e505_pay.exitPay.
Definition earlyPrice P x := (0<=x /\ 4*x<=4^Z.of_nat P /\ x mod 4=3)%Z.
Lemma earlier k C v :
 4<=k -> lin3e548_cut.firstOver k C -> 2<=v -> v<C ->
 earlyPrice (upperP k) (exitPay k v (markerAt 2 v)).
Proof.
 intros K F L U.
 assert (J:markerAt 2 v<v) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)).
 split;[apply floor_root;lia|]. split;[|exact (lin3e725_tag.plain_digit _ _ _ _ (lin3e735_plain.plain_root false k K) J)].
 rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
 pose proof (proj1 (limit_iff k v ltac:(lia)) (proj1 F v U)) as H.
 unfold lin3h17_e546_band.fitsLast,M2K in H. unfold upperP. lia.
Qed.
End lin3e722_price.

Module lin3e722_place.
Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e38_sz lin3e227_upper lin3e229_hit lin3e271_full lin3e105_skel
 lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e722_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition priceA P g := p4 P<=Z.of_N g<=p4 (Pnx P) /\ rN g=1%nat.
(* Each gain has the same size and residue estimate, including the
   remnant of a child and the last visit before payment. *)
Lemma gain_band P x : RegA P -> 0<=x ->
 let A:=4^Z.of_nat P in let g:=(128*A+1)*x+OGc (S P) (KR P) true in
 65*A+4<=g /\ 128*(A*A)<=g /\ (x<=11*A -> g<=3072*(A*A)) /\
 ((P mod 4=0)%nat -> g mod 4=(x+2) mod 4).
Proof.
 intros R B A g. pose proof (og_full P R) as O. cbv zeta in O. fold A in O.
 pose proof (A_big P (proj1 R)) as L. fold A in L.
 assert (0<=A*x) by nia. assert (A<=A*A) by nia.
 unfold g. replace ((128*A+1)*x) with (128*(A*x)+x) by ring.
 split;[lia|]. split;[lia|]. split.
 - intro U. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) U). lia.
 - intro D. pose proof (og_digit P R D). lia.
Qed.
Lemma train_band P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 let f:=Z.of_N (train_cost P b c) in
 f=hitCost P b c /\ f mod 4=1 /\ p4 P<=f<=p4 (2*P+6).
Proof.
 intros R D (B & U & Digit) (C & V & _) f.
 pose proof (proj1 R) as L.
 destruct (gain_band P b R B) as (J & _ & H & E).
 specialize (H ltac:(lia)). specialize (E D).
 pose proof (L_A _ L). pose proof (n_A _ L). pose proof (A_big _ L).
 assert (4^Z.of_nat P<=4^Z.of_nat P*4^Z.of_nat P) by nia.
 apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D.
 unfold f,train_cost,hitCost,gz,tollL. rewrite (Z2N.id ((128*_+1)*b+_)) by lia.
 rewrite (KR_R _ L) in J,H,E|-*. rewrite (UK_R _ L).
 rewrite Z2N.id by lia. rewrite !p4_eq.
 replace (Z.of_nat (2*P+6)) with (6+(Z.of_nat P+Z.of_nat P)) by lia.
 rewrite !Z.pow_add_r by lia. change (4^6) with 4096. lia.
Qed.
Lemma good_fee P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 priceA P (train_cost P b c).
Proof.
 intros R D B C. destruct (train_band P b c R D B C) as (_ & E & L & H).
 split.
 - split;[exact L|]. eapply Z.le_trans;[exact H|].
   rewrite !p4_eq. apply Z.pow_le_mono_r;unfold Pnx;lia.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. exact E.
Qed.
End lin3e722_place.

Module lin3e724_tok.
Import List lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit
 lin3e237_value lin3e237_budget lin3e257_div lin3e271_full lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e105_skel lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma next_square P : p4 (Pnx P)=65536*((4^Z.of_nat P*4^Z.of_nat P)*(4^Z.of_nat P*4^Z.of_nat P)).
Proof.
 rewrite p4_eq. unfold Pnx.
 replace (Z.of_nat (4*P+8)) with (8+((Z.of_nat P+Z.of_nat P)+(Z.of_nat P+Z.of_nat P))) by lia.
 rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
(* The outside digits of a contact enter the residue only through
   their sum. Both lower bounds follow from the same linear term. *)
Definition tokenBand P x z :=
 let A:=4^Z.of_nat P in let Y:=p4 (Pnx P) in
 z<=32*Y /\ z mod 4=3 /\ (4*x<=A -> 4*Y<=z) /\ (60*x+15<=352*A -> p4 P<=z).
Lemma token_poly A p b c x z :
 1000000<=A -> 0<=p<=A -> p mod 4=0 -> 0<=b -> 4*b<=A ->
 0<=c<=8*A -> 0<=x<=6*A -> (b+x) mod 4=2 ->
 let w:=A*A in let t:=A*(22528*A-3840*x-960)+3840*(A*b)+450*p+794+30*b+120*c in
 15*z=1024*(w*t)+5760*(A*p)+7360*A+1920*(A*b)+270*p+527+15*(x+b+4*c) ->
 z<=32*(65536*(w*w)) /\ z mod 4=3 /\
 (4*x<=A -> 4*(65536*(w*w))<=z) /\ (60*x+15<=352*A -> A<=z).
Proof.
 intros L P M B U C X D w t E.
 assert (W:1000000*A<=w) by (clear - L w;unfold w;nia).
 assert (V:0<=4*(A*b)<=w) by (clear - L B U w;unfold w;nia).
 assert (J:0<=A*p<=w) by (clear - L P w;unfold w;nia).
 assert (H:t<=24000*w) by (clear - L B U C X P w t;unfold t,w;nia).
 assert (w<=w*w) by (clear - L W w;nia).
 assert (w*t<=24000*(w*w)) by (clear - L W H t w;nia).
 split;[lia|]. split;[lia|]. split;intro T.
 - assert (R:21000*w<=t) by (clear - L P B C T t w;unfold t,w;nia).
   assert (21000*(w*w)<=w*t) by (clear - L W R t w;nia). lia.
 - assert (R:0<=t) by (clear - L P B C T t;unfold t;nia).
   assert (0<=w*t) by (clear - L W R t w;nia). lia.
Qed.
Theorem contact_line P b c x z :
 RegA P -> (P mod 4=0)%nat ->
 let A:=4^Z.of_nat P in let G:=hitCost P b c in
 0<=b -> 4*b<=A -> 0<=c<=8*A -> 0<=x<=6*A -> (b+x) mod 4=2 ->
 let r:=128*A*x+PEc (S P) (KR P) true-(G-4) in
 let d:=(128*A+1)*x+OGc (S P) (KR P) true-3-r in
 let f:=FF (pc3 P) in
 15*(z-4)=CD P-30*f*r+5*(3*d+2*f+12*Z.of_nat (pc3 P)+55) ->
 tokenBand P x z.
Proof.
 intros R M A G B U C X D r d f H. pose proof (proj1 R) as L.
 pose proof (n_A P L). apply (f_equal Z.of_nat) in M. rewrite Nat2Z.inj_mod in M.
 unfold tokenBand. rewrite next_square,p4_eq. fold A.
 refine (token_poly A (Z.of_nat P) b c x z (A_big P L) ltac:(unfold A;lia) M B U C X D _).
 pose proof (hit_closed P b c x L) as T. unfold hitValue,hitY in T. fold A G r in T.
 assert (E:r=A*(32+128*(x-b))-23*Z.of_nat P-50-b-4*c) by lia.
 unfold CD,d,f in H. fold (pc3 P) in H. rewrite E,third_ff in H.
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) in H by (unfold pc3;clear;lia).
 pose proof (lin3e38_lvk.OG_exact P L) as O. cbv zeta in O. fold A in O,H.
 replace (15*z) with (15*(z-4)+60) by lia. rewrite H.
 rewrite <- (Z.add_cancel_l _ _ (15*OGc (S P) (KR P) true)). rewrite O at 1. ring.
Qed.
Theorem token_line P b c x :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 0<=x<=6*4^Z.of_nat P -> x mod 4=3 -> tokenBand P x (token P x (train_cost P b c)-2).
Proof.
 intros R M B C X S0. destruct (train_band _ _ _ R M B C) as [Eq _].
 destruct B as (B & U & Db). destruct C as (C & V & _).
 refine (contact_line P b c x _ R M B U ltac:(lia) X ltac:(lia) _).
 replace (token P x (train_cost P b c)-2-4) with (token P x (train_cost P b c)-6) by lia.
 rewrite (proj1 (exact_fees P x _)). unfold yield3,price3. rewrite Eq. ring.
Qed.
Definition richToken P v := 4*p4 (Pnx P)<=v<=32*p4 (Pnx P) /\ v mod 4=3.
Theorem returned_band P b c x :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 earlyPrice P x -> richToken P (token P x (train_cost P b c)-2).
Proof.
 intros R M B C (X0 & X & S0).
 destruct (token_line P b c x R M B C ltac:(lia) S0) as (U & D & L & _).
 exact (conj (conj (L X) U) D).
Qed.
End lin3e724_tok.

Module lin3e724_save.
Import List lin3e0_fastphi lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge lin3e35_kap lin3e35_hcr lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper
 lin3e34_tr lin3e51_wakef lin3e288_reserve lin3e297_threshold lin3e516_price lin3e722_price lin3e723_intro lin3e105_skel lin3e123_chk lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
(* The two word charges differ by 8·4^p. Both reads therefore leave
   the same last digit. *)
Lemma word_charges P :
 let p:=(2*P+3)%nat in let A:=4^Z.of_nat P in
 p4 p=64*(A*A) /\ Z.of_N (bneed p)=Z.of_N (frozenCost P)+8*p4 p /\
 Z.of_N (bneed p)<=1024*(A*A) /\
 ((P mod 4=0)%nat -> Z.of_N (frozenCost P) mod 4=0).
Proof.
 intros p A. unfold frozenCost. fold p.
 rewrite bneed_Z,bneedV_Z,!LpF_eq by (unfold p;lia).
 pose proof (pow4_L p) as E. pose proof (pow4_L (p-1)) as F.
 replace (S (p-1)) with p in F by (unfold p;lia).
 rewrite <-p4_eq,p4S' in E. rewrite <-p4_eq in F.
 assert (Y:p4 p=64*(A*A)).
 { rewrite p4_eq. replace (Z.of_nat p) with (3+(Z.of_nat P+Z.of_nat P)) by (unfold p;lia).
   rewrite !Z.pow_add_r by lia. reflexivity. }
 split;[exact Y|]. split;[lia|]. split;[lia|].
 intro D. apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D. unfold p. lia.
Qed.
(* The next row can freeze either kind of word. Only its cost and
   its residue modulo four enter the calculation. *)
Lemma save_costed P a b z cost :
 RegA P -> (P mod 4=0)%nat -> 0<=a -> a<=8*4^Z.of_nat P ->
 0<=b<=11*4^Z.of_nat P ->
 (5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P))%Z /\ z mod 4=3 ->
 0<=Z.of_N cost<=1024*(4^Z.of_nat P*4^Z.of_nat P) /\ Z.of_N cost mod 4=0 ->
 let g:=save P (Z.to_N z) a b in
 p4 (Pnx P)<=Z.of_N g-Z.of_N cost<=64*p4 (Pnx P) /\ rN (g-cost)%N=3%nat.
Proof.
 intros R D A X (B & H) (Z0 & V) (Cost & Digit) g.
 pose proof (proj1 R) as L. pose proof (A_big _ L) as Ab.
 pose proof (lin3e227_room.merge_cap P b R H) as M.
 unfold B0of in M. fold (tollL P) in M.
 pose proof (merge_floor P b R B) as F. rewrite p4_eq,Nat2Z.inj_add,Z.pow_add_r in F by lia.
 destruct (costs_positive P L) as (K & T). rewrite p4_eq in M.
 assert (Y:16384*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite next_square. clear - Ab;nia. }
 assert (W:1000000*4^Z.of_nat P<=4^Z.of_nat P*4^Z.of_nat P) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Q:rich P (Z.to_N z)) by (unfold rich;rewrite p4_eq,Z2N.id by lia;lia).
 pose proof (save_exact P _ a b R Q A H) as S. fold g in S. rewrite Z2N.id in S by lia.
 split;[lia|]. apply Nat2Z.inj. unfold rN.
 rewrite N_nat_Z,N2Z.inj_mod,N2Z.inj_sub by lia. change (Z.of_N 4) with 4.
 apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D.
 unfold tollL,MRof in S. rewrite (KR_R P L) in S at 1.
 rewrite (UK_R _ L),(psiE0_R P L (proj1 (proj2 R))),(cOv_R P L (proj1 (proj2 R))) in S.
 pose proof (pe_digit P) as E. clear - E D S V Digit;lia.
Qed.
Theorem save_wide P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> 0<=b<=11*4^Z.of_nat P ->
 richToken P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D (A & X & _) B (U & V).
 destruct (word_charges P) as (S & H & E & F).
 refine (save_costed P a b z (frozenCost P) R D A ltac:(lia) B ltac:(split;lia) _).
 split;[lia|exact (F D)].
Qed.
Theorem saved_price P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> earlyPrice P b ->
 richToken P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D A (B & H & _) T. exact (save_wide P a b z R D A ltac:(lia) T).
Qed.
End lin3e724_save.

Module lin3e734_prices.
Import lin3e42_fast lin3e723_intro lin3e722_place lin3e41_tow lin3e565_pass lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok
 lin3e724_save lin3e725_tag.
Local Opaque rowPrice.
Definition paidWindow d r h :=
 forall i, h<i<h+7 -> earlyPrice (dP d) (rowPrice d r i).
Lemma from_previous d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 -> paidWindow d r h ->
 priceA P (feeAt d r (h+4)) /\
 priceB P (savedAt d r (h+4) (keptAt d r h)) /\
 residueB P (savedAt d r (h+4) (keptAt d r h))=3.
Proof.
 intros P R D Pay. split.
 - exact (good_fee P _ _ R D (Pay (S (h+4)) ltac:(lia)) (Pay (S (S (h+4))) ltac:(lia))).
 - pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
      (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as B.
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2).
   rewrite <-Z2N.inj_sub by lia.
   exact (saved_price P _ _ _ R D (Pay (h+4) ltac:(lia)) (Pay (S (h+4)) ltac:(lia)) B).
Qed.
Lemma paid_window d r h :
 plainRow d r -> (4*dM d<=4^Z.of_nat (dP d))%Z ->
 (forall i,h<i<h+7 -> rowFund d r i) -> paidWindow d r h.
Proof.
 intros A M F i I.
 destruct (price_bounds _ _ _ (F i I)) as [L U].
 split;[exact L|]. split;[lia|].
 exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
End lin3e734_prices.

Module lin3e735_train.
Import lin3r_rules lin3e9_unit lin3e41_tow lin3e570_row lin3e570_block lin3e725_tag lin3e573_order.
Local Opaque rowFund.
Lemma original_prices d r x :
 plainRow d r -> 0<x -> (dM d<=AP (dP d))%Z ->
 rowFund d r (x-1) -> pricesFit d r x (x/2).
Proof.
 intros D X M F. pose proof (proj2 (price_bounds _ _ _ F)) as T.
 pose proof (proj1 D) as [Lv [_ [Pos _]]]. set (v:=x-1) in *.
 change (valueAt d r v (v/2)<=dM d)%Z in T.
 pose proof (Nat.div_mod x 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
 pose proof (Nat.div_mod v 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound v 2 ltac:(lia)).
 replace x with (S v) at 1 by (unfold v;lia).
 apply tags_before;[exact D|lia|].
 intros i I. exact (Z.le_trans _ _ _ (mark_order d r v i v (v/2) Lv Pos ltac:(lia)
    ltac:(lia) (le_n _) ltac:(lia)) (Z.le_trans _ _ _ T M)).
Qed.
End lin3e735_train.

Module lin3e669_entry.
Import List lin3e525_bridge lin3e91_chain lin3e636_ports.
Local Opaque freeAt.
Definition onRoot n : visitState := fun R u z c=>freeAt n R u z c.
End lin3e669_entry.

Module lin3e720_land.
Import lin3e668_law lin3e549_bounds lin3e512_turn lin3x03_quiet.
Definition tailPhase C := C-S (callDate (finalCall C)).
Definition slotsO o k C :=
 let D:=2*S (finalCall C)+2 in
 @quietRow o k (2*(D+2)) (startRow (D+2) (@lin3h17_e512_turn.refund o k D)) (tailPhase C).
Definition slots := slotsO false.
Lemma slots_at o n m t C : t<=3 -> C=4*m+12+t -> @cutRow o n m t=slotsO o (lin3e221_loop.level n) C.
Proof.
 intros T E. assert (Fc:finalCall C=m) by (unfold finalCall;symmetry;apply (Nat.div_unique _ 4 _ t);lia).
 assert (Tp:tailPhase C=t) by (unfold tailPhase;rewrite Fc;unfold callDate;lia).
 unfold slotsO. rewrite Fc,Tp. replace (2*S m+2) with (2*m+4) by lia. reflexivity.
Qed.
Lemma tail_phase C :
 12<=C -> tailPhase C=C mod 4.
Proof.
 intro L. unfold tailPhase,callDate,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia.
Qed.
End lin3e720_land.

Module lin3e786_clock.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3e636_ports lin3e221_loop lin3e437_six lin3e548_cut
 lin3e668_law lin3e720_land lin3e223_place lin3e540_touch lin3e669_entry lin3e636_base lin3e674_root
 lin3e549_bounds lin3i36_visit lin3e505_step lin3e505_clock lin3h52_root lin3x03_quiet lin3h18_cycle.
Local Opaque finalCall lin3h22_values.amountAt.
Import lin3h05_origin.
Definition landed o n C v B c :=
 let k:=level n in ordinary C v /\ @lin3h15_e505_step.fundsAt o k C v /\
 freeAtO o n B C (@lin3h15_e505_step.line o k C v []) c.
Definition arrivedO o n C := landed o n C (slotsO o (level n) C).
Definition arrived := arrivedO false.
Definition finishAt o n m C :=
 let k:=level n in let D:=2*S m+2 in
 landed o n C (@quietRow o k (2*(D+2))
    (lin3h16_e512_turn.startRow (D+2) (@lin3h17_e512_turn.refund o k D)) (C-S (callDate m))).
(* The last call advances to the selected root date. Earlier
   calls retain the same caller and the same clock. *)
Definition endClock o n m C : visitState :=
 fun R j t c => if j<=?m then callState o n R j t c
 else finishAt o n m C (runsZ (Pnx (upperP (level n))) t R) c.
(* From a call to any date up to and including the next call.
   The paid visit makes progress even when no quiet turn follows. *)
Definition second_amount o k := rowIn (secondD k) (@lin3h22_values.amountAt o k 0).
Section Return.
Variables (o:bool) (n C:nat).
Local Notation k := (level n).
Local Notation f := (second_amount o k).
Local Notation g := (@lin3h15_e504_hist.due o k).
Local Notation root := (freeAtO o n).
Hypothesis K : 4<=k.
Hypothesis Lim : forall Q,Q<C -> @lin3h17_e546_gate.rootLimit o k Q.
Hypothesis Walk : walkingVisits (upperP k) g C root.
Lemma walk_to j b R t c w T :
 let D:=2*S j+2 in let q:=b-S (callDate j) in
 let v:=@quietRow o k (2*(D+2)) (lin3h16_e512_turn.startRow (D+2) (@lin3h17_e512_turn.refund o k D)) q in
 callDate j<b<=callDate (S j) -> b<=C ->
 callState o n R j t c -> lin3e672_lean.walks (Pnx (upperP k)) (f j) t R w T ->
 exists dst,c -[tm]->+ dst /\ ordinary b v /\ @lin3h15_e505_step.fundsAt o k b v /\
   root T b (@lin3h15_e505_step.line o k b v w) dst.
Proof.
 intros D q v Window Bound Start Child.
 pose proof (Lim (callDate j) ltac:(lia)) as Paid.
 unfold second_amount,secondD in Child. rewrite (lin3h52_chain.call_price o k j K Paid) in Child.
 assert (Day:callDate j=2*D+3) by (unfold callDate,D;lia).
 rewrite Day in Paid. pose proof (walk_root o k D t R T w K (even_date j) Paid Child) as A.
 rewrite <-Day in A.
 destruct (Walk R (callDate j) _ c _ T ltac:(lia) Start A) as (mid & Move & Next).
 replace (S (callDate j)) with (2*(D+2)) in Next by lia.
 assert (Q:2*(D+2)+q=b) by (unfold q;lia).
 destruct (@quiet_bill o k D w q K (even_date j) ltac:(unfold callDate in *;lia)
    (fun i I=>Lim i ltac:(lia))) as (Bill & P & Left).
 destruct (run_plan (flat_of_walking _ _ _ _ C (le_n _) Walk T)
   (lin3e540_start.bills_plan o _ _ _ _ _ _ Bill false 0) Next ltac:(lia) (le_n _))
   as (dst & Quiet & Out).
 rewrite Q in P,Left,Out. exists dst.
 exact (conj (progress_evstep_trans _ _ _ _ Move Quiet) (conj P (conj Left Out))).
Qed.

Lemma before_call m : callDate m<=C ->
 visitsV (Pnx (upperP k)) f m (callState o n).
Proof.
 intro Bound. split;[exact (clock_flexible o n)|].
 intros R j t c w T J Start Child.
 destruct (walk_to j (callDate (S j)) R t c w T ltac:(unfold callDate;lia)
    ltac:(unfold callDate in *;lia) Start Child) as (dst & Run & _ & _ & Out).
 exists dst. split;[exact Run|].
 replace (callDate (S j)-S (callDate j)) with 3 in Out by (unfold callDate;lia).
 rewrite quiet_three in Out. unfold callState,atCall,rowD.
 replace (2*S (S j)+2) with (2*S j+2+2) by lia. rewrite Nat.add_sub.
 replace (2*(2*S j+2+2)+3) with (callDate (S j)) by (unfold callDate;lia). exact Out.
Qed.
Lemma end_visits m : callDate m<C<=callDate (S m) ->
 visitsV (Pnx (upperP k)) f (S m) (endClock o n m C).
Proof.
 intro Window. split.
 { intros R j t c T w. unfold endClock. destruct (j<=?m).
   - exact (clock_flexible o n R j t c T w).
   - intros A Eq. rewrite <-Eq. exact A. }
 intros R j t c w T J Start Child. unfold endClock in Start |- *.
 rewrite (proj2 (Nat.leb_le j m) ltac:(lia)) in Start.
 destruct (Nat.leb_spec0 (S j) m) as [I|I].
 - exact (proj2 (before_call m ltac:(lia)) R j t c w T I Start Child).
 - assert (j=m) by lia. subst j.
   destruct (walk_to m C R t c w T Window (le_n _) Start Child)
     as (dst & Run & P & Left & Out).
   exists dst. split;[exact Run|]. split;[exact P|]. split;[exact Left|].
   exact (free_flexible o n T C _ dst _ _ Out eq_refl).
Qed.
End Return.
End lin3e786_clock.

Module lin3e676_root.
Import lin3e221_loop lin3h05_origin lin3e673_free lin3e674_clock lin3e223_place lin3h52_chain.
Theorem root_walk o n m :
 5<=level n -> (forall j,j<m -> @lin3h17_e546_gate.rootLimit o (level n) j) ->
 walkingVisits (upperP (level n)) (atDateO o (level n)) m (freeAtO o n).
Proof.
 intros K Lim R j t c w T B.
 exact (free_walkO o n R j t c T w (paid_room o n j j K (Nat.le_succ_diag_r _) (Lim j B))).
Qed.
End lin3e676_root.

Module lin3e699_close.
Import lin3h05_origin lin3e673_free lin3e221_loop lin3r_rules lin3e223_place lin3e525_bridge lin3e672_lean lin3e540_touch lin3e502_date
 lin3e41_tow lin3e257_measured lin3e504_hist lin3e669_origin lin3e676_root lin3e570_row lin3e669_entry lin3e91_chain lin3e525_plan
 lin3e674_clock lin3e699_guard lin3e699_bound lin3e700_space lin3e671_law.
Local Opaque upperP lastTurn.
(* A successful turn supplies the ordinary budget of the free row. *)
Theorem walk_exact n R Q z c T post :
 let k:=level n in first_date k<=Q -> turnsOK k Q=true ->
 freeAt n R Q z c -> walks (upperP k) (atDate k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAt n T (S Q) post dst.
Proof.
 intros k L Pay. apply (walk_budgetO false n R Q z c T post L).
 pose proof (charge_late k _ Pay) as B.
 destruct (turn_space n Q L ltac:(fold k;lia)) as (_ & C & F).
 split;[change (pairsO false (S Q)) with (18+4*S Q);lia|]. split;[exact F|].
 rewrite index_regular,count_regular.
 replace (20+8*Q+8*2) with (20+8*(Q+2)) by lia.
 replace (3+2*Q+2*2) with (3+2*(Q+2)) by lia.
 exact (proj2 (gates_exact k Q ltac:(unfold k,level;lia) ltac:(lia)) Pay).
Qed.
Lemma root_walker n :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> walkingVisits (dP d) (rowIn d r) (lastTurn k) (onRoot n).
Proof.
 intros k d r K R j t c w T B H Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 destruct (le_dec (first_date k) j) as [M|M].
 - exact (walk_exact n R j t c T w M (proj2 (turn_cut k) j B) H Act).
 - pose proof (root_date k ltac:(lia)) as F. pose proof (bottom_age k _ ltac:(lia) F).
   exact (root_walk false n _ ltac:(lia) (proj1 F) R j t c w T ltac:(lia) H Act).
Qed.
End lin3e699_close.

Module lin3h97_link.
Import lin3b2_rle lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e714_reserve lin3e715_saved lin3e39_sz lin3e77_real lin3e17_ret lin3e257_budget
 lin3e722_place lin3e723_intro lin3f27_link lin3e93_sweep.
Local Opaque p4.
Definition sH fr := match fr with F1=>0 | _=>1 end.
Lemma frozen_view P g T :
 den (runsB P (Some g) T) 0inf=lin3e734_hold.Bword P g (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den. cbn [den].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia. reflexivity.
Qed.
Definition pairOK P y g := priceA P y /\ priceB P g /\ ChSz P /\ residueB P g=3.
End lin3h97_link.

Module lin3h97_row.
Import lin3e41_tow lin3e695_drop.
Definition rowOK (d:ldat) (r:Z) (u0:nat) :=
 128<=dP d /\ linedUp d /\ lin3f27_link.paidOK d r u0 /\ lin3f27_link.midOK d r u0 /\ lin3f27_link.leanOK d r u0.
End lin3h97_row.

Module lin3i42_link.
Import lin3e20_zone lin3e525_tick lin3e714_reserve lin3e39_sz lin3e257_budget lin3e105_skel lin3f10_guard lin3e722_place lin3e723_intro lin3e707_cost
 lin3f27_link lin3h97_link lin3e93_sweep lin3e714_train lin3e715_saved.
Local Opaque p4.
Definition gfront := (front*nat)%type.
Definition stateG mg P (f:gfront) q s := margin mg (p4 P) (fK (fst f)) (sH (fst f)) q (snd f) s.
Definition gapsG (f:gfront) (c:nat) : gfront :=
 match c with
 | 0=>f
 | S c'=>match fst f with
         | FV=>if Nat.eqb (snd f) 3 then (FE,3) else match c' with 0=>(F1,5) | S _=>(F1,3) end
         | fr=>(fr,3)
         end
 end.
Definition gapsOKG (f:gfront) (c:nat) :=
 match c,fst f with S _,FV=>snd f=3 \/ snd f=1 | _,_=>True end.
Definition gapAdjG (f:gfront) (c:nat) := match c,fst f with S _,FV=>1 | _,_=>0 end.
Lemma gaps_G mg P f gs q s :
 rOK mg -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 gapsOKG f (length gs) -> stateG mg P f q s ->
 exists e,vtrain s gs=Some e /\ stateG mg P (gapsG f (length gs)) (q+length gs-gapAdjG f (length gs)) e.
Proof.
 intros R0 L T Q Lim Ok H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct f as [fr b]. unfold stateG in *. cbn [fst snd] in *.
 destruct gs as [|g gs].
 - exists s. cbn [length gapsG gapAdjG]. replace (q+0-0) with q by lia. split;[reflexivity|exact H].
 - pose proof (gaps_from mg P 1 fr b (g::gs) q s R1 L T Q Lim) as Read.
   destruct fr.
   + exact (Read ltac:(discriminate) H).
   + exact (Read ltac:(discriminate) H).
   + cbn [gapsOKG fst snd length] in Ok. destruct Ok as [->| ->].
     * exact (Read (fun _=>eq_refl) H).
     * (* With residue one, the first gap opens a K1 word at residue five. *)
       inversion T as [|? ? [[Ga Gb] Gr] T1];subst. cbn [length] in *.
       pose proof (big_price P L) as Y. pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as D.
       destruct (unwrap_r mg (p4 P) 1 q s g R0 Y Q H ltac:(lia) Gb) as (a & E & M).
       change (flipH 1) with 0 in M. change (if Nat.eqb 1 1 then q else q-1) with q in M.
       rewrite Gr in M. change (4+3 mod 2) with 5 in M.
       destruct gs as [|g2 gs];cbn [gapsG gapAdjG fst snd length Nat.eqb].
       -- exists a. cbn [vtrain length]. rewrite E. split;[reflexivity|].
          replace (q+1-1) with q by lia. exact M.
       -- destruct (gaps_from mg P 1 F1 5 (g2::gs) q a R1 L T1 Q ltac:(cbn [length] in *;lia)
            ltac:(discriminate) M) as (e & V & W).
          exists e. cbn [vtrain] in V |- *. rewrite E,V. split;[reflexivity|].
          cbn [gapAdj length] in W.
          replace (q+S (S (length gs))-1) with (q+S (length gs)-0) by lia. exact W.
Qed.
Definition feeRange P (y:N) := (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z.
Definition botOKG P (f:gfront) (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,None => taggedGap (Pnx P) G /\ gapsOKG f 1
 | Some y,None => snd f=3 /\ fst f<>FV /\ G=sixGap P /\ feeRange P y
 | None,Some g => f=(FE,3) /\ P mod 4=0 /\ priceA P G /\ priceB P g /\ ChSz P /\ residueB P g=3
 | Some y,Some g => f=(FE,3) /\ G=sixGap P /\ pairOK P y g
 end.
Definition botG (f:gfront) (v:lin3e257_budget.fields) : gfront :=
 let '(_,_,a,b):=v in
 match a,b with
 | None,None => gapsG f 1
 | Some y,None => (match fst f with F1=>FE | _=>FV end,rN y)
 | _,_ => (F1,3)
 end.
End lin3i42_link.

Module lin3e767_stock.
Import lin3e9_unit lin3e41_tow lin3e530_ledger lin3e567_order lin3e570_row lin3e573_order lin3e594_pass lin3e664_prefix lin3e665_align.
Local Opaque AP.
Lemma all_steps d r u :
 viable d r -> durable d r u -> (rowPrice d r u<=AP (dP d))%Z ->
 paidSteps d r u (S (u/2)).
Proof.
 intros (D & Sz & Cap & Lo) Long B i H.
 assert (U:u/2<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (mark_order d r 0 0 u i D Cap (le_n _) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
 pose proof (mark_order d r u i u (u/2) D Cap ltac:(lia) U (le_n _) ltac:(lia)) as C.
 change (valueAt d r u i<=rowPrice d r u)%Z in C.
 assert (Q:valueAt d r 0 0=r).
 { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
 rewrite Q in A. pose proof (proj1 (proj2 (proj2 (proj2 D)))).
 split;[lia|apply Long;lia].
Qed.
End lin3e767_stock.

Module lin3e767_cross.
Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_asc lin3e35_kap lin3e38_sz lin3e40_cross lin3e41_tow lin3e525_tick lin3e570_row lin3e573_order
 lin3e594_prefix lin3e664_solid lin3e664_prefix lin3e665_align lin3e767_stock lin3e732_parent.
Local Opaque KR AP rowIn.
Definition labels d r u s n :=
 Z.of_N (6+3*s+n)::List.map (fun i=>KR (dP d)+6-3*valueAt d r u i)%Z (seq 0 (u/2)).
Definition contactData P x G a b :=
 (a<=2*LpN (S P))%N /\ (6<=G)%N /\
 (Z.of_N (bOf (S P) a)+(6*Z.of_N (LpN P)-4-Z.of_N G)=KR P-4*x)%Z /\
 (3*Z.of_N a+Z.of_N b=KR P-3*x)%Z.
Lemma ample P : RegSz P -> (4096<=sixGap P)%N.
Proof.
 intros [H _]. unfold sixGap. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_lin P). lia.
Qed.
Theorem to_slot d r u z s n Y :
 let P:=dP d in let h:=u/2 in let G:=(sixGap P-ue (dcl d))%N in
 viable d r -> durable d r u -> (rowPrice d r u<=AP P)%Z ->
 present d r u z -> (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u)%Z ->
 exists Bs a b,Crosses P s n Y (passGaps d r u h++[sixGap P]) Bs a b G /\
 List.map Z.of_N (rev Bs)=labels d r u s n /\ contactData P (rowPrice d r u) G a b.
Proof.
 intros P h G V Long Price Pres S0 E.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz. fold P in Sz.
 assert (H:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (proj1 (clock_keep d r u z [] Pres)) as Old.
 pose proof (ample P Sz) as Min.
 pose proof (proj1 (lin3e670_gap.cross_extra d r u h _ D Old H (all_steps _ _ _ V Long Price) Min)) as Cross.
 rewrite <-E in Cross.
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (K:1<=P) by (pose proof (proj1 Sz);lia).
 destruct (crossU_last _ P _ _ s n Y Ok Step ltac:(lia) K S0 Cross)
   as (Bs & a & b & HX & Ha & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite E in ERe,EU,EBl.
 destruct (solid_record _ _ _ _ D Old H) as [L T]. fold P h in L,T.
 rewrite L in ERe,EU. rewrite T,map_map,<- (KR_KU P K) in EBl.
 exists Bs,a,b. split;[exact HX|]. split;[exact EBl|].
 split;[exact Ha|]. split;[unfold G;lia|]. split;[|exact EU].
 change (Z.of_N G-Z.of_N (bOf (S P) a)=gz (sixGap P)+4*rowPrice d r u-KR P)%Z in ERe.
 unfold gz,sixGap in ERe. rewrite lin3e0_fastphi.LpF_eq in ERe. lia.
Qed.
End lin3e767_cross.

Module lin3e766_view.
Import lin3e565_seed lin3e565_tail lin3e570_quiet lin3e729_caller.
Lemma odd_base d r u : 9<=u -> u mod 2=1 ->
 exists j G b,returnFields d r u=(j,G,None,b).
Proof.
 intros U O. pose proof (third_tail u U) as L. pose proof (Nat.div_mod u 2 ltac:(lia)).
 unfold returnFields. cbv zeta.
 assert (E:u-thirdDate (thirdLength u)=0 \/ u-thirdDate (thirdLength u)=2)
   by (unfold thirdDate in *;lia).
 destruct E as [->| ->];do 3 eexists;reflexivity.
Qed.
End lin3e766_view.

Module lin3h101_row.
Definition tokenGap (P:nat) (G:N) : Prop := exists z:Z, lin3e724_tok.richToken P z /\ G=Z.to_N z.
End lin3h101_row.

Module lin3i20_kinds.
Import lin3e20_zone lin3e105_skel lin3e714_train lin3e715_saved lin3e724_tok.
Lemma rich_tagged P v : richToken P v -> lin3e715_saved.taggedGap (Pnx P) (Z.to_N v).
Proof.
 intros ((A & B) & M).
 assert (V:(0<=v)%Z) by lia.
 split.
 - unfold lin3e714_train.ranged. rewrite Z2N.id by exact V. lia.
 - assert (E:(Z.to_N v mod 4=3)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. rewrite Z2N.id by exact V. exact M. }
   unfold lin3e105_skel.rN. rewrite E. reflexivity.
Qed.
End lin3i20_kinds.

Module lin3w01_ties.
Import List lin3e565_tail.
Lemma len_of x m r : r<4 -> x=9+4*m+r -> thirdLength x=m.
Proof. intros R ->. unfold thirdLength. symmetry. apply (Nat.div_unique _ 4 m r);lia. Qed.
End lin3w01_ties.

Module lin3v06_grow.
(* After m visits, at most m/2 markers have been saved. *)
Import lin3e41_tow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Transparent lin3f27_link.rowGrow lin3e716_iter.savedCount lin3e659_bound.wideMarker.
Lemma wide_le d r u : lin3e659_bound.wideMarker d r u<=u/2.
Proof. unfold lin3e659_bound.wideMarker. exact (proj1 (lin3e653_find.boundary_spec _ (u/2))). Qed.
Lemma row_cap d r u m : u<=m -> rowGrow d r u m<=m/2+(m-u)*(dP d+3)+u/2+3*dP d+10.
Proof.
 intro H. unfold lin3f27_link.rowGrow.
 assert (S:lin3e716_iter.savedCount d r u (u/2) (m-u)<=m/2).
 { unfold lin3e716_iter.savedCount. destruct (m-u) as [|a] eqn:E.
   - apply Nat.Div0.div_le_mono. exact H.
   - refine (Nat.le_trans _ _ _ (wide_le d r (u+a)) _). apply Nat.Div0.div_le_mono. lia. }
 revert S. generalize (lin3e716_iter.savedCount d r u (u/2) (m-u)),((m-u)*(dP d+3)),(m/2),(u/2). intros. lia.
Qed.
Lemma pow_lin z : 1024*(z+1)<=4^(5+z).
Proof.
 induction z as [|z IH];[apply Nat.eq_le_incl;reflexivity|].
 replace (5+S z) with (S (5+z)) by lia. rewrite Nat.pow_succ_r'. lia.
Qed.

(* A child's visit costs Pnx P + 4, exactly four passes of width
   P + 3. Of m passes, at most v-u go to the return and 4a go to
   the child. Three of the seven remaining passes are still available after reading. *)
Lemma charged d r u v m a : u<=v<=S m -> 4*a+8<=u ->
 rowGrow d r u v+3*(dP d+3)+a*(lin3e20_zone.Pnx (dP d)+4)<=m*(dP d+4).
Proof.
 intros [U V] A. pose proof (row_cap d r u v U) as R.
 pose proof (Nat.Div0.mul_div_le u 2). pose proof (Nat.Div0.mul_div_le v 2).
 assert (Passes:v-u+4*a+7<=m) by lia.
 pose proof (Nat.mul_le_mono_r _ _ (dP d+3) Passes) as B.
 unfold lin3e20_zone.Pnx. nia.
Qed.
End lin3v06_grow.

Module lin3i44_tape.
Import lin3b2_rle lin3i42_link lin3i03_meter.
Definition atGM (M:Z) n mg P (f:gfront) q (R:list run) (c:Q*tape) : Prop :=
 metAt M n (stateG mg P f q) (den R) c.
End lin3i44_tape.
