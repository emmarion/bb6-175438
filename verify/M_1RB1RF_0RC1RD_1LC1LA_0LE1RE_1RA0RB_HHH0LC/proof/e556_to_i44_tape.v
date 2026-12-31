(* 23 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e270_land_to_land b2_to_s3_walk d0_to_e18_cycle e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int
 e134_to_i06_rear e17_to_e54_endl e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact
 e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge
 e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e445_to_i49_final e478_to_e478_gen e494_to_h10_route e558_to_e583_call e77_to_e98_inst
 e84_to_e734_frozen e9_to_e16_pi e126_to_e402_gate e131_to_f79_base.
From L3 Require lin3b1_jump lin3e105_skel lin3e123_chk lin3e16_child lin3e17_ret lin3e221_loop lin3e323_base lin3e35_kap lin3e707_cost lin3e93_sweep
 lin3e9_inv lin3r_rules.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e729_caller.
Import lin3r_rules lin3e41_tow lin3e257_budget lin3e551_read lin3e565_seed lin3e565_tail lin3e566_stream lin3e570_row lin3e636_ports
 lin3e570_quiet.
Local Opaque rowIn rowFund present thirdLength.
Definition returnFields d r m :=
 let j:=thirdLength m in let h:=thirdDate j in
 advanceFields d r h (m-h) (rowGap d r j,None,None).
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
 destruct (quiet_exact d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
   as (w & Run & End & G & E).
 destruct (run_climb Flat Run H ltac:(lia)) as (mid & Move & Next).
 replace (j+(m-j)) with m in End,Next by lia.
 exists mid,w. exact (conj Move (conj Next (conj End (conj E G)))).
Qed.
End lin3e729_caller.

Module lin3e666_tail.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e223_place lin3e570_lift lin3h05_origin lin3e636_ports lin3e636_base.
Local Opaque upperP.
Definition flexible P (A:visitState) :=
 forall R j z c T w, A R j z c -> runsZ P z R=runsZ P w T -> A T j w c.
Lemma free_flexible o m : flexible (upperP (S m+2)) (freeAtO o m).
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
End lin3e666_tail.

Module lin3e674_clock.
Import lin3r_rules lin3e636_ports lin3e672_lean.
Definition walkingVisits P (g:nat->Z) m (A:visitState) :=
 forall R j t c v Tail,S j<=m -> A R j t c -> walks P (g j) t R v Tail ->
 exists dst,c -[tm]->+ dst /\ A Tail (S j) v dst.
End lin3e674_clock.

Module lin3e716_iter.
Import lin3r_rules lin3e318_three lin3e659_bound lin3e663_drift lin3e664_prefix lin3e674_clock lin3e675_zero lin3e695_turn lin3e716_rear
 lin3e665_align.
Local Opaque wideMarker.
Definition digitOK d r u :=
 (lin3e573_order.valueAt d r u (wideMarker d r u) mod lin3e9_inv.mZ (lin3e41_tow.dh d)=lin3e41_tow.dc d)%Z.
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
 intros j J. exact (Long (u+t) j ltac:(lia) ltac:(lia) (proj2 (usable d r (u+t) V) _ J)).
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

Module lin3e729_row.
Import lin3e41_tow lin3e318_three lin3e664_prefix lin3e695_turn lin3e665_align.
(* Readiness depends on the rate of growth, without the index of
   the row. A factor of 50 pays the toll after a crossing and gives
   the two saved markers before a bounded final price. *)
Definition readyRow d r u :=
 (50<=dlam d)%Z /\ rapid d /\ lin3e316_wide.wide d /\ markedFrom d r u.
Lemma lands d r u : readyRow d r u -> durable d r u.
Proof. intros (_ & _ & A & M). exact (durable_marked d r u A M). Qed.
Lemma price_nonneg d r u : viable d r -> (0<=lin3e570_row.rowPrice d r u)%Z.
Proof.
 intro V. pose proof (Nat.Div0.mul_div_le u 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj1 V)))) (floor_at d r u (u/2) V ltac:(lia))).
Qed.
End lin3e729_row.

Module lin3e732_parent.
Import List lin3e594_prefix lin3e41_tow lin3e570_row lin3e551_read lin3e34_tr lin3e20_zone lin3e729_slots lin3e323_base.
Lemma clock_keep d r u z R :
 present d r u z ->
 runsZ (dP d) z R=trailRuns (passGaps d r u (u/2))
   (slotRuns (dP d) (visible z) (runsZ (Pnx (dP d)) (tl z) R)).
Proof.
 intro P. destruct (proj1 P) as (_ & G & a & b & t & Eq & F).
 subst z. rewrite visible_row.
 cbn [slotRuns runsZ lvOf tl]. rewrite split_trail. reflexivity.
Qed.
End lin3e732_parent.

Module lin3e766_growth.
Import lin3e41_tow lin3e318_three lin3e573_order lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_head lin3e695_turn lin3e665_align
 lin3e227_upper lin3e716_iter.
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
Import List lin3e714_train lin3e715_saved lin3e699_guard.
Lemma tagged_ranged P gs : Forall (taggedGap P) gs -> Forall (ranged P) gs.
Proof. apply Forall_impl. exact (fun g H=>proj1 H). Qed.
Local Opaque lastTurnO.
End lin3f16_older.

Module lin3f27_link.
Import lin3e126_read lin3f79_train lin3e41_tow lin3e111_marg lin3e227_upper lin3e573_order lin3e659_bound lin3e714_reserve lin3e714_train
 lin3e714_step lin3e123_tg lin3e93_sweep.
Local Opaque valueAt wideMarker p4 BQ.
(* Between two words the register stands on one of three fronts. F1 and FE
   lie before the end of a word, FE and FV behind it. *)
Inductive front := FE | F1 | FV.
Definition fK fr := match fr with FE=>KE | F1=>K1 | FV=>KV end.
(* The same saved gaps are crossed at either head digit. *)
Definition headDigit fr x := match fr with F1=>1-x | _=>x end.
(* The width w is counted so that the head digit x takes no part: a marker
   adds one cell to w, the end of a word adds two. The size is lag fr x+w. *)
Definition lag fr x := match fr with F1=>0 | FE=>1-x | FV=>2-x end.
Lemma lag_le fr x : lag fr x<=2.
Proof. destruct fr;cbn [lag];lia. Qed.
Definition frontAt x r Y fr w c s := margin r Y (fK fr) (headDigit fr x) (lag fr x+w) c s.
(* Where a register stands between two objects. Only FV asks something of the last digit. *)
Definition standsOn x r Y fr w s := exists b,(fr=FV -> b=3) /\ frontAt x r Y fr w b s.
Definition standsAt x P := standsOn x (Z.of_nat P) (p4 P).
(* The first saved marker brings FV to FE. FV stands one cell further on,
   and so every marker takes one cell on each front. *)
Definition settled fr := match fr with F1=>F1 | _=>FE end.
Lemma settled_twice fr : settled (settled fr)=settled fr. Proof. destruct fr;reflexivity. Qed.
(* Markers alone, from any front, one cell each. The first one brings FV to FE, or to F1 from the last digit 1, and that marker leaves
   4 + (g mod 2) instead of g mod 4. No other last digit is asked. The floor V under the gaps covers the cost of the last size. *)
Definition markFront fr b := match fr,b with FV,1=>F1 | FV,_=>FE | _,_=>fr end.
Definition markRes fr b gs := match fr,b,gs with FV,1,[g]=>4+lin3e105_skel.rN g mod 2 | _,_,_=>endRes b gs end.
Theorem marks_read fr r x X V w b gs s : x<=1 -> (1<=r)%Z -> (256<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 (BQ (lag (settled fr) x+w+length gs)<=V)%Z -> (fr=FV -> 1<=b<=3 /\ gs<>[]) -> frontAt x r X fr w b s ->
 exists d,Train s gs d /\ frontAt x r X (markFront fr b) (w+length gs) (markRes fr b gs) d.
Proof.
 intros A R Y F C B H. unfold frontAt in *. destruct fr;cbn [settled markFront markRes fK headDigit lag] in *.
 - rewrite Nat.add_assoc. exact (floor_train r X KE x V gs R Y ltac:(discriminate) F (1-x+w) b s (BQ_up (1-x+w+(length gs-1)) _ _ C ltac:(lia)) H).
 - exact (floor_train r X K1 (1-x) V gs R Y ltac:(discriminate) F w b s (BQ_up (w+(length gs-1)) _ _ C ltac:(lia)) H).
 - destruct (B eq_refl) as (B1 & N). destruct F as [|g gs G F];[contradiction|]. cbn [length] in *. rewrite <-Nat.add_succ_comm.
   pose proof (BQ_up (2-x+w) _ _ C ltac:(lia)) as C0.
   assert (Go:exists a,Read s Mark g a /\ frontAt x r X (markFront FV b) (S w) (markRes FV b [g]) a).
   { unfold frontAt. destruct b as [|[|[|[|b]]]];try lia;cbn [markFront markRes fK headDigit lag endRes].
     - destruct (unwrap_r r X x _ s g R Y H ltac:(lia) ltac:(lia)) as (a & E & M). exists a. split;[exact E|].
       destruct x as [|[|x]];[| |lia];cbn [lin3e105_skel.flipH Nat.eqb Nat.sub Nat.add] in M |- *;rewrite ?Nat.sub_0_r in M;exact M.
     - replace (1-x+S w) with (2-x+w) by lia. exact (turn_any r X x _ 2 s g R Y (or_introl eq_refl) H ltac:(lia)).
     - replace (1-x+S w) with (2-x+w) by lia. exact (turn_any r X x _ 3 s g R Y (or_intror eq_refl) H ltac:(lia)). }
   destruct Go as (a & E & M). unfold frontAt in M.
   destruct (floor_train r X (fK (markFront FV b)) (headDigit (markFront FV b) x) V gs R Y ltac:(destruct b as [|[|b]];discriminate) F _ _ a (BQ_up (lag (markFront FV b) x+S w+(length gs-1)) _ _ C ltac:(destruct b as [|[|b]];cbn [markFront lag];lia)) M) as (d & T & D).
   exists d. split;[exact (train_cons _ _ _ _ _ E T)|]. rewrite Nat.add_assoc.
   destruct b as [|[|b]],gs;exact D.
Qed.
(* A block of markers in front of any object: FE or F1 stays, and the last marker alone names the last digit. *)
Corollary block_read fr r x X V w gs s : x<=1 -> (1<=r)%Z -> (256<=X)%Z -> gs<>[] -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 (BQ (lag (settled fr) x+w+length gs)<=V)%Z -> standsOn x r X fr w s ->
 exists b d,Train s gs d /\ frontAt x r X (settled fr) (w+length gs) (endRes b gs) d.
Proof.
 intros A R Y N F C (b & B & H). exists b. destruct (marks_read fr r x X V w b gs s A R Y F C ltac:(intro E;rewrite (B E);split;[lia|exact N]) H) as (d & T & D).
 exists d. split;[exact T|]. destruct fr;[exact D|exact D|rewrite (B eq_refl) in *;exact D].
Qed.
Lemma p4_nonneg a : (0<=p4 a)%Z.
Proof. rewrite p4_eq. apply Z.pow_nonneg. lia. Qed.
Lemma limit_mono a b : a<=b -> limit a<=limit b.
Proof. intro H. unfold limit. apply Nat.pow_le_mono_l. lia. Qed.
(* Marker zero alone controls the fee when the whole row has been
   spent. Until then its price is already below the ceiling. *)
Definition feeBound d r u :=
 (valueAt d r u 0-tollL (dP d)<=64*p4 (dP d))%Z.
End lin3f27_link.

Module lin3i36_visit.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e570_chain lin3e583_block lin3e636_ports
 lin3e666_tail lin3e674_clock.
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
 intros B Walk R i z s v I Next Up.
 apply (Walk R i z s v R ltac:(lia) Next).
 intros X G. exact (lin3e103_asc.ascV_W _ _ _ _ _ _ (Up X) G R).
Qed.
Theorem over_visits A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 visitsV (dP d) (rowIn d r) m A -> visitsV (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay [F Walk]. split;[exact (flexible_over A d r F)|].
 intros R j t c v Tail Hj Start Run.
 pose proof (flat_of_walking _ _ _ _ _ HM Walk) as Flat.
 destruct (to_fourth d r M Rg Pay A R j t c Flat Hj Start) as (s & B & mid & Move & Next & Time & Frame & NextRow).
 destruct (Walk R _ s mid _ Tail (Nat.le_trans _ _ _ Time HM) Next (lin3e673_carry.parent_walk Frame Run)) as (dst & Back & Done).
 exists dst. exact (conj (evstep_progress_trans _ _ _ _ Move Back) (NextRow _ _ _ Done)).
Qed.
End lin3i36_visit.

Module lin3f27_fold.
Import lin3e20_zone.
Fixpoint liftP n P := match n with 0=>P | S a=>liftP a (Pnx P) end.
End lin3f27_fold.

Module lin3f56_lean.
Import lin3e9_unit lin3e38_sz lin3e41_tow lin3e111_marg lin3e123_tg lin3e227_upper lin3e573_order lin3e665_align lin3e669_align lin3e657_gap
 lin3e659_bound lin3e664_prefix lin3e707_cost lin3e717_paid lin3e318_three lin3e717_lean lin3e725_tag lin3e93_sweep lin3e717_cap lin3e108_end
 lin3f27_link.
Local Open Scope Z_scope.
Local Opaque valueAt wideMarker.
Definition clearOK d r (u0:nat) := forall (u y:nat),
 let P:=dP d in let x:=valueAt d r u (wideMarker d r u) in
 (u0<=u)%nat -> (y<=lin3e714_train.limit P)%nat -> 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Lemma old_value d r u j : viable d r -> rapid d -> (j<u)%nat ->
 0<=3*valueAt d r (u-1) j<=valueAt d r u j.
Proof.
 intros V (La & Ka & _) J.
 pose proof (floor_value d r (u-1) j V ltac:(lia)) as F.
 pose proof (proj1 (proj2 (proj2 (proj1 V)))) as Lo.
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. nia.
Qed.
(* What a turn of a kept row puts on the tape, for a register of any size y
   within the limit: the rest of the fee, and below the toll the gap that the
   descent leaves and the marker at which it lands. *)
Section Turn.
Variables (d:ldat) (r:Z) (u y:nat).
Local Notation P := (dP d).
Local Notation h := (wideMarker d r u).
Local Notation x := (valueAt d r u h).
Local Notation D := (tollL P-x).
Hypothesis Y : (y<=lin3e714_train.limit P)%nat.
Lemma drop_pays K : clearOK d r u -> x<tollL P -> lin3e675_drop.dropAt P x K -> BQ y<=Z.of_N (6*lin3b1_jump.LpN K) /\ BQ y<=3*D+12.
Proof.
 intros Cl E (J & G & _). change (2<=K<P)%nat in J.
 pose proof (Cl u y (le_n _) Y) as Far. cbv zeta in Far. pose proof (BQ_ge y).
 rewrite N2Z.inj_mul. change (Z.of_N 6) with 6.
 change (6<=UKg K-(UKg P-x)) in G.
 rewrite (UKg_gen K ltac:(lia)) in G. lia.
Qed.
Hypotheses (A:plainRow d r) (Rp:rapid d) (U3:(3<=u)%nat).
Lemma lean_gap : AP P<x<tollL P ->
 3*D+12<=64*p4 P /\ endBounds P y (Z.to_N (Z.of_N (gapAt d r u h)-4*D-12)).
Proof.
 intro H. pose proof (proj1 A) as V. pose proof (proj1 (usable d r u V)) as B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (proj2 V)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (old_value d r u h V Rp ltac:(lia))) as (Positive & T & G).
 split;[exact (proj2 T)|]. set (z:=valueAt d r (u-1) h) in *.
 assert (E:Z.of_N (gapAt d r u h)-4*D-12=KR P+4-3*z-4*D-12).
 { unfold gapAt. fold z. rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y). lia.
 - pose proof (plain_digit d r (u-1) h A ltac:(lia)) as Digit. fold z in Digit.
   pose proof (proj1 (proj2 A)) as P4. pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);lia).
   lia.
Qed.
Lemma paid_gap : clearOK d r u -> feeBound d r u -> tollL P<=x -> endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros Cl J T. pose proof (proj1 A) as V. pose proof (proj1 (proj2 V)) as L. pose proof (proj1 (proj2 A)) as P4.
 change (RegSz P) in L. destruct (usable d r u V) as (B & Bd). pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (Cl u y (le_n _) Y) as Far. cbv zeta in Far. pose proof (BQ_ge y).
 apply end_form.
 - destruct (Nat.eq_dec h 0) as [E|Jp].
   { unfold feeBound in J. rewrite E in *. lia. }
   specialize (Bd (h-1)%nat ltac:(lia)).
   pose proof (old_value d r u (h-1) V Rp ltac:(lia)) as O.
   pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
   replace (S (h-1)) with h in E by lia.
   rewrite (AP_R _ L) in Bd. pose proof (L_A P L).
   rewrite (UK_R P L) in *. rewrite p4_eq. lia.
 - pose proof (plain_digit d r u h A ltac:(lia)) as E.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (F:tollL P mod 4=0) by (rewrite (UK_R P L);lia). lia.
Qed.
End Turn.
End lin3f56_lean.

Module lin3e722_cap.
Import lin3e27_merge lin3e42_fast lin3e9_unit lin3e239_charge.
Local Open Scope Z_scope.
Theorem og_full P : RegA P ->
 let A:=4^Z.of_nat P in let O:=OGc (S P) (KR P) in
 128*(A*A)<=O<=1024*(A*A).
Proof. intro R. exact (proj2 (price_limits _ (proj1 R))). Qed.
End lin3e722_cap.

Module lin3e722_price.
Definition earlyPrice P x := (0<=x /\ 4*x<=4^Z.of_nat P /\ x mod 4=3)%Z.
End lin3e722_price.

Module lin3e722_place.
Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e38_sz lin3e229_hit lin3e271_full lin3e105_skel lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price
 lin3e722_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition priceA P g := p4 P<=Z.of_N g<=p4 (Pnx P) /\ rN g=1%nat.
(* Each gain has the same size and residue estimate, including the
   remnant of a child and the last visit before payment. *)
Lemma gain_band P x : RegA P -> 0<=x ->
 let A:=4^Z.of_nat P in let g:=(128*A+1)*x+OGc (S P) (KR P) in
 65*A+4<=g /\ 128*(A*A)<=g /\ (x<=11*A -> g<=3072*(A*A)) /\
 ((P mod 4=0)%nat -> g mod 4=(x+2) mod 4).
Proof.
 intros R B A g. pose proof (og_full P R) as O. cbv zeta in O. fold A in O.
 assert (0<=A*x) by nia. assert (A<=A*A) by nia.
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
 pose proof (L_A _ L). pose proof (n_A _ L). pose proof (A_big _ L).
 unfold f,train_cost,middleFee,hitCost,gz. rewrite (Z2N.id ((128*_+1)*b+_)) by lia.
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
Import lin3e9_unit lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e42_fast lin3e229_hit lin3e237_value lin3e237_budget
 lin3e257_div lin3e271_full lin3e722_price lin3e722_place lin3e93_sweep.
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
 z<=32*Y /\ z mod 4=3 /\ (4*x<=A -> 4*Y<=z) /\ (60*x+255<=352*A -> 4096*(p4 P*p4 P)<=z).
Lemma token_poly A p b c x z :
 1000000<=A -> 0<=p<=A -> p mod 4=0 -> 0<=b -> 4*b<=A ->
 0<=c<=8*A -> 0<=x<=6*A -> (b+x) mod 4=2 ->
 let w:=A*A in let t:=A*(22528*A-3840*x-960)+3840*(A*b)+450*p+794+30*b+120*c in
 15*z=1024*(w*t)+5760*(A*p)+7360*A+1920*(A*b)+270*p+527+15*(x+b+4*c) ->
 z<=32*(65536*(w*w)) /\ z mod 4=3 /\
 (4*x<=A -> 4*(65536*(w*w))<=z) /\ (60*x+255<=352*A -> 4096*w<=z).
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
 - assert (R:60<=t) by (clear - L P B C T t;unfold t;nia).
   assert (60*w<=w*t) by (clear - L W R t w;nia). lia.
Qed.
Theorem contact_line P b c x z :
 RegA P -> (P mod 4=0)%nat ->
 let A:=4^Z.of_nat P in let G:=hitCost P b c in
 0<=b -> 4*b<=A -> 0<=c<=8*A -> 0<=x<=6*A -> (b+x) mod 4=2 ->
 let r:=128*A*x+PEc (S P) (KR P)-(G-4) in
 let d:=(128*A+1)*x+OGc (S P) (KR P)-3-r in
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
 rewrite <- (Z.add_cancel_l _ _ (15*OGc (S P) (KR P))). rewrite O at 1. ring.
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
Import lin3e20_zone lin3e35_hcr lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e34_tr lin3e51_wakef lin3e288_reserve lin3e297_threshold
 lin3e722_price lin3e723_intro lin3e105_skel lin3e123_chk lin3e724_tok lin3e93_sweep.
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
 rewrite bneed_Z,bneedV_Z by (unfold p;lia).
 pose proof (pow4_L p) as E. pose proof (pow4_L (p-1)) as F.
 replace (S (p-1)) with p in F by (unfold p;lia).
 rewrite <-p4_eq,lin3e93_sweep.fourS in E. rewrite <-p4_eq in F.
 assert (Y:p4 p=64*(A*A)).
 { rewrite p4_eq. replace (Z.of_nat p) with (3+(Z.of_nat P+Z.of_nat P)) by (unfold p;lia).
   rewrite !Z.pow_add_r by lia. reflexivity. }
 split;[exact Y|]. split;[lia|]. split;[lia|].
 intro D. apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D. unfold p. lia.
Qed.
(* The next row can freeze either kind of word. Only its cost and
   its residue modulo four enter the calculation. A deep fee with
   last digit three always leaves such a word. *)
Lemma word_costed P g x cost :
 RegA P -> (P mod 4=0)%nat -> 0<=x<=11*4^Z.of_nat P ->
 (9*p4 (Pnx P)<=8*Z.of_N g<=512*p4 (Pnx P))%Z /\ rN g=3%nat ->
 0<=Z.of_N cost<=1024*(4^Z.of_nat P*4^Z.of_nat P) /\ Z.of_N cost mod 4=0 ->
 p4 (Pnx P)<=Z.of_N (word P g x)-Z.of_N cost<=64*p4 (Pnx P) /\ rN (word P g x-cost)%N=3%nat.
Proof.
 intros R D (B & H) (Z0 & V) (Cost & Digit).
 pose proof (proj1 R) as L. pose proof (A_big _ L) as Ab.
 pose proof (lin3e227_room.merge_cap P x R H) as M.
 unfold B0of in M. fold (tollL P) in M.
 pose proof (merge_floor P x R B) as F. rewrite p4_eq,Nat2Z.inj_add,Z.pow_add_r in F by lia.
 destruct (costs_positive P L) as (K & T). rewrite p4_eq in M.
 assert (Y:65536*(1000000*(4^Z.of_nat P*4^Z.of_nat P))<=p4 (Pnx P)).
 { rewrite next_square. clear - Ab;nia. }
 assert (W:1000000*4^Z.of_nat P<=4^Z.of_nat P*4^Z.of_nat P) by (apply Z.mul_le_mono_nonneg_r;lia).
 rewrite word_form.
 assert (S:Z.of_N (Z.to_N (Z.of_N g-4-MRof P x))=Z.of_N g-4-MRof P x) by (apply Z2N.id;lia).
 split;[lia|]. apply Nat2Z.inj. unfold rN in V|-*.
 rewrite N_nat_Z,N2Z.inj_mod,N2Z.inj_sub by lia. change (Z.of_N 4) with 4.
 apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D.
 apply (f_equal Z.of_nat) in V. rewrite N_nat_Z,N2Z.inj_mod in V. change (Z.of_N 4) with 4 in V.
 rewrite S. unfold MRof.
 rewrite (psiE0_R P L (proj1 (proj2 R))),(cOv_R P L (proj1 (proj2 R))).
 pose proof (pe_digit P) as E. clear - E D V Digit;lia.
Qed.
Theorem word_price P g x :
 RegA P -> (P mod 4=0)%nat -> 0<=x<=11*4^Z.of_nat P ->
 (9*p4 (Pnx P)<=8*Z.of_N g<=512*p4 (Pnx P))%Z /\ rN g=3%nat ->
 priceB P (word P g x) /\ residueB P (word P g x)=3%nat.
Proof.
 intros R D B G. destruct (word_charges P) as (S & H & E & F).
 refine (word_costed P g x (frozenCost P) R D B G _). split;[lia|exact (F D)].
Qed.
(* One marker more leaves the fee deep and its last digit unchanged. *)
Lemma hold_deep P a z :
 RegA P -> 0<=a<=8*4^Z.of_nat P ->
 (5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P))%Z /\ z mod 4=3 ->
 (9*p4 (Pnx P)<=8*Z.of_N (hold P (Z.to_N z) a)<=512*p4 (Pnx P))%Z /\ rN (hold P (Z.to_N z) a)=3%nat.
Proof.
 intros (L & _) A (Z0 & V). pose proof (A_big _ L) as Ab. pose proof (L_A _ L) as La. pose proof (n_A _ L) as Na.
 assert (Y:65536*(1000000*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite next_square. assert (W:1000000*4^Z.of_nat P<=4^Z.of_nat P*4^Z.of_nat P) by (apply Z.mul_le_mono_nonneg_r;lia).
   set (w:=4^Z.of_nat P*4^Z.of_nat P) in *. assert (w<=w*w) by (clear - Ab W;nia). lia. }
 assert (S:Z.of_N (hold P (Z.to_N z) a)=z-4+4*a-(32*Z.of_N (lin3b1_jump.LpN P)-12*Z.of_nat P-8)).
 { unfold hold,lin3e9_inv.gz. rewrite (KR_R _ L),(UK_R _ L),!Z2N.id by lia. lia. }
 split;[lia|]. apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4. rewrite S. lia.
Qed.
Lemma save_costed P a b z cost :
 RegA P -> (P mod 4=0)%nat -> 0<=a -> a<=8*4^Z.of_nat P ->
 0<=b<=11*4^Z.of_nat P ->
 (5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P))%Z /\ z mod 4=3 ->
 0<=Z.of_N cost<=1024*(4^Z.of_nat P*4^Z.of_nat P) /\ Z.of_N cost mod 4=0 ->
 let g:=save P (Z.to_N z) a b in
 p4 (Pnx P)<=Z.of_N g-Z.of_N cost<=64*p4 (Pnx P) /\ rN (g-cost)%N=3%nat.
Proof. intros R D A X B Z0 C. exact (word_costed P _ b cost R D B (hold_deep P a z R (conj A X) Z0) C). Qed.
Theorem saved_price P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> earlyPrice P b ->
 richToken P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D (A & X & _) (B & H & _) (U & V).
 exact (word_price P _ b R D ltac:(lia) (hold_deep P a z R ltac:(lia) ltac:(split;[lia|exact V]))).
Qed.
End lin3e724_save.

Module lin3e734_prices.
Import lin3e42_fast lin3e723_intro lin3e722_place lin3e41_tow lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok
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
   unfold savedAt,keptAt,feeAt,lin3e525_tick.returnGap. fold P.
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
Import lin3e9_unit lin3e41_tow lin3e570_row lin3e725_tag lin3e573_order.
Local Opaque rowFund.
Lemma original_prices d r x :
 plainRow d r -> 0<x -> (rowPrice d r (x-1)<=AP (dP d))%Z -> pricesFit d r x (x/2).
Proof.
 intros D X T.
 pose proof (proj1 D) as [Lv [_ [Pos _]]]. set (v:=x-1) in *.
 pose proof (Nat.div_mod x 2 ltac:(lia)).
 pose proof (Nat.div_mod v 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound v 2 ltac:(lia)).
 replace x with (S v) at 1 by (unfold v;lia).
 apply tags_before;[exact D|lia|].
 intros i I. exact (Z.le_trans _ _ _ (mark_order d r v i v (v/2) Lv Pos ltac:(lia)
    ltac:(lia) (le_n _) ltac:(lia)) T).
Qed.
End lin3e735_train.

Module lin3e699_close.
Import lin3h05_origin lin3e673_free lin3e221_loop lin3r_rules lin3e223_place lin3e672_lean lin3e674_clock lin3e699_guard lin3e699_bound
 lin3e700_space lin3e671_law lin3e35_kap.
Local Opaque upperP lastTurnO P0K rootDateO.
(* A paid turn supplies the budget of the free row, at either origin. *)
Theorem walk_exact o n R Q z c T post :
 let k:=level n in 4<=k -> first_dateO o k<=Q -> 35*Q+2*k+94<P0K k -> turnPaid o k Q=true ->
 freeAtO o (S n) R Q z c -> walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o (S n) T (S Q) post dst.
Proof.
 intros k K L Room Pay Free Walk.
 destruct (lin3i39_tail.shift_first o (S n) R Q z c T post L Free Walk) as (mid & Out & Site).
 destruct (lin3i39_tail.shift_on o (S n) Q post T mid) as (dst & Move & Next);[|exact Site|exists dst;exact (conj (progress_trans _ _ _ _ Out Move) Next)].
 pose proof (turn_limit o n Q ltac:(fold k;lia)) as C.
 split;[unfold pairsO in *;lia|].
 replace (indexO o Q+8*2) with (indexO o (Q+2)) by (unfold indexO;lia).
 replace (countO o Q+2*2) with (countO o (Q+2)) by (unfold countO;lia).
 exact (lin3e223_cycle.gates_full _ _ _ (proj2 (gates_exactO o k Q K ltac:(lia)) Pay)).
Qed.
(* A root walks up to its last turn: before the first date there is
   ample room, from there on its paid turns supply the budget. *)
Theorem root_walker o n :
 let k:=level n in walkingVisits (upperP k) (lin3e570_row.rowIn (lin3e255_tick.root k) (lin3e636_base.before o k)) (lastTurnO o k) (freeAtO o (S n)).
Proof.
 intros k R j t c w T B H Act. assert (K:4<=k) by (unfold k,level;lia). rewrite (lin3root_row.clock o k ltac:(lia)) in Act.
 destruct (le_dec (first_dateO o k) j) as [L|L].
 - pose proof (turn_room o k K) as Room.
   exact (walk_exact o n R j t c T w K L ltac:(fold k;lia) (proj1 (proj2 (turn_date o k K)) j B) H Act).
 - refine (free_walkO o (S n) R j t c T w (lin3e548_count.room_bound o (S n) j _) H Act). change (S (S n)+2) with k.
   rewrite correct_dateO in L. pose proof (lin3e641_seed.budget_size k K). pose proof (lin3e641_seed.age_floor (k-4)).
   destruct o;cbn [lin3e368_origin.origin] in L;lia.
Qed.
End lin3e699_close.

Module lin3h97_link.
Import lin3b2_rle lin3e20_zone lin3e525_tick lin3e77_real lin3e17_ret lin3e93_sweep.
Local Opaque p4.
Lemma frozen_view P g T :
 den (runsB P (Some g) T) 0inf=lin3e734_hold.Bword P g (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den. cbn [den].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia. reflexivity.
Qed.
End lin3h97_link.


Module lin3v06_grow.
(* After u visits, at most u/2 markers have been saved. *)
Lemma wide_le d r u : lin3e659_bound.wideMarker d r u<=u/2.
Proof. unfold lin3e659_bound.wideMarker. exact (proj1 (lin3e653_find.boundary_spec _ (u/2))). Qed.
Lemma pow_lin z : 1024*(z+1)<=4^(5+z).
Proof.
 induction z as [|z IH];[apply Nat.eq_le_incl;reflexivity|].
 replace (5+S z) with (S (5+z)) by lia. rewrite Nat.pow_succ_r'. lia.
Qed.
End lin3v06_grow.
