From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e38_lvl lin3e27_geo lin3e555_order lin3e546_gate lin3e504_update lin3e718_law lin3e718_paid lin3e11_inv lin3e717_cap.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e227_upper lin3e318_three lin3e530_ledger lin3e573_order lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_prefix lin3e675_zero lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e669_align lin3e695_law lin3e695_low lin3e696_return lin3e716_seed lin3e696_law lin3e696_last lin3e670_initial lin3e715_saved lin3e719_rewind lin3e719_init lin3e787_seed lin3e787_stop lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e717_digits lin3e697_bridge lin3e696_rise lin3e663_rate lin3e720_land lin3e653_find lin3f16_older lin3f18_marker.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker lastTurn.
Lemma marks_from k v m :
 let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> m<=v -> (forall i,i<m -> (valueAt d r v i<=AP (upperP k))%Z) ->
 validMarks k (S v) m.
Proof.
 intros d r K M H.
 unfold validMarks,passGaps,gapsOf,saved,ledger,tagged. fold d r.
 replace (S v-1) with v by lia.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 change (taggedGap (upperP k) (Z.to_N (KR (upperP k)+4-3*valueAt d r v i))).
 apply tagged_price.
 - exact (regPL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - split;[exact (floor_root k v i K ltac:(lia))|exact (H i ltac:(lia))].
 - exact (marker_digit k v i K ltac:(lia)).
Qed.
Lemma three_up d r C j :
 LvD d -> rapid d -> dlam d=lam2 -> j+3<=C ->
 (dM d<valueAt d r C j)%Z ->
 (tollL (dP d)<=valueAt d r C (j+3))%Z.
Proof.
 intros D A L J H0. apply (paid_mass d r C (j+3) D A J).
 assert (H:(capital d (dM d)<capital d (valueAt d r C j))%Z)
   by (unfold capital,vL;rewrite L;unfold lam2;nia).
 rewrite mass_mark in H by (exact D||lia).
 destruct A as (_ & Kp & M0 & _ & _ & T).
 assert (X:(capital d (tollL (dP d))<=50*capital d (dM d))%Z)
   by (unfold capital,vL;rewrite L;unfold lam2;nia).
 assert (N:(0<=capital d (dM d))%Z) by (unfold capital,vL;rewrite L;unfold lam2;nia).
 unfold gainAt in *. rewrite L in *.
 replace (C-j) with ((C-(j+3))+3) in H by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r in * by lia.
 set (a:=(muL lam2^Z.of_nat j)%Z) in *. set (b:=(lam2^Z.of_nat (C-(j+3)))%Z) in *.
 replace (a*(b*lam2^Z.of_nat 3)*capital d r)%Z with (lam2^Z.of_nat 3*(a*b*capital d r))%Z in H by ring.
 replace (a*muL lam2^Z.of_nat 3*b*capital d r)%Z with (muL lam2^Z.of_nat 3*(a*b*capital d r))%Z by ring.
 generalize dependent (a*b*capital d r)%Z. intros w H.
 let x:=eval vm_compute in (lam2^Z.of_nat 3)%Z in change (lam2^Z.of_nat 3)%Z with x in H.
 let x:=eval vm_compute in (muL lam2^Z.of_nat 3)%Z in change (muL lam2^Z.of_nat 3)%Z with x.
 lia.
Qed.
Definition seedGap k :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 rootFirst k C -> wideMarker d r C+2<=markerAt 2 C.
Definition seedCase k u m :=
 let C:=rootDate k in let j:=markerAt 2 C in
 (rootFirst k C /\ u=C /\ m=j) \/
 (~rootFirst k C /\ rootFull k C /\ u=S C /\ m=j) \/
 (rootEmpty k C /\ u=S C /\ m=S j).
Lemma seed_cases k U u m base :
 rootCase k (rootDate k) -> seedAt k U=(u,m,base) -> seedCase k u m.
Proof.
 intros Choice E. unfold seedAt in E. cbv zeta in E.
 destruct (first_dec k (rootDate k)) as [X|X].
 { injection E as <- <- _. left. tauto. }
 destruct (full_dec k (rootDate k)) as [Y|Y].
 { injection E as <- <- _. right. left. tauto. }
 destruct (slots k (rootDate k)) as [[[s0 G] a0] b].
 injection E as <- <- _. right. right.
 destruct Choice as [D|[D|D]];[contradiction|contradiction|tauto].
Qed.
Lemma seed_keep k u m :
 let d:=lowD k 3 in let r:=due k 0 in let C:=rootDate k in
 7<=k -> seedCase k u m ->
 C<=u<=S C /\ forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros d r C K Case. unfold seedCase in Case. cbv zeta in Case. fold C in Case.
 pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A].
 pose proof (proj1 (proj2 (first_prefix k C K F))) as M.
 assert (Next:forall j,markerAt 2 C<=j<=S C ->
  forall t,canKeep d r (S C+t) (savedCount d r (S C) j t)).
 { intros j [P U]. destruct (root_next k C K F) as [W H].
   refine (keep_later d r (S C) j 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia))
    U _ H (root_later k C K F)).
   unfold fitsRow in *. fold d r in W. destruct W as [X|[X Y]];[left;lia|right;split;[lia|exact Y]]. }
 destruct Case as [(X & -> & ->)|[(_ & _ & -> & ->)|(_ & -> & ->)]].
 - destruct (first_initial k C K X) as [J H]. split;[lia|].
   exact (keep_later d r C _ 0 V eq_refl A (bottom_long k C C K F (le_n _))
     M J H (root_marks k C K F)).
 - split;[lia|apply Next;lia].
 - split;[lia|apply Next;lia].
Qed.
Lemma first_row k u m :
 let d:=lowD k 3 in let r:=due k 0 in let C:=rootDate k in
 7<=k -> seedCase k u m -> seedGap k -> 0<wideMarker d r u ->
 wideMarker d r u+2<=m /\ validMarks k u m.
Proof.
 intros d r C K Case Gap Pos. unfold seedCase,seedGap in Case,Gap. cbv zeta in Case,Gap. fold C d r in Case,Gap.
 pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A]. change (viable d r) in V. change (rapid d) in A.
 pose proof V as (D & _ & B & _).
 pose proof (proj1 (room_digits k C ((C+1)/2) K (le_n _) (le_n _))) as Age.
 unfold clearanceExp in Age.
 set (j:=markerAt 2 C) in *. assert (Ej:j=(C+1)/2) by (unfold j,markerAt;lia).
 assert (HS:S C/2=(C+1)/2) by (f_equal;lia).
 destruct Case as [(X & -> & ->)|[(NF & Y & -> & ->)|(Z & -> & ->)]].
 - split;[exact (Gap X)|exact (initial_marks k K)].
 - destruct (full_last k C K Y) as [X|[P E]];[contradiction|].
   fold j in E. unfold rootFull in Y. fold d r j in Y.
   pose proof (advance_money d r C j 0 D B eq_refl ltac:(lia)) as Adv.
   change (retreat 0) with 17 in Adv.
   assert (Hj:j-17<=S C/2) by lia.
   assert (Hv:(AP (dP d)<valueAt d r (S C) (j-17))%Z).
   { destruct A as (_ & _ & _ & _ & T & _). lia. }
   destruct (reached_bar d r (S C) (j-17) Hj Hv) as [_ W].
   split;[fold j;lia|].
   apply marks_from;[exact K|lia|]. intros i I.
   destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) as (_ & _ & S3).
   change (boundary_at (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) with (rootLen k C) in S3.
   rewrite E in S3. exact (proj1 (Z.leb_le _ _) (S3 i I)).
 - destruct Z as [Ev Z]. fold d r C j in Z.
   assert (Lim:(dM d<valueAt d r C j)%Z).
   { pose proof (proj2 F) as NL. rewrite (limit_iff k C ltac:(lia)) in NL.
     unfold d,r,j. rewrite bottom_price by lia. unfold mark. rewrite written_value by lia.
     apply Z.nle_gt. exact NL. }
   pose proof (three_up d r C j D A eq_refl ltac:(lia) Lim) as T3.
   pose proof (advance_money d r C (j+3) 0 D B eq_refl ltac:(lia)) as Adv.
   change (retreat 0) with 17 in Adv.
   assert (Hv:(AP (dP d)<valueAt d r (S C) (j+3-17))%Z).
   { destruct A as (_ & _ & _ & _ & T & _). lia. }
   destruct (reached_bar d r (S C) (j+3-17) ltac:(lia) Hv) as [_ W].
   split;[fold j;lia|].
   apply marks_from;[exact K|lia|]. intros i I.
   exact (Z.le_trans _ _ _ (mark_order d r C i C j D B ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) Z).
Qed.
Theorem seed_sweep k U u m base :
 let q:=lastTurn k in
 7<=k -> chooseStop k q=CrossFour -> rootCase k (rootDate k) -> seedGap k ->
 seedAt k U=(u,m,base) ->
 rootDate k<=u /\ u<q /\ m<=P0K k*P0K k /\ sweepable k u m (S (q-u)).
Proof.
 intros q K Stop Choice Gap Seed. set (C:=rootDate k). set (d:=lowD k 3). set (r:=due k 0).
 pose proof (seed_cases k U u m base Choice Seed) as Case.
 destruct (seed_keep k u m K Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_marker k q K eq_refl Stop) as Lm. fold d r in Lm.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A].
 assert (Pos:forall a,a<=q-u -> 0<wideMarker d r (u+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (u+a) 0 (q-(u+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (u+a+(q-(u+a))) with q in I by lia. lia. }
 split;[lia|]. split;[lia|]. split.
 { unfold seedCase in Case. cbv zeta in Case. fold C in Case.
   assert (m<=S (markerAt 2 C)) by (destruct Case as [(_ & _ & ->)|[(_ & _ & _ & ->)|(_ & _ & ->)]];lia).
   assert (Mp:m<=P0K k) by (unfold markerAt in *;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
   clear -Mp. destruct (P0K k) as [|p];[lia|nia]. }
 intros a J. cbv zeta. fold d r.
 split;[exact (Pos a ltac:(lia))|]. split;[|split;[exact (Ready a)|]].
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj1 (first_row k u m K Case Gap P0)).
   + destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (u+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r u a) in Z |- *. lia.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj2 (first_row k u m K Case Gap P0)).
   + rewrite Nat.add_succ_r. exact (previous_valid k (u+a) K).
Qed.
