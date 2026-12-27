(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper
 e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e318_to_e675_turn e33_to_e115_p10 e445_to_i49_final e448_to_f23_slots e450_to_xi2_site
 e477_to_f03_head e491_to_e706_join e499_to_e512_hit e650_to_xv4_visit e674_to_i47_put e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo
 e74_to_e196_spill f11_to_f80_f12_child f14_to_v07_marg.
From L3 Require lin3f80_f16_older.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x04_seed.
Import lin3e35_kap lin3e718_law lin3e659_bound lin3e663_drift lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin
 lin3e696_law lin3e719_rewind lin3e787_seed lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3f16_older lin3f18_sweep.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Theorem seed_sweep_pos k U u m base :
 let q:=lastTurn k in
 7<=k -> 0<wideMarker (lowD k 3) (due k 0) q -> rootCase k (rootDate k) -> seedGap k ->
 seedAt k U=(u,m,base) ->
 rootDate k<=u /\ u<q /\ m<=P0K k /\ sweepable k u m (S (q-u)).
Proof.
 intros q K Lm Choice Gap Seed. set (C:=rootDate k). set (d:=lowD k 3). set (r:=due k 0).
 pose proof (seed_cases k U u m base Choice Seed) as Case.
 destruct (seed_keep k u m (PeanoNat.Nat.lt_le_incl _ _ K) Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (room_past k C (PeanoNat.Nat.lt_le_incl _ _ K) F) as Rm. pose proof (proj1 (turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) as Ts. fold q in Ts.
 fold d r in Lm.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 assert (Pos:forall a,a<=q-u -> 0<wideMarker d r (u+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (u+a) 0 (q-(u+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (u+a+(q-(u+a))) with q in I by lia. lia. }
 split;[lia|]. split;[lia|]. split.
 { unfold seedCase in Case. cbv zeta in Case. fold C in Case.
   assert (m<=S (markerAt 2 C)) by (destruct Case as [(_ & _ & ->)|[(_ & _ & _ & ->)|(_ & _ & ->)]];lia).
   unfold markerAt in *;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia. }
 intros a J. cbv zeta. fold d r.
 split;[exact (Pos a ltac:(lia))|]. split;[|split;[exact (Ready a)|]].
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj1 (first_row k u m (PeanoNat.Nat.lt_le_incl _ _ K) Case Gap P0)).
   + destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (u+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r u a) in Z |- *. lia.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj2 (first_row k u m (PeanoNat.Nat.lt_le_incl _ _ K) Case Gap P0)).
   + rewrite Nat.add_succ_r. exact (previous_valid k (u+a) (PeanoNat.Nat.lt_le_incl _ _ K)).
Qed.
End lin3x04_seed.

Module lin3zg_exit.
(* From the older pairs behind the child to the end of the root row, once, for every stop and every root.
   rootWalk   : a walk over the root row from date u to date e that rises by S(e-u)*(P+3)+m and leaves End;   sweep_walk : the sweep lin3f80_f17_row.rewind_c is one, over any base.
   reads      : the shape of all the child stops: End, the size between v*(PK+3)+t*(P+3)+cb and that +3+2*P0K, the word.
   front_walk : from the row behind the older gaps;   exit_walk : from an exit (lin3x04_pass.exitAt), the older gaps first;   two_walk, four_walk : CrossTwo and CrossFour. *)
Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_train lin3e715_saved
 lin3e93_sweep lin3e716_iter lin3e705_end lin3e707_token lin3e699_guard lin3f16_older lin3f17_row lin3x04_pass lin3e221_loop lin3e787_stop
 lin3f01_guard lin3f11_walk lin3e37_lean lin3e706_single lin3e709_walk lin3e706_join lin3e112_join lin3e108_l1s lin3e137_cnt lin3e700_space
 lin3f01_site lin3f11_child lin3f19_count.
Local Notation previousGaps := lin3e712_rest.previousGaps.
Local Opaque lin3e712_rest.previousGaps lastTurn rootDate wideMarker cntA rearAfter p4 lin3e111_marg.BQ.
Lemma turns_small n h : turnsLeft (S n) h<=P0K (level n).
Proof.
 pose proof (count_small n) as Cs. unfold turnsLeft.
 pose proof (Nat.Div0.div_le_upper_bound (cntA (S n) false-2*h-leftCount (S n)) 2 (P0K (level n))) as D. apply D. lia.
Qed.
Definition rootWalk k e u m (End:nat->sst->Prop) (rear base:list run) : Prop := let P:=upperP k in let L:=wideMarker (lowD k 3) (due k 0) e in
 forall (f:bool) w s,64<=w -> w+S (e-u)*(P+3)+m+1+(if f then 1 else 0)<=limit P+L -> rowAt 19 P f w 3 s ->
 exists obj len e1 y,lin3f79_base.StepOKL s obj len e1 /\ End y e1 /\ y+L=w+S (e-u)*(P+3)+m+(if f then 1 else 0) /\ den rear 0inf=obj (den base 0inf).
Lemma sweep_walk k e u m base : 7<=k -> rootDate k<=u -> u<=e -> lin3e719_rewind.sweepable k u m (S (e-u)) ->
 rootWalk k e u m (fun y s=>rowAt 19 (upperP k) false y 3 s) (rearAfter (lowD k 3) (due k 0) u m (S (e-u)) base) base.
Proof.
 intros K7 Cu Uq Sw f w1 s Q Lim A. assert (E:savedCount (lowD k 3) (due k 0) u m (S (e-u))=wideMarker (lowD k 3) (due k 0) e) by (cbn [savedCount];f_equal;clear -Uq;lia).
 destruct (lin3f80_f17_row.rewind_c 19 k u m (S (e-u)) ltac:(lia) K7 Cu Sw f w1 s Q ltac:(rewrite E;exact Lim) A) as (o & l & e1 & y & Path & Rw & Y & I3). rewrite E in Y.
 exists o,l,e1,y. exact (conj Path (conj Rw (conj Y (I3 base)))).
Qed.
Definition reads k v t cb (End:nat->sst->Prop) (base:list run) s0 (I0:side) : Prop :=
 exists e y obj len,lin3f79_base.StepOKL s0 obj len e /\ End y e /\ v*(PK k+3)+t*(upperP k+3)+cb<=y /\ y<=v*(PK k+3)+t*(upperP k+3)+cb+3+2*P0K k /\ I0=obj (den base 0inf).
Section Walk.
Variables (k e u m v cb:nat) (rear base:list run) (End:nat->sst->Prop).
Local Notation P := (upperP k).
Local Notation L := (wideMarker (lowD k 3) (due k 0) e).
Hypotheses (K7:7<=k) (C0:cb<=4*PK k+9) (V4:4<=v \/ PK k<=cb) (Vq:v<=P0K k) (Eq:e<=P0K k) (Ue:u<=e) (Mb:m<=P0K k) (Wk:rootWalk k e u m End rear base).
Theorem front_walk f w s0 o1 l1 e0 (I0:side) : lin3f79_base.StepOKL s0 o1 l1 e0 -> rowAt 19 P f w 3 e0 ->
 v*(PK k+3)+cb+L<=w+(if f then 1 else 0)<=v*(PK k+3)+cb+3+P0K k+L -> I0=o1 (den rear 0inf) -> reads k v (S (e-u)) cb End base s0 I0.
Proof.
 intros Run Rw1 Sz I. destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (EK:PK k=2*P0K k+2) by reflexivity. assert (EP:P=4*PK k+8) by (unfold upperP,Pnx;lia). assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) Vq) as M1. pose proof (Nat.mul_le_mono_r (S (e-u)) (P0K k+1) (P+3) ltac:(clear -Eq;lia)) as M2.
 assert (Mu4:66<=v*(PK k+3)+cb) by (destruct V4 as [V|V];[pose proof (Nat.mul_le_mono_r _ _ (PK k+3) V);lia|lia]).
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;clear;lia).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 destruct (Wk f w e0 ltac:(clear -Sz Mu4;destruct f;lia) ltac:(rewrite EL;clear -Sz M1 M2 Mb EK C0;destruct f;lia) Rw1) as (o3 & l3 & e1 & y & Path & Rw & Y & I3).
 exists e1,y. do 2 eexists. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Rw|].
 split;[clear -Y Sz;lia|]. split;[clear -Y Sz Mb;lia|]. rewrite I,I3. reflexivity.
Qed.
Theorem exit_walk s0 o1 l1 e0 w c x (I0:side) : 0<L -> lin3f79_base.StepOKL s0 o1 l1 e0 -> exitAt x 18 (p4 P) w c e0 -> (x=XV -> c=3) ->
 v*(PK k+3)+cb+1<=w<=v*(PK k+3)+cb+2+P0K k -> I0=o1 (den (trailRuns (previousGaps k e) rear) 0inf) -> reads k v (S (e-u)) cb End base s0 I0.
Proof.
 intros Lm Run Mg Cc Sz I. destruct (large_scale k ltac:(lia)) as (Big & _). pose proof (older_count k e K7) as Oc. destruct (saved_gaps k e (PeanoNat.Nat.lt_le_incl _ _ K7)) as (Len & _). cbv zeta in Len.
 assert (Q2:e/2<=e) by (apply Nat.Div0.div_le_upper_bound;lia). assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (Mu4:66<=v*(PK k+3)+cb) by (destruct V4 as [V|V];[pose proof (Nat.mul_le_mono_r _ _ (PK k+3) V);lia|lia]).
 assert (Lim:w+length (previousGaps k e)<=limit P).
 { assert (EP:P=4*PK k+8) by (unfold upperP,Pnx;lia). unfold limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) Vq) as M1. rewrite EP. rewrite EK in *. clear -Sz M1 Oc Q2 Eq C0. lia. }
 destruct (older_front k e rear x w c e0 K7 ltac:(rewrite Len;exact Lm) ltac:(lia) Lim Cc Mg) as (e1 & o2 & l2 & Run2 & Rw1 & I2). rewrite Len in Rw1.
 refine (front_walk (exitF x) _ s0 _ _ e1 I0 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run2) Rw1 _ _);[clear -Sz Lm;destruct x;cbn [exitF];lia|rewrite I,I2;reflexivity].
Qed.
End Walk.
Lemma two_pos k q : 7<=k -> lastTurn k=q -> chooseStop k q=CrossTwo -> 0<wideMarker (lowD k 3) (due k 0) q.
Proof.
 intros K E Stop. apply (lin3i09_last.two_marker k q (PeanoNat.Nat.lt_le_incl _ _ K) E). unfold chooseStop in Stop. cbv zeta in Stop.
 repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end; try discriminate). lia.
Qed.
Lemma exit_c x c : c=3 \/ x=XK /\ c=5 -> x=XV -> c=3.
Proof. intros [->|(-> & _)] E;[reflexivity|discriminate E]. Qed.
Theorem exit_sweep n u m hh cb rear base s0 o1 l1 e0 w c x (I0:side) : let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lowD k 3) (due k 0) q -> 4<=turnsLeft (S n) hh -> rootDate k<=u /\ u<q /\ m<=P0K k /\ lin3e719_rewind.sweepable k u m (S (q-u)) ->
 rear=rearAfter (lowD k 3) (due k 0) u m (S (q-u)) base ->
 lin3f79_base.StepOKL s0 o1 l1 e0 -> exitAt x 18 (p4 (upperP k)) w c e0 -> c=3 \/ x=XK /\ c=5 ->
 turnsLeft (S n) hh*(PK k+3)+cb+1<=w<=turnsLeft (S n) hh*(PK k+3)+cb+2+P0K k -> I0=o1 (den (trailRuns (previousGaps k q) rear) 0inf) ->
 reads k (turnsLeft (S n) hh) (S (q-u)) cb (fun y s=>rowAt 19 (upperP k) false y 3 s) base s0 I0.
Proof.
 intros k q K7 C0 Lm U4 (Root & Lt & Mb & Sw) -> Run Mg Cc Sz I.
 exact (exit_walk k q u m _ cb _ base _ K7 C0 (or_introl U4) (turns_small n hh) (last_small k) (Nat.lt_le_incl _ _ Lt) Mb (sweep_walk k q u m base K7 Root (Nat.lt_le_incl _ _ Lt) Sw) s0 o1 l1 e0 w c x I0 Lm Run Mg (exit_c x c Cc) Sz I).
Qed.
Section Cross.
Variables (n u m:nat) (rear base:list run) (End:nat->sst->Prop).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (K7:7<=k) (K4:k mod 4=0) (Ue:u<=q) (Mb:m<=P0K k) (Wk:rootWalk k q u m End rear base).
Theorem two_walk h a t g R Fb : chooseStop k q=CrossTwo -> tailArith k q CrossTwo -> 4<=turnsLeft (S n) (19+4*q) -> tailData n q rear CrossTwo h a t g R -> (L6K k<=g)%N ->
 h=19+4*q /\ reads k (turnsLeft (S n) h) (S (q-u)) (2*PK k+4) End base (scE (S n) Fb) (incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf).
Proof.
 intros Stop Ar U4 TD Pay. assert (Eh:h=19+4*q) by (pose proof TD as (_ & s0 & m0 & _ & Rest); cbv zeta in Rest; destruct Rest as (Hh & _); lia).
 split;[exact Eh|]. rewrite <-Eh in U4.
 destruct (lin3v19_ctwo.child_older_two n q rear h a t g R Fb K7 K4 (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) (rows_count n K7) eq_refl Stop Ar U4 TD Pay) as (e0 & w & o1 & l1 & Run & Mg & Sz & _ & T1 & Sm & I).
 pose proof (count_small n) as Cs. rewrite (proj1 (saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K7))) in Sz.
 assert (OM:1<=offM false (turnsLeft (S n) h)<=2) by (unfold offM;destruct (Nat.even (turnsLeft (S n) h));lia).
 refine (front_walk k q u m _ (2*PK k+4) rear base End K7 ltac:(clear;lia) (or_introl U4) (turns_small n h) (last_small k) Ue Mb Wk false w _ o1 l1 e0 _ Run Mg _ I).
 clear -Sz T1 OM Sm Cs U4. destruct (lastSide false (turnsLeft (S n) h));lia.
Qed.
Theorem four_walk h a t g R Fb : chooseStop k q=CrossFour -> tailArith k q CrossFour -> tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 h=21+4*q /\ reads k (turnsLeft (S n) h) (S (q-u)) (4*PK k+9) End base (scE (S n) Fb) (incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf).
Proof.
 intros Stop Ar TD Pay. split;[destruct TD as (_ & s0 & m0 & _ & Rest); cbv zeta in Rest; destruct Rest as (Hh & _); lia|].
 destruct (four_series n q rear h a t g R (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) (rows_count n K7) Stop Ar TD Pay) as (_ & T1 & Sm).
 destruct (lin3f80_f16_older.child_older n q rear h a t g R Fb K7 K4 (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) (rows_count n K7) eq_refl Stop Ar TD Pay) as (e0 & w & o1 & l1 & Run & Mg & Sz & _ & I).
 pose proof (count_small n) as Cs. rewrite (proj1 (saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K7))) in Sz.
 assert (OM:1<=offM false (turnsLeft (S n) h)<=2) by (unfold offM;destruct (Nat.even (turnsLeft (S n) h));lia).
 refine (front_walk k q u m _ _ rear base End K7 (le_n _) (or_intror _) (turns_small n h) (last_small k) Ue Mb Wk true w _ o1 l1 e0 _ Run Mg _ I);[clear;lia|].
 clear -Sz T1 OM Sm Cs. destruct (lastSide false (turnsLeft (S n) h));lia.
Qed.
End Cross.
End lin3zg_exit.
