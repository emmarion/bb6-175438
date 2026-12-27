(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e232_to_e493_land e259_to_i38_budget e30_to_e40_chk e318_to_e675_turn e33_to_e115_p10 e343_to_e695_law e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e650_to_xv4_visit e674_to_i47_put e708_to_x04_series
 e714_to_x04_gap e715_to_v19_ctwo e724_to_f80_f23_bottom e74_to_e196_spill e84_to_e714_step f11_to_f80_f12_child i24_to_x05_three x04_to_zg_exit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v19_hbot.
Import List lin3e221_loop lin3b2_rle lin3e20_zone lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e787_stop lin3e699_guard
 lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f10_guard lin3f11_walk lin3e714_reserve
 lin3e659_bound lin3e716_iter lin3e787_seed lin3e787_visit lin3e714_train lin3f11_child lin3e696_law lin3e695_law lin3e786_fields lin3f18_sweep
 lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e730_pass lin3e786_switch lin3e668_law lin3f16_older lin3f17_row lin3e93_sweep.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter horizonX lin3e712_rest.previousGaps lastTurn
 lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom secondOut.
Definition baseH n h :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 turnsLeft (S n) h*(PK k+3)+S (q-C)*(P+3).
Definition childStopH n mode (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 forall U h a t g R Fb u m base,
  seedAt k U=(u,m,base) -> tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\ lin3e671_law.rootDate k<=u /\ u<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den base 0inf).
Definition childRootH n (rc c0:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rootFirst k C /\ 2*P+6<=rc<=3*P+7 /\
 forall U y e,
  2*P+39<=y -> S (q-C)*(P+3)+c0<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 21 (p4 (Pnx P)) K1 1 (y+rc) 3 e' /\
   den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Lemma turns_small n h : turnsLeft (S n) h<=P0K (level n).
Proof. exact (lin3zg_exit.turns_small n h). Qed.
Theorem child_stop_fourH n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n CrossFour (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Stop Ar Choice Gap U h a t g R Fb u m base Seed TD Pay.
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K7 (lin3f18_marker.last_marker k q K7 eq_refl Stop) Choice Gap Seed) as (Root & Lt & Mb & Sw).
 unfold lastRear in TD. rewrite Seed in TD.
 destruct (lin3zg_exit.four_walk n u m _ base _ K7 K4 (Nat.lt_le_incl _ _ Lt) Mb (lin3zg_exit.sweep_walk k q u _ _ K7 Root (Nat.lt_le_incl _ _ Lt) Sw) h a t g R Fb Stop Ar TD Pay) as (Eh & X).
 exact (conj Eh (conj Root (conj Lt X))).
Qed.
Theorem child_stop_two n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 4<=turnsLeft (S n) (19+4*q) ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n CrossTwo (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4 Choice Gap U h a t g R Fb u m base Seed TD Pay.
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K7 (lin3zg_exit.two_pos k q K7 eq_refl Stop) Choice Gap Seed) as (Root & Lt & Mb & Sw).
 unfold lastRear in TD. rewrite Seed in TD.
 destruct (lin3zg_exit.two_walk n u m _ base _ K7 K4 (Nat.lt_le_incl _ _ Lt) Mb (lin3zg_exit.sweep_walk k q u _ _ K7 Root (Nat.lt_le_incl _ _ Lt) Sw) h a t g R Fb Stop Ar U4 TD Pay) as (Eh & X).
 exact (conj Eh (conj Root (conj Lt X))).
Qed.
Theorem child_root_threeH n c0 :
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 32<=c0 -> rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q -> childRootH n (3*P+7) c0.
Proof.
 intros k q C P K7 C0 First L12 Ph Cq3. unfold childRootH. cbv zeta. fold k q C P. split;[exact First|]. split;[lia|].
 intros U y e Ylo Low Yhi Rw.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1. change (976<=P) in F1.
 assert (Y4:Pnx P+36<=y).
 { assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
   assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
   clear -Low E4 EP F1 C0. unfold Pnx. lia. }
 destruct (lin3i24_root.third_bottom 19 (p4 P) k U y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
   ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia) (PeanoNat.Nat.lt_le_incl _ _ K7) L12 Ph Y4 Yhi Rw) as (obj & len & e' & Run & Mg & I).
 fold C P in Mg,I.
 exists obj,len,e'. split;[exact Run|]. split;[|exact I].
 replace (y+(3*P+7)) with (y+3*P+7) by lia. exact Mg.
Qed.
Theorem child_root_twoH n c0 :
 let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> rootFirst k C -> 12<=C -> C mod 4=2 -> childRootH n (2*P+6) c0.
Proof.
 intros k C P K7 First L12 Ph. unfold childRootH. cbv zeta. fold k C P. split;[exact First|]. split;[lia|].
 intros U y e Ylo Low Yhi Rw.
 assert (L2:y+(2*P+3)+1<=limit (2*P+1)).
 { clear -Yhi. unfold limit in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3f80_f23_bottom.second_bottom 19 (p4 P) k U y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
   ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia) K7 L12 Ph Ylo L2 Rw) as (obj & len & e' & Run & Mg & I).
 fold C P in Mg,I.
 exists obj,len,e'. split;[exact Run|]. split;[|exact I].
 replace (y+(2*P+6)) with (y+(2*P+3)+3) by lia. exact Mg.
Qed.
End lin3v19_hbot.

Module lin3w37_seed.
Import lin3e35_kap lin3e718_law lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e716_turn lin3e716_iter
 lin3e257_measured lin3e504_hist lin3e669_origin lin3e696_law lin3e719_rewind lin3e787_seed lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e663_rate lin3f18_sweep.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Theorem seed_sweep_next k U u m base :
 let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r q in
 7<=k -> 0<wideMarker d r (S q) -> rootCase k (rootDate k) -> seedGap k ->
 seedAt k U=(u,m,base) ->
 rootDate k<=u /\ u<q /\ m<=P0K k /\ 0<h /\ sweepable k u m (S (S q-u)) /\
 (lin3e664_solid.intact d r (S q) h /\ permit d r (S q) /\ h<=S q /\ lin3e675_zero.fitsRow d r (S q) h /\ forced d r (S q) /\ digitOK d r (S q)).
Proof.
 intros q d r h0 K Ln Choice Gap Seed. set (C:=rootDate k).
 pose proof (seed_cases k U u m base Choice Seed) as Case.
 destruct (seed_keep k u m (PeanoNat.Nat.lt_le_incl _ _ K) Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (room_past k C (PeanoNat.Nat.lt_le_incl _ _ K) F) as Rm. pose proof (proj1 (turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) as Ts. fold q in Ts.
 destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d r in V.
 assert (Lt:u<q) by lia.
 assert (Step:forall a,wideMarker d r (S (u+a))+17<=wideMarker d r (u+a) \/ wideMarker d r (S (u+a))=0).
 { intro a. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (next_bar d r (u+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
   change (retreat 0) with 17 in Dn. lia. }
 assert (Lm:0<h0).
 { destruct (Step (q-u)) as [X|X];replace (u+(q-u)) with q in X by lia;unfold h0;lia. }
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K Lm Choice Gap Seed) as (R1 & _ & Mb & Sw). fold q in Sw.
 split;[exact R1|]. split;[exact Lt|]. split;[exact Mb|]. split;[exact Lm|].
 replace (S q-u) with (S (q-u)) by lia.
 pose proof (Ready (S (q-u))) as Kp. cbn [savedCount] in Kp.
 replace (u+S (q-u)) with (S q) in Kp by lia. replace (u+(q-u)) with q in Kp by lia. fold h0 in Kp.
 split.
 - intros a J. destruct (Nat.eq_dec a (S (q-u))) as [E|E];[|exact (Sw a ltac:(lia))].
   subst a. cbv zeta. fold d r. cbn [savedCount].
   replace (u+S (q-u)) with (S q) by lia. replace (u+(q-u)) with q by lia. fold h0.
   split;[exact Ln|]. split;[|split;[exact Kp|exact (previous_valid k q (PeanoNat.Nat.lt_le_incl _ _ K))]].
   destruct (Step (q-u)) as [X|X];replace (u+(q-u)) with q in X by lia;fold h0 in X;lia.
 - destruct Kp as (M & Fit & Fo & Di & Pe).
   split;[exact (proj1 (proj2 (usable d r q V)))|]. exact (conj Pe (conj M (conj Fit (conj Fo Di)))).
Qed.
End lin3w37_seed.
