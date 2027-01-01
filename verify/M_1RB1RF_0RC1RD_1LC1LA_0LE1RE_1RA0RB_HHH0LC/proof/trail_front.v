(* From where a register comes to a trail decides on which front it leaves it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require slot_two_words pair_turn.
From L3 Require Import row_gaps level_wake margin_law row_visit size_regular stop_price.
Import ListNotations.
Import slot_two_words size_level size_regular token_formula token_window pair_turn trail_broad margin_range row_after_cut register_state row_visit
 reading_table machine_rules level_death trail_end stop_pairs frozen_train level_kind pair_three pinch_register register_round train_left train_step.
Local Open Scope nat_scope.
(* Any consecutive markers followed by the closing gap, on F1 or FE. *)
Lemma lead_fits k i n j u w fr c : let l:=marksOf (map (mark k i) (seq j u)++[L6K k]) in
 3<=k -> 2<=j -> j+u<=n+2 -> expOK i (n+1) -> (capK k<=tokJ k i (n+1))%Z -> fr<>FV ->
 readable (PK k) w (fr,c) l /\ exitOf l (fr,c)=(fr,2).
Proof.
 intros l K J B X T N. destruct (last_gap k K) as (D & R).
 assert (Fit:Forall (ranged (regSize (PK k) w)) (map (mark k i) (seq j u)++[L6K k])).
 { refine (Forall_impl _ (fun g=>ranged_up (PK k) _ g (Nat.le_max_l _ _)) _). apply Forall_app.
   exact (conj (trail_broad.markers_paid k i n j u K J B X T) (Forall_cons _ D (Forall_nil _))). }
 destruct (marks_head (PK k) _ w fr c N Fit) as (F & E). split;[exact F|]. unfold l. rewrite E,margin_law.endRes_snoc,R. reflexivity.
Qed.
(* the sweep and the first units behind a met pinch, whatever the pairs have left *)
(* the last pair, the new register, the dead word, the first unit and the marks *)
Theorem pinch_start m R src :
 let k:=S m+2 in
 Nat.even m=false -> leftCountO false m=2 ->
 tailAt false m (Lres m) R src ->
 exists dst,src -[tm]->+ dst /\
  metS m (stands (PK k) 1 FE (2*PK k+P0K k+15) 2) R dst.
Proof.
 intros k Ew Two Start. unfold tailAt in Start. change (S m+2) with k in Start.
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ew;reflexivity).
 assert (K:3<=k) by (unfold k;lia).
 destruct (large_scale k K) as (Big & Y0 & Y1). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Ea:trailEnd false m=listEnd k-1).
 { pose proof (list_count false m) as Z. change (S m+2) with k in Z. unfold trailEnd. rewrite Two. lia. }
 rewrite Ea,(list_read.left_end k _ 2) in Start by (pose proof (list_read.list_long k K);lia). pose proof (trail_turn.TrS_four k _ _ _ _ _ _ Start) as N5. unfold tailSeedO in Start. rewrite Ew,Two in Start. change (2*2-1+1) with 4 in Start.
 destruct (last_crossing m Ew) as (Z & Gb).
 change (S m+2) with k in Z,Gb.
 destruct (level_kind.zero_to_start m 4 (L6K k) R src O) as (gz & h & b0 & mid & Gz & (Db1 & Db2) & Dr & Run0 & Met);
   [exact Z|exact Start|].
 change (S m+2) with k in Gz,Db1,Db2,Met. replace (listEnd k-1-2) with (listEnd k-3) in Met by lia.
 destruct (Gb gz Gz) as (Gb1 & Gb2).
 destruct (pair_cap m Ew) as (X5 & T5). change (S m+2) with k in X5,T5. set (i:=listEnd k-3) in *.
 assert (P0:128<=PK k /\ (256<=p4 (PK k))%Z) by (clear - Big PKe Y0 Y1;lia). destruct P0 as (P128 & P256).
 destruct (trail_broad.last_gap k K) as (D6 & R6).
 (* the dead word, the first marker of the unit, its train and the marks *)
 refine (met_step _ m _ _ _ R _ _ Run0 Met _).
 intros s0 Ms.
 destruct (train_step.train_step margin_rate.entry (PK k) K1 1 (PK k+3) _ _ (P0K k+2) Short h KV 1 (3+(PK k+3+(P0K k+2))) (register_residue.rN (N.of_nat h)) ltac:(discriminate) P256 ltac:(discriminate) ltac:(clear - PKe;lia)
   Ms ltac:(clear - Y0 Db1 Db2;lia) eq_refl) as (d0 & E0 & D0 & _).
 rewrite Dr in D0. set (q0:=3+(PK k+3+(P0K k+2))) in *.
 apply (stand (PK k) 128 (PK k) 1 FV (2+(PK k+3+(P0K k+2))) 1 d0 ltac:(lia) ltac:(clear - Big PKe;lia) (le_n _)) in D0.
 (* the first marker of the unit, its train and the marks are a list *)
 set (gs:=map (mark k i) (seq 2 4)++[L6K k]). set (l:=slot_two_words.Mark (L6K k)::Trn (PK k) (N.of_nat gz)::marksOf gs). set (w:=2+(PK k+3+(P0K k+2))) in *.
 destruct (lead_fits k i 4 2 4 (w+1+(PK k+2)) FE (register_residue.rN (N.of_nat gz)) K ltac:(clear;lia) ltac:(clear;lia) X5 T5 ltac:(discriminate)) as (Fit & Ex).
 assert (Cl:cellsOf l=PK k+8) by (change (cellsOf l) with (1+(PK k+2+5));clear;lia). assert (Wl:wordsOf l=0) by reflexivity.
 assert (View:tapeOf l R=train_left.train Long (S (PK k)) gz (level_kind.remaining_side k i 4 (L6K k) R)).
 { change (tapeOf l) with (fun T=>trailR [L6K k] (tapeA (PK k) (Some (N.of_nat gz)) (tapeOf (marksOf gs) T))). cbv beta.
   cbn [tapeA]. rewrite tapeOf_marks,Nat2N.id. cbn [row_gaps.trailR]. replace (N.to_nat (L6K k)) with (6*Lp (PK k)) by (rewrite register_jump.LpN_eq;clear;lia). reflexivity. }
 refine (reading_step.reads_then _ _ _ _ _ _ _ E0 _). fold i. rewrite <-View.
 destruct (read_list (PK k) P128 1 l R (le_n _) w FV 1 d0) as (ob & len & d3 & E3 & Eq & fr & c & y & Ey & Y & D3);[clear;unfold w;lia| |exact D0|].
 { pose proof (fun v g=>ranged_up (PK k) (regSize (PK k) v) g (Nat.le_max_l _ _)) as Up. split;[|split;[|exact Fit]].
   - split;[exact (Up w _ D6)|intros _;clear;lia].
   - cbn [behind objCells markFront markRes]. rewrite R6. split;[pose proof (Nat.le_max_l (PK k) (roomOf (w+1)));unfold regSize;lia|]. split;[right;split;reflexivity|]. exact (Up _ _ (conj Gb1 Gb2)). }
 rewrite Cl,Wl in Y. replace y with (2*PK k+P0K k+15) in D3 by (clear - PKe Y;unfold w in Y;lia).
 change (exitOf l (FV,1)) with (exitOf (marksOf gs) (FE,register_residue.rN (N.of_nat gz))) in Ey. unfold gs in Ey. rewrite Ex in Ey. injection Ey as <- <-.
 exists ob,len,d3. exact (conj E3 (conj Eq D3)).
Qed.
(* With a single pair left, the child, the fold and the line arrive at the
   same list of gaps (wake_join, EB_join). Only the subsequent machine step uses parity. *)
Lemma single_tail o m R c :
 let k:=S m+2 in leftCountO o m=1 -> tailAt o m (Lres m) R c ->
 level_wake.listOver m (map (mark k (listEnd k-2)) (seq 3 (tailSeedO o m))++[L6K k]) R c.
Proof.
 intros k One Start.
 assert (Z:trailEnd o m=size_level.listEnd k).
 { pose proof (list_count o m) as H. change (S m+2) with k in H. unfold trailEnd. rewrite One. lia. }
 unfold tailAt in Start. change (S m+2) with k in Start. rewrite Z,Nat.add_1_r in Start. exact (proj2 (proj2 (proj2 Start))).
Qed.
(* The two folds open in the same way for any suffix of the trail. *)
Theorem fold_start o m : let k:=S m+2 in Nat.even m=true -> trail_end.leftCountO o m=1 -> forall R src,
  tailAt o m (Lres m) R src ->
  exists dst,src -[tm]->+ dst /\ metS m (stands (PK k) 1 F1 (PK k+7) 2) R dst.
Proof.
 intros k Ew One R src Start.
 destruct (level_wake.wake_join m _ _ src (single_tail o m R src One Start)) as (U & t & G & Rp & Count & Wake).
 replace (trail_end.tailSeedO o m) with 2 in Wake by (unfold trail_end.tailSeedO;rewrite Ew,One;reflexivity).
 (* the register reads the markers in front of the trail *)
 destruct (level_kind.init_margin m Ew) as (b & At). pose proof (last_mark m 1 ltac:(lia)) as Last. cbv zeta in Last. rewrite Ew in Last. destruct Last as (X & _ & T).
 assert (K:3<=k) by (unfold k;lia). pose proof (proj1 (trail_broad.large_scale k K)) as Big. assert (PKe:PK k=2*P0K k+2) by reflexivity.
 set (gs:=map (trail_broad.mark k (listEnd k-2)) (seq 3 2)++[size_regular.L6K k]).
 destruct (lead_fits k (listEnd k-2) 3 3 2 (PK k+4) F1 b K ltac:(lia) ltac:(lia) X T ltac:(discriminate)) as (Fit & Ex).
 refine (met_step _ m (eq (level_wake.sEA m)) _ _ R _ _ Wake (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj eq_refl (conj Rp (conj eq_refl (meter_start (startCap m) _ _ _ t Rp ltac:(pose proof (level_kind.wake_cap m);unfold span;lia))))))))) _).
 intros s0 <-. fold gs. rewrite <-tapeOf_marks.
 destruct (read_list (PK k) ltac:(lia) 1 (marksOf gs) R (le_n _) (PK k+4) F1 b (level_wake.sEA m) ltac:(lia) Fit) as (ob & len & d & Read & Eq & fr & c & y & Ey & Y & Front);
   [exact (stand (PK k) 128 (PK k) 1 F1 (PK k+4) b _ ltac:(lia) ltac:(lia) (le_n _) At)|].
 unfold gs in Ey. rewrite Ex in Ey. injection Ey as <- <-. rewrite cellsOf_marks,wordsOf_marks in Y. change (length gs) with 3 in Y. replace y with (PK k+7) in Front by lia.
 exists ob,len,d. exact (conj Read (conj Eq Front)).
Qed.
