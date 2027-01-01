(* The heights of the register before and after the contact row, and the size of the suffix behind it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_height frozen_train level_death level_number merge_fee pair_first rear_forms register_state root_date_index root_row root_turn
 row_after_cut row_prefix row_turns slot_edge size_costs size_level token_formula opening_register row_tenth.
From L3 Require Import child_enter merge_token row_table row_visit size_regular token_balance visit_contact visit_step.
Import root_date_index pair_place row_visit rear_forms register_state level_number root_row visit_contact size_level row_table row_after_cut
 row_turns pair_first.
Local Open Scope nat_scope.
Local Opaque size_level.P0K freeAtO.
(* The parent and its contact are consecutive rows at every depth. *)
Lemma first_gap k : let C:=Pnx (upperP k) in
 C=firstHeight k+3*size_level.P0K k+5 /\ 32*size_level.P0K k+72<=C.
Proof.
 unfold firstHeight,throughD,pair_start.endHeight,depthD,sizeD,child_height.z3,spanD,pair_start.next_size,pair_start.end_size,pair_first.tsize,token_balance.qHigh,upperP,Pnx,size_level.PK. lia.
Qed.
Local Transparent size_level.P0K freeAtO.
Local Opaque P0K.
Lemma p0_pow k : 1<=k -> 3*P0K k+11=23*4^k.
Proof. intro K. pose proof (root_turn.scale_level k K) as H. rewrite register_size.p4_eq in H. unfold size_level.pK in *. apply Nat2Z.inj. rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow. lia. Qed.
(* Both price recurrences become homogeneous after centering.
   Raising the level scales F by four, so the top price follows
   from a single quadratic in F. *)
Lemma centered k i : k=i+2 ->
 let T:=size_costs.PL k i in let F:=4^i in
 N.to_nat 368*F=3*P0K k+11 /\ 3*T+8+8*F=N.to_nat 736*(F*F).
Proof.
 intros K T F. pose proof (p0_pow k ltac:(lia)) as P.
 replace k with (2+i) in P at 2 by lia. rewrite Nat.pow_add_r in P. change (4^2) with 16 in P. fold F in P.
 split;[lia|]. unfold T.
 pose proof (pair_walk.pl_balance k i) as A. fold F in A. unfold PK in A. nia.
Qed.
(* The contact row of level k is its row i = k-2. From level 3 on, where the root itself is that row; level n+4 has i = 2+n. *)
Lemma row_prices k i : 1<=i -> k=i+2 ->
 let T:=size_costs.PL k i in let F:=4^i in
 368*F=3*P0K k+11 /\ 4*(2*P0K k+2)<=T /\ k<=P0K k /\
 F*PK k<=T /\ T+3<=F*(PK k+3) /\ P0K (S k)=4*P0K k+11 /\
 size_costs.PL (S k) (S i)=16*T+40+32*F /\ 256*(i-3)<=F.
Proof.
 intros I K T F.
 destruct (centered k i K) as (E & A). fold T F in E,A.
 destruct (centered (S k) (S i) ltac:(lia)) as (E' & B).
 rewrite Nat.pow_succ_r' in E',B. fold F in E',B.
 replace (4*F*(4*F)) with (16*(F*F)) in B by ring.
 assert (Rise:4<=F /\ i<=F /\ 256*(i-3)<=F).
 { split;[exact (Nat.pow_le_mono_r 4 1 i ltac:(lia) I)|]. split;[exact (Nat.lt_le_incl _ _ (Nat.pow_gt_lin_r 4 i ltac:(lia)))|].
   destruct i as [|[|[|[|i]]]];[lia..|]. pose proof (row_after_cut.pow_lin i) as Li. change (1024*(i+1)<=4*F) in Li. lia. }
 pose proof (Nat.mul_le_mono_r 4 F (PK k) (proj1 Rise)) as Four.
 clearbody F T. clear I. unfold PK in *. repeat split;[lia..|exact (proj2 (proj2 Rise))].
Qed.
Local Transparent P0K.
(* The suffix behind a contact row of size T measures between seven and eight
   times T, less seven times P0K at the lower end. *)
Definition behindRow k T N := 7*T<=N+7*P0K k /\ N<=8*T.
Definition tailWidth n := behindRow (level n) (size_costs.PL (level n) (2+n)).
(* The window of a level. The register that has read all of level n+3 has the size S v, and its size decides the suffix on which
   level n+4 starts. One window serves every kind of level. *)
Definition endWin n v : Prop :=
 let k:=level n in let T:=size_costs.PL k (2+n) in
 T+n+16<=v+P0K k /\ 2*v+11*P0K k+45<=4*T+2*n.
(* THE START OF A LEVEL. It may be regular or a line. The two differ only in the first height e of the root, which stands between 3 P0K and
   5.5 P0K below the contact row of the parent. n rows stand above the root, and the last of them makes the contact (the root itself for n=0),
   at the height h before the walk over it and f behind it. The register of the size v leaves a suffix of the size v-1. *)
Theorem window (o:bool) n v : let k:=level n in let e:=if o then exitSize n else firstHeight k in
 let C:=Pnx (upperP k) in let W:=size_costs.PL k (2+n) in let h:=farE k e n in let f:=farX k e n in endWin n v ->
 (e+n+8<=C /\ C+10<=2*e) /\ (e<=h /\ 13*P0K k+62<=h /\ h+23<=v) /\ v+17<=f<=2*v /\ (2*W+8<=v+f /\ v+f+7<=Pnx W) /\
 forall x,v+f+Pnx W+1<=x<=v+f+Pnx W+6 -> tailWidth n x.
Proof.
 intros k e C W h f Win. assert (K:k=n+4) by (unfold k,level;lia).
 assert (First:e+3*P0K k+5<=C /\ 2*C<=2*e+11*P0K k+19 /\ 32*P0K k+72<=C).
 { destruct (first_gap k) as (E & Big). fold C in E,Big. pose proof (line_sizes n) as L. cbv zeta in L. fold k in L. unfold e. destruct o;[unfold C,Pnx in *;lia|lia]. }
 clearbody e. pose proof (row_floor k n : C<=W) as LP. destruct (row_prices k (2+n) ltac:(lia) ltac:(lia)) as (_ & _ & Few & _).
 destruct (farE_balance k e n ltac:(lia)) as (Le & H & F & _). change (h+C=e+W+n) in H. change (f=h+W+4) in F. change (e<=h) in Le.
 unfold endWin in Win. cbv zeta in Win. fold k W in Win. unfold tailWidth,behindRow. fold k W. clearbody h f C W. unfold Pnx. clear - K Win LP Few Le H F First. repeat split;intros;lia.
Qed.
(* A regular start on a suffix of size v. The gap pays for every visit up to the contact. *)
Definition entrance n v src := let k:=level n in let e:=firstHeight k in endWin n (S v) /\ exists j gd,
 (Z.of_nat gd<=p4 (farX k e n-3))%Z /\ visit_contact.room_after n gd (3*p4 (farE k e n+3))%Z /\ src=level_death.DthAt (S n) false gd (right_at j v).
(* A register that leaves the contact row can pay for the suffix behind it, and its size comes into the window. For n = 0 the
   level before is level 3, where the root is the contact row. *)
Lemma end_facts n p y : let k:=pred (level n) in let T:=size_costs.PL k (S n) in
 behindRow k T p -> 9*T+4*P0K k+40<=y<=20*T+26 ->
 frozen_train.trainRoom (PEof (Pnx T)) p /\ forall v,y+p+3<=S v<=y+p+5 -> endWin n v.
Proof.
 intros k T Range Y. assert (K:k=S n+2) by (unfold k,level;lia).
 unfold behindRow in Range.
 destruct (row_prices k (S n) ltac:(lia) K) as (F & HT & Hz & _ & _ & P & Next & Few). fold T in HT,Next.
 assert (Big:487<=size_level.P0K k) by (pose proof (Nat.pow_le_mono_r 4 1 (S n) ltac:(lia) ltac:(lia) : 4<=4^S n);lia).
 unfold frozen_train.trainRoom,endWin,PEof,Pnx. cbv zeta.
 change (level n) with (S k). change (2+n) with (S (S n)).
 split;[repeat split;lia|intros v V;split;lia].
Qed.
Local Notation rowGap := row_turns.rowGap.
Local Opaque rowPrice returnFields.
Lemma lift_le n : forall P, P<=row_after_cut.liftP n P.
Proof.
 induction n as [|n IH];intro P;cbn [row_after_cut.liftP];[lia|]. specialize (IH (Pnx P)). unfold Pnx in *. lia.
Qed.
(* A call sends up at most the gap that the call before it left, and one price. *)
Import row_turns row_prefix slot_edge merge_fee.
Lemma sent_below d r h : fourCalls d r (localDate (S h)) ->
 (rowSend d r h<=Z.of_N (rowGap d r h)+p4 (dP d))%Z.
Proof.
 intro Calls. pose proof (root_last_turn.plain_size _ _ (proj1 (proj1 Calls))) as R. destruct (call_value _ _ _ Calls) as (_ & U). set (P:=dP d) in *.
 destruct (price_cap _ _ _ (shorter _ _ _ (localDate (S h)) (proj1 Calls) ltac:(lia))) as (A0 & A1).
 destruct (price_cap _ _ _ (shorter _ _ _ (S (localDate (S h))) (proj1 Calls) ltac:(lia))) as (B0 & B1). fold P in A1,B1.
 pose proof (proj2 (visit_step.saved_bounds P (rowGap d r h) _ _ R A0 B0 B1)) as G.
 pose proof (child_scale P) as V.
 destruct R as (C & _ & D). pose proof (proj1 C).
 pose proof (row_constants.p4_lin (2*S P+2) ltac:(lia)) as X.
 pose proof (child_behind_parent.child_price (2*P+3) (hitValue P (rowPrice d r (localDate (S h)+3)) (Z.of_N (feeAt d r (localDate (S h)))))) as Y. cbv zeta in Y. rewrite (proj1 V) in Y.
 unfold rowSend,sentAt,savedAt,merge_fee.further. fold P. unfold bill in *.
 set (X4:=register_size.p4 (2*S P+2)) in *. pose proof (Z.mul_nonneg_nonneg X4 (44*X4-15*hitValue P (rowPrice d r (localDate (S h)+3)) (Z.of_N (feeAt d r (localDate (S h))))-1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma lift_price k M : row_after_cut.liftP M (Pnx (upperP k))=size_costs.PL k (2+M).
Proof.
 change (Pnx (upperP k)) with (size_costs.PL k 2). generalize 2.
 induction M as [|M IH];intro j.
 - rewrite Nat.add_0_r. reflexivity.
 - rewrite Nat.add_succ_r. exact (IH (S j)).
Qed.
Lemma cnt_closed m :
 46*4^(m+2)<=6*cntA m false+3*m+22 /\ 6*cntA m false+3*m+19<=46*4^(m+2).
Proof.
 pose proof (cnt_half m) as H. pose proof (register_size.Lp_Z m) as L.
 replace (p4 (S m))%Z with (Z.of_nat (4^S m)) in L by (rewrite Nat2Z.inj_pow;reflexivity).
 replace (m+2) with (S (S m)) by lia. change (4^S (S m)) with (4*4^S m).
 pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia.
Qed.
Local Opaque rootDateO.
