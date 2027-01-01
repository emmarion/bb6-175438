(* A register crosses the pairs of a circuit: two crossings and one merge, three pairs in a row. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require trail_turn child_of_merge line_descent list_read machine_rules merge_fee pair_first pair_placed register_jump register_state row_gaps
 size_costs size_level sweep_tape token_formula token_window train_left visit_landing word_value pair_turn.
From L3 Require Import row_ascent merge_token row_visit size_regular token_balance.
Import ListNotations.
Import machine_rules sweep_tape token_window token_formula row_gaps merge_token pair_turn size_level list_read register_state pair_place
 token_balance pair_placed line_descent visit_landing row_visit register_jump train_left pair_first child_of_merge merge_fee.
Local Open Scope nat_scope.
Theorem place_under ka a t G l r :
 3<=ka -> list_read.fits ka (a+4) -> 2*t<a -> enables ka (a+2) t -> sufficient ka G ->
 let i:=a+2 in let w:=hold (PK ka) G (remT ka i (2+t)) in
 (p4 (PK ka)<=Z.of_N w)%Z /\ (Z.of_N w<=Z.of_N G)%Z /\
 row_visit.ready (ls (residual ka (a+2) 2 l) (btoks (stripe ka a t))) ([S0]^^(N.to_nat G) *> r) -[tm]->+
 placed ka i (S t) l w r.
Proof.
 intros H F0 L (I & Tok) A i w.
 destruct (lower_exact ka i t G H I A) as (W & V). fold w in W,V.
 fold i in I,Tok. pose proof (token_window.capK_big ka H). pose proof (four_pos (PK ka)).
 destruct (trail_turn.trail_cross ka H a t G l r F0 L (conj I Tok) ltac:(unfold sufficient in A;pose proof (LpN_lin (PK ka));lia)) as (c & D & P).
 split;[unfold sufficient in A;lia|]. split;[lia|].
 exact (progress_trans _ _ _ _ P (place_reading ka i t l G r w c H D V)).
Qed.
(* The end of a walk leaves its last cells as the gap. *)
Lemma returned_ready ka a t l G r : returned ka a t l G r=
 row_visit.ready (ls l (btoks (stripe ka a t))) ([S0]^^(N.to_nat G) *> r).
Proof. unfold returned. rewrite (walkS_chr _ _ _ _ (N.to_nat G)),row_visit.ready_zeros by lia. reflexivity. Qed.
(* A placed row walks up to its last contact, and that one merges. *)
Theorem merge_placed ka a t w l r :
 3<=ka -> list_read.fits ka (a+4) -> 2*t<a -> pair_place.mergeFull ka (a+2) t ->
 let i:=a+2 in let j:=2+t in
 exists C, merges (PK ka) (remT ka i j) C /\
 placed ka a t (residual ka (a+2) 2 l) w r -[tm]->+ C (ls l (btoks (stripe ka i t))) (train Long (PK ka) (N.to_nat w) r).
Proof.
 intros K F0 L0 M i j. pose proof (full_enabled ka i t K M) as E. pose proof (full_band ka i j K (proj1 M) (proj2 M)) as B.
 destruct (trail_turn.trail_cross ka K a t (6*LpN (PK ka)) l (train Long (PK ka) (N.to_nat w) r) F0 L0 E (N.le_refl _)) as (x & (X0 & D & C & ->) & P).
 exists D. split;[exact (merge_full.full_merge (PK ka) (remT ka i j) D (size_costs.regP ka ltac:(lia)) X0 C B)|].
 unfold placed. rewrite (walkS_chr _ _ _ _ (N.to_nat (6*LpN (PK ka)))),row_visit.ready_zeros by lia. exact P.
Qed.
Definition origin (irr:bool) := if irr then 1 else 0.
Definition firstIndex (irr:bool) k := 2*k+origin irr.
(* Both kinds of stop expose a gap g and the same last token.
   A placed train is part of the suffix. *)
Import merge_token size_level train_left list_read.
Definition slot m irr k t g l r c :=
 let ka:=S m+2 in let i:=firstIndex irr k-2 in
 (capK ka<=tokJ ka i (1+t))%Z /\
 c=walkS (leftFrom ka (firstIndex irr k) l) (blocks ka i t) (g+2) r.
Definition placed_slot m irr k t w l r :=
 let p:=PK (S m+2) in
 slot m irr k t (6*LpN p) l (train Long p (N.to_nat w) r).
Lemma index_next irr k : firstIndex irr (S k)=firstIndex irr k+2.
Proof. unfold firstIndex. lia. Qed.
(* On both origins the list ends with the last gap that fits. *)
Lemma list_count irr m : cntA m irr+origin irr=S (listEnd (S m+2)).
Proof. pose proof (list_read.list_long (S m+2) ltac:(lia)). unfold cntA,origin. destruct irr;lia. Qed.
Lemma list_length irr m : let ka:=S m+2 in
 pK ka=(4*Z.of_nat (cntA m irr+origin irr)+2*Z.of_nat ka+(if Nat.even m then 5 else 3))%Z.
Proof.
 intro ka. rewrite list_count. pose proof (list_read.strip_length ka ltac:(unfold ka;lia)) as H. fold ka.
 unfold ka in H at 4. rewrite list_read.even_level in H.
 unfold pK. destruct (Nat.even m);cbn [negb] in H;lia.
Qed.
Lemma list_fits irr m i : i<cntA m irr+origin irr -> list_read.fits (S m+2) i.
Proof.
 rewrite list_count. intro H. exact (proj2 (list_read.fits_iff (S m+2) i ltac:(lia)) (proj1 (Nat.lt_succ_r _ _) H)).
Qed.
Definition relayIndex irr k i := i+16=firstIndex irr k.
(* The margin of the last merge pays for the whole turn. *)
Lemma margin_pays ka i t : 4*t+8<=i -> margin ka i t -> pair_place.gates ka i t.
Proof.
 intros L M. unfold margin,smallIndex in M. assert (E:expOK i (2+t)) by (unfold expOK;lia).
 split;[exact E|]. apply regular_index;[unfold expOK in *;lia|unfold smallIndex;lia].
Qed.
Lemma pK_wide k : 3<=k -> (160*Z.of_nat k<=size_level.pK k)%Z.
Proof.
 intro K. pose proof (size_level.uK_l k ltac:(lia)) as Y. rewrite size_level.pK_l. destruct (word_value.line_below 21 1 3 k ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) K) as [_ E]. lia.
Qed.
(* The overflow exposes the returned tape even if the next crossing
   fails. If it succeeds, the next placement keeps exactly that rear. *)
Theorem through_slots ka i t W l r z :
 3<=ka -> list_read.fits ka (i+6) -> 2*t<i -> pair_place.mergeFull ka (i+2) t ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_N W)%Z ->
 let b:=remT ka (i+2) (2+t) in let g:=wordGap (PK ka) W b in
 let w:=train_cost (PK ka) b (remT ka (i+4) (2+t)) in let R:=row_visit.tapeB (PK ka) (Some g) r in
 let L:=residual ka (i+4) 2 l in let src:=placed ka i t (residual ka (i+2) 2 L) W r in
 (childRoom (PK ka) g /\ p4 z<=2*thirdGap (PK ka) g)%Z /\
 src -[tm]->+ returned ka (i+2) t L (middleFee (PK ka) b) R /\
 (enables ka (i+4) t -> (p4 (PK ka)<=Z.of_N w)%Z /\ src -[tm]->+ placed ka (i+4) (S t) l w R).
Proof.
 intros K F0 L0 E U V b g w R L src. assert (Fit:forall a,a<=i+6 -> list_read.fits ka a) by (intros a I;unfold list_read.fits in *;lia).
 pose proof (compare_p4 (PK ka) z ltac:(unfold sizeM,PEof in U;clear - U;lia)) as A. pose proof (four_pos z).
 destruct (ample_guard ka (i+2) t W z K (full_band ka _ _ K (proj1 E) (proj2 E)) U V) as (O & B).
 destruct (merge_placed ka i t W L r K (Fit (i+4) ltac:(lia)) L0 E) as (D & M & P).
 pose proof (row_merge.overflow (PK ka) b D W L (stripe ka (i+2) t) r M O) as Q.
 pose proof (progress_trans _ _ _ _ P Q) as Run.
 pose proof (carry_funds ka b K
   (rem_nonneg ka (i+2) (2+t) K (proj1 E))) as F.
 split;[exact (gap_child ka z g K U B)|]. split;[exact Run|]. intro T.
 replace (i+4) with (i+2+2) in T by lia.
 destruct (place_under ka (i+2) t _ l R K (Fit (i+2+4) ltac:(lia)) ltac:(lia) T F) as (Up & _ & Step). rewrite <-returned_ready in Step.
 replace (i+2+2) with (i+4) in Up,Step by lia.
 exact (conj Up (progress_trans _ _ _ _ Run Step)).
Qed.
Definition placed_ascent ka i t W l r z :=
 let g:=wordGap (PK ka) W (remT ka (i+2) (2+t)) in let w:=cycleGap ka i (1+t) in
 let L:=residual ka (i+2) 2 (residual ka (i+4) 2 (residual ka (i+6) 2 l)) in
 let x:=remT ka (i+6) (2+S t) in let y:=hitValue (PK ka) x (Z.of_N w) in
 (0<y /\ 15*y<44*p4 (sizeM ka))%Z /\
 (p4 z<=2*thirdGap (PK ka) g)%Z /\ exists c,placed ka i t L W r -[tm]->+ c /\
 brings (upperP ka) (further (PK ka) x w g) (Z.to_N (token (PK ka) x w)) (ls l (btoks (stripe ka (i+6) (S t)))) r c.
(* The last merge certifies the contacts before it and the child, including at t=0. *)
Theorem three_pairs ka i t W l r z :
 3<=ka -> list_read.fits ka (i+8) -> 2*t<i ->
 pair_place.mergeFull ka (i+6) (S t) ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_N W)%Z ->
 placed_ascent ka i t W l r z.
Proof.
 intros K F0 L0 D U V.
 destruct (full_before ka (i+2) t K ltac:(unfold expOK;lia) ltac:(replace (i+2+4) with (i+6) by lia;exact D)) as (B & C). apply paid_full in B.
 replace (i+2+2) with (i+4) in C by lia. assert (Fit:forall a,a<=i+8 -> list_read.fits ka a) by (intros a I;unfold list_read.fits in *;lia). set (g:=wordGap (PK ka) W (remT ka (i+2) (2+t))).
 set (w:=cycleGap ka i (1+t)).
 destruct (through_slots ka i t W (residual ka (i+6) 2 l) r z K (Fit (i+6) ltac:(lia)) L0 B U V) as ((Fund & Bound) & _ & Next).
 destruct (Next C) as (A & P). change (train_cost _ _ _) with w in A,P.
 replace (i+6) with (i+4+2) in D by lia.
 destruct (merge_placed ka (i+4) (S t) w l (row_visit.tapeB (PK ka) (Some g) r) K (Fit (i+4+4) ltac:(lia)) ltac:(lia) D) as (Con & M & Q).
 replace (i+4+2) with (i+6) in D,M,Q by lia.
 (* The last merge supplies the bounds of the child law, at the opening and at every later date. *)
 destruct (child_of_merge.wide_test ka i (1+t) K ltac:(lia) ltac:(unfold pair_turn.expOK;lia) (proj2 D)) as (Low & Top). change (S (S (1+t))) with (2+S t) in Low,Top.
 assert (P5:13<=PK ka) by (pose proof (proj1 (size_costs.regP ka K));lia). pose proof (row_constants.p4_lin (PK ka) ltac:(lia)).
 destruct (merged_child (PK ka) _ w Con P5 M ltac:(unfold PEof;lia) Low Top g (ls l (btoks (stripe ka (i+6) (S t)))) r Fund) as (c & Up & Child).
 split;[rewrite (proj2 (width_eq ka));lia|]. split;[exact Bound|]. exists c. split;[|exact Child].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Up)).
Qed.
