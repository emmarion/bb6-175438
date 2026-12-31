(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e115_to_e211_gate e121_to_e202_path e137_to_e293_walk
 landing e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e360_to_e496_extra
 lin3e509_window lin3e134_tok e83_to_e105_model e89_to_e493_accept e89_to_e701_range r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e221_cross.
Import lin3r_rules lin3r_round lin3e212_merge lin3e92_crossz lin3e83_law lin3e9_inv lin3e221_blocks lin3e484_pre lin3e494_follow lin3e448_cross
 lin3e35_wok lin3e115_entry lin3e89_tokj lin3e35_kap lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The largest token index controls the entire crossing. *)
Definition open_at ka i t :=
 lin3e78_old.fits ka (i+2) /\ lin3e509_window.window_at ka i (2+t) /\ (capK ka<=tokJ ka i (2+t))%Z.
Definition merge_at ka i t := open_at ka i t /\ bandR ka i (2+t)=true.
Definition full_at ka i t := open_at ka i t /\ lin3e220_merge.wide_band ka i (2+t).
Lemma merge_full ka i t : merge_at ka i t -> full_at ka i t.
Proof. intros (E & B). exact (conj E (lin3e220_merge.band_wide _ _ _ B)). Qed.
Lemma early_merge ka i t :
 3<=ka -> 2*(2+t)+2<=i<=12*ka -> 5*(2+t)<=2*i+1 -> merge_at ka i t.
Proof.
 intros K I J. destruct (lin3e480_prices.linear_price ka i (2+t) K ltac:(lia) (proj2 I)
   ltac:(unfold lin3e134_tok.expZ;lia)) as (C & B).
 exact (conj (conj (lin3e78_old.early_fits ka (i+2) ltac:(lia) ltac:(lia)) (conj (or_intror (conj (proj1 I) J)) C)) B).
Qed.
Lemma late_cross ka i t : lin3e78_old.fits ka (i+2) -> enables ka i t -> open_at ka i t.
Proof. intros F (V & C). exact (conj F (conj (or_introl V) C)). Qed.
Lemma late_full ka i t : lin3e78_old.fits ka (i+2) -> lin3e223_cycle.mergeFull ka i t -> full_at ka i t.
Proof. intros F (E & B). exact (conj (late_cross _ _ _ F E) B). Qed.
Theorem cross_ready ka i t l G r :
 3<=ka -> open_at ka (i+2) t -> (32*N.of_nat (PK ka)+30<=G)%N ->
 exists c, arrives ka (i+2) t G l r c /\
 lin3e13_turn.ready (ls (residual ka (i+2) 2 l) (btoks (blocks ka i t))) ([S0]^^(N.to_nat G) *> r) -[tm]->+ c.
Proof.
 intros K (F & V & C) B.
 assert (I:2*(2+t)<=i+2) by (unfold lin3e509_window.window_at,valOK,hK in V;destruct (Nat.odd ka);lia).
 pose proof (lin3e115_e2.tok1_ge ka i ltac:(lia) ltac:(unfold lin3e78_old.fits in *;lia)) as A.
 apply follow_blocks;[lia|exact I|lia| |exact B|].
 - intros j H.
   assert (B0:(capK ka<=tokJ ka (i+2) j)%Z).
   { pose proof (tokJ_anti ka (i+2) j (2+t) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
   split;[exact B0|].
   refine (lin3e509_window.lower_window ka (i+2) j ltac:(lia) (proj1 H) _ B0).
   unfold lin3e509_window.window_at,valOK in V |- *. lia.
 - intros v. apply wipe_at;[lia|unfold lin3e78_old.fits in *;lia|apply pay_first;lia].
Qed.
Theorem cross_walk ka i t l G r :
 3<=ka -> open_at ka (i+2) t -> (32*N.of_nat (PK ka)+30<=G)%N ->
 exists c, arrives ka (i+2) t G l r c /\
 walkS (residual ka (i+2) 2 l) (blocks ka i t) (G+2) r -[tm]->+ c.
Proof.
 rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)),lin3e13_turn.ready_zeros. apply cross_ready.
Qed.
End lin3e221_cross.

Module lin3e227_place.
Import lin3r_rules lin3r_round lin3e92_inv lin3e9_inv lin3e494_front lin3e221_cross lin3e221_place lin3e35_kap lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma open_exp ka i t : open_at ka i t -> expOK i (2+t).
Proof. intros (_ & I & _). unfold lin3e509_window.window_at,lin3e92_crossz.valOK in I. unfold expOK. lia. Qed.
Theorem place_under ka a t X l r :
 3<=ka -> open_at ka (a+2) t -> sufficient ka X ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (4^Z.of_nat (PK ka)<=Z.of_nat w)%Z /\ (Z.of_nat w<=Z.of_N X)%Z /\
 lin3e13_turn.ready (ls (residual ka (a+2) 2 l) (btoks (stripe ka a t))) ([S0]^^(N.to_nat (X-2)) *> r) -[tm]->+
 placed ka i (S t) l w r.
Proof.
 intros H O A i w. pose proof (open_exp _ _ _ O) as I.
 destruct (lower_exact ka i t X H I A) as (W & V). fold w in W,V.
 pose proof (proj2 (proj2 O)) as Tok. fold i in Tok. pose proof (lin3e92_crossz.capK_big ka H).
 destruct (cross_ready ka a t l (X-2) r H O ltac:(unfold sufficient in A;pose proof (LpN_lin (PK ka));lia)) as (c & D & P).
 split;[exact W|]. split;[lia|].
 exact (progress_trans _ _ _ _ P (place_reading ka i t l (X-2) r w c H I D ltac:(unfold sufficient in A;lia))).
Qed.
(* The end of a walk leaves its last cells as the gap. *)
Lemma returned_ready ka a t l m r : returned ka a t l m r=
 lin3e13_turn.ready (ls l (btoks (stripe ka a t))) ([S0]^^(N.to_nat (N.of_nat (5+m)-2)) *> r).
Proof.
 replace (N.to_nat (N.of_nat (5+m)-2)) with (3+m) by lia. unfold returned. rewrite (lin3e212_merge.walkS_chr _ _ _ _ (3+m)) by lia.
 rewrite lin3e13_turn.ready_zeros. reflexivity.
Qed.
End lin3e227_place.

Module lin3e368_carry.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e220_merge lin3e494_front lin3e221_cross lin3e448_cross lin3d25_train lin3d28_dd
 lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma arrive_placed ka a t w l r :
 3<=ka -> open_at ka (a+2) t ->
 let i:=a+2 in exists c, before_merge ka i t w l r c /\
 placed ka a t (residual ka (a+2) 2 l) w r -[tm]->+ c.
Proof.
 intros K E i. pose proof (six_wide (PK ka) ltac:(unfold PK;lia)) as L.
 destruct (cross_walk ka a t l (6*LpN (PK ka)) (train Long (PK ka) w r)
   K E ltac:(clear - L;lia)) as (c & Data & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P by (rewrite LpN_eq;lia).
 exists c. exact (conj Data P).
Qed.
Theorem merge_placed ka a t w l r :
 3<=ka -> full_at ka (a+2) t -> (4^Z.of_nat (PK ka)<=Z.of_nat w)%Z ->
 let i:=a+2 in let j:=2+t in
 exists rho m c, paidM ka i j rho m c /\
 placed ka a t (residual ka (a+2) 2 l) w r -[tm]->+ mergedM ka l (stripe ka i t) w r rho m c.
Proof.
 intros K (E & B) W i j.
 destruct (arrive_placed ka a t w l r K E) as (x & (Y & s & k & G & C & ->) & P).
 destruct (merge_any ka i j l (stripe ka i t) w r _ _ _ ltac:(lia) B W C) as (rho & m & c & M & Run).
 exists rho,m,c. exact (conj M (progress_evstep_trans _ _ _ _ P Run)).
Qed.
End lin3e368_carry.

Module lin3e368_origin.
Import lin3e137_cnt lin3e92_crossz lin3e83_law.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition origin (irr:bool) := if irr then 1 else 0.
Definition firstIndex (irr:bool) k := 2*k+origin irr.
(* Both kinds of stop expose a gap g and the same last token.
   A placed train is part of the suffix. *)
Import lin3e212_merge lin3e221_blocks lin3e35_kap lin3k_phi lin3d25_train lin3d28_dd lin3e451_pairs.
Definition slot m irr k t g l r c :=
 let ka:=S m+2 in let i:=firstIndex irr k-2 in
 (capK ka<=tokJ ka i (1+t))%Z /\
 c=walkS (leftFrom ka (firstIndex irr k) l) (blocks ka i t) (N.of_nat (g+2)) r.
Definition placed_slot m irr k t w l r :=
 let p:=PK (S m+2) in
 slot m irr k t (6*Lp p) l (train Long p w r).
Lemma index_next irr k : firstIndex irr (S k)=firstIndex irr k+2.
Proof. unfold firstIndex. lia. Qed.
(* On both origins the list ends with the last gap that fits. *)
Lemma list_count irr m : cntA m irr+origin irr=S (listEnd (S m+2)).
Proof. pose proof (lin3e78_old.list_long (S m+2) ltac:(lia)). unfold cntA,origin. destruct irr;lia. Qed.
Lemma list_length irr m : let ka:=S m+2 in
 pK ka=(4*Z.of_nat (cntA m irr+origin irr)+2*Z.of_nat ka+(if Nat.even m then 5 else 3))%Z.
Proof.
 intro ka. rewrite list_count. pose proof (lin3e78_old.strip_length ka ltac:(unfold ka;lia)) as H. fold ka.
 unfold ka in H at 4. rewrite lin3e78_old.even_level in H.
 unfold pK. destruct (Nat.even m);cbn [negb] in H;lia.
Qed.
Lemma list_fits irr m i : i<cntA m irr+origin irr -> lin3e78_old.fits (S m+2) i.
Proof.
 rewrite list_count. intro H. exact (proj2 (lin3e78_old.fits_iff (S m+2) i ltac:(lia)) (proj1 (Nat.lt_succ_r _ _) H)).
Qed.
Definition relayIndex irr k i := i+16=firstIndex irr k.
End lin3e368_origin.

Module lin3e228_loop.
Import lin3e92_inv lin3e221_full lin3e221_next lin3e224_margin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition window ka i t j :=
 valOKh ka i (2+t) /\ 2<=j /\ margin ka (i+8*j) (t+2*j).
Lemma window_checks ka i t j : 3<=ka -> window ka i t j ->
 forall a, a<=j -> lin3e223_cycle.gates ka (i+8*a) (t+2*a).
Proof.
 intros K (E & J & B) a A.
 set (u:=i+8*a). set (v:=t+2*a).
 assert (M:margin ka u v) by (unfold margin,smallIndex,u,v in *;lia).
 assert (T:forall x y, 4*u+8*y<=4*x+8*v -> x<=u+6 -> y<=v+2 -> mergeOK ka x y).
 { intros x y L X Y. apply regular_index;[exact K| |].
   - unfold lin3e92_crossz.valOK,u,v in *. lia.
   - unfold smallIndex. unfold margin,smallIndex in M. lia. }
 split;[apply T;lia|]. split;[apply T;lia|].
 split;[exact (proj1 (T (u+4) (S v) ltac:(lia) ltac:(lia) ltac:(lia)))|apply T;lia].
Qed.
End lin3e228_loop.

Module lin3e492_up.
Import lin3r_rules lin3e213_pair lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e222_values
 lin3e492_band lin3e93_sweep lin3e92_crossz lin3e35_wok lin3e509_window.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* The last merge supplies the bounds of the child law, at the opening and at every later date. *)
Theorem tested_ascent ka i j w rho m c g l Xs r :
 (3<=ka)%nat -> (1<=j)%nat -> window_at ka (i+2) (S j) -> lin3e220_merge.wide_band ka (i+6) (S (S j)) ->
 4^Z.of_nat (lin3e35_kap.PK ka)<=Z.of_nat w -> paidM ka (i+6) (S (S j)) rho m c ->
 Z.of_nat w=cycleGap ka i j -> ccUK ka+4*Z.of_nat (above ka)+4<=Z.of_nat g ->
 let y:=childTest ka (i+6) (S (S j)) w in
 (0<signedM ka (i+6) (S (S j)) w /\ 0<y /\ 15*y<44*p4 (sizeM ka)) /\
 exists s n e, childNumbers ka (i+6) (S (S j)) w s n e /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m c -[tm]->+
 ascent ka l Xs s n g e r.
Proof.
 intros K J V B W M A G.
 assert (E:expOK i j) by (unfold window_at,valOK in V;pose proof (h_bd ka K);unfold expOK;lia).
 destruct (wide_test ka i j w K J E B A) as [L U].
 destruct (carry_checked ka (i+6) (S (S j)) w rho m c g l Xs r K ltac:(destruct M as (_ & B0 & _);lia) M L U G) as [P Move].
 split;[|exact Move]. rewrite (proj2 (width_eq ka)),p4_eq. lia.
Qed.
End lin3e492_up.

Module lin3e369_cycle.
Import lin3r_rules lin3e35_kap lin3e213_pair lin3e220_choice lin3e221_blocks lin3e221_place lin3e221_full lin3e221_cross lin3e227_place
 lin3e222_guard lin3e222_child lin3e222_pair lin3e222_five lin3e368_carry lin3e93_sweep lin3e494_front lin3e20_zone lin3e216_room lin3e38_cyc
 lin3e222_values lin3e492_up lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The overflow exposes the returned tape even if the next crossing
   fails. If it succeeds, the next placement keeps exactly that rear. *)
Theorem through_slots ka i t W l r z :
 3<=ka -> full_at ka (i+2) t ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 let g:=residueM ka (i+2) (2+t) W in let m:=countM ka (i+2) (2+t) in
 let w:=lowerGap ka (i+4) t (N.of_nat (5+m)) in let R:=olderGap ka g r in
 let L:=residual ka (i+4) 2 l in let src:=placed ka i t (residual ka (i+2) 2 L) W r in
 (ccUK ka+4*Z.of_nat (above ka)+4<=Z.of_nat g /\
  forall e, Z.of_N e<=4*Z.of_nat (above ka)+4 -> p4 z<=2*Z.of_nat (afterChild ka g e))%Z /\
 src -[tm]->+ returned ka (i+2) t L m R /\
 (open_at ka (i+4) t -> (4^Z.of_nat (PK ka)<=Z.of_nat w)%Z /\ src -[tm]->+ placed ka (i+4) (S t) l w R).
Proof.
 intros H E U V g m w R L src. assert (K:3<=ka) by lia.
 pose proof (compare_p4 (PK ka) z ltac:(unfold sizeM,PEof in U;clear - U;lia)) as A. rewrite p4_eq in A. pose proof (four_pos z).
 destruct (ample_guard ka (i+2) t W z K (proj2 E) U V) as (O & B).
 destruct (merge_placed ka i t W L r H E ltac:(lia)) as (rho & b & c & M & P).
 pose proof (overflow_merge ka (i+2) (2+t) rho b c W L (stripe ka (i+2) t) r M O) as Q.
 pose proof (progress_trans _ _ _ _ P Q) as Run.
 pose proof (carry_funds ka (i+2) (2+t) K
   (rem_nonneg ka (i+2) (2+t) K (open_exp _ _ _ (proj1 E)))) as F.
 split;[exact (pay_bound ka z g K U B)|]. split;[exact Run|]. intro T.
 replace (i+4) with (i+2+2) in T by lia.
 destruct (place_under ka (i+2) t _ l R H T F) as (D & _ & Step). rewrite <-returned_ready in Step.
 replace (i+2+2) with (i+4) in D,Step by lia.
 exact (conj D (progress_trans _ _ _ _ Run Step)).
Qed.
Definition placed_ascent ka i t W l r z :=
 let g:=residueM ka (i+2) (2+t) W in let w:=lowerGap ka (i+4) t (N.of_nat (5+countM ka (i+2) (2+t))) in
 let L:=residual ka (i+2) 2 (residual ka (i+4) 2 (residual ka (i+6) 2 l)) in
 let y:=childTest ka (i+6) (2+S t) w in
 (0<signedM ka (i+6) (2+S t) w /\ 0<y /\ 15*y<44*p4 (sizeM ka))%Z /\
 exists s n e, childNumbers ka (i+6) (2+S t) w s n e /\ (p4 z<=2*Z.of_nat (afterChild ka g e))%Z /\
 placed ka i t L W r -[tm]->+ ascent ka l (stripe ka (i+6) (S t)) s n g e r.
(* The first and last merges certify the child, including at t=0. *)
Theorem three_pairs ka i t W l r z :
 3<=ka -> full_at ka (i+2) t -> open_at ka (i+4) t -> full_at ka (i+6) (S t) ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 placed_ascent ka i t W l r z.
Proof.
 intros H B C D U V. set (g:=residueM ka (i+2) (2+t) W).
 set (w:=lowerGap ka (i+4) t (N.of_nat (5+countM ka (i+2) (2+t)))).
 destruct (through_slots ka i t W (residual ka (i+6) 2 l) r z H B U V) as ((Fund & Bound) & _ & Next).
 destruct (Next C) as (A & P). fold w in A,P.
 pose proof (cycle_exact_at ka i t ltac:(lia) (open_exp _ _ _ (proj1 B))) as Gap.
 destruct B as ((_ & Window & _) & _).
 replace (i+6) with (i+4+2) in D by lia.
 destruct (merge_placed ka (i+4) (S t) w l (olderGap ka g r) H D A) as (rho & m & c & M & Q).
 replace (i+4+2) with (i+6) in D,M,Q by lia.
 destruct (tested_ascent ka i (1+t) w rho m c g l (stripe ka (i+6) (S t)) r
   ltac:(lia) ltac:(lia) Window (proj2 D) A M Gap Fund) as (Test & s & n & e & Data & Up).
 split;[exact Test|]. exists s,n,e. split;[exact Data|]. split;[exact (Bound e (proj1 (proj2 Data)))|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Up)).
Qed.
End lin3e369_cycle.
